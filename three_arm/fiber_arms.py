"""BlackBox-Induced for squares, without observation noise or a sampler for h.

y = g(h) is seen exactly.  For g(z) = (z - c)^2 that pins |h - c| at every design
point and hides only the sign, so the posterior of h(X) is a finite mixture over
sign vectors, weighted by the GP density of h = c + s * |h - c|.  An injective g
is the same thing with one possible history.

arms.LatentArm is not usable here for two reasons.  It gives y a noise of 1e-2
in normalized units, while the runs reach regrets of 1e-8, so it cannot tell its
own best points apart; and its prior is always RBF, while results_matern2 draws h
from a Matern-5/2 GP.

    InducedArm(fitted=True)    "induced_mle": same model, priors, optimizer and
                               normals as arms.FittedCompositeCRN, with the
                               likelihood summed over the possible histories.
    InducedArm(fitted=False)   "induced_true": the generator's kernel and mean.
    TrueCompositeArm           "composite_true": the same, but sees h.

If only one history is possible, induced_mle is composite_mle_crn, and
induced_true is composite_true.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import List, Optional

import torch
from botorch.fit import fit_gpytorch_mll
from botorch.models import SingleTaskGP
from gpytorch.mlls import ExactMarginalLogLikelihood

from three_arm.arms import DTYPE

TRUE_JITTER = 1e-6          # on the unit-variance kernel, as arms.KnownPrior


def matern52(X1, X2, ls):
    d2 = ((X1.unsqueeze(-2) - X2.unsqueeze(-3)) / ls).square().sum(-1)
    r = math.sqrt(5.0) * (d2 + 1e-30).sqrt()        # finite gradient at r = 0
    return (1.0 + r + r * r / 3.0) * torch.exp(-r)


@dataclass
class Params:
    """GP hyperparameters in the units of h."""
    mean: float
    var: float
    ls: torch.Tensor
    noise: float
    log_prior: float = 0.0

    def gram(self, X):
        return self.var * matern52(X, X, self.ls) + self.noise * torch.eye(len(X), dtype=DTYPE)


# --------------------------------------------------------------------------
# Possible histories
# --------------------------------------------------------------------------
def branches(problem, y) -> torch.Tensor:
    """(n, b) values of h compatible with each y: b = 2 for squares, 1 if injective."""
    if problem.outer.kind in ("identity", "invertible"):
        return problem.h_from_y(y)
    if not problem.name.startswith("shiftsq_c"):
        raise ValueError(f"no finite branches implemented for {problem.name}")
    c = float(problem.name[len("shiftsq_c"):])
    r = (y * (problem.q99 - problem.q01) + problem.q01).clamp_min(0.0).sqrt()
    return torch.stack([c + r, c - r], -1)


def _order(K):
    """Visit next the point best predicted by those already visited, so that its
    branch is settled as early as possible and few histories need to be carried."""
    n = len(K)
    K = K.numpy().copy()
    var, left, order = K.diagonal().copy(), list(range(n)), []
    i = int(var.argmax())
    while True:
        order.append(i)
        left.remove(i)
        if not left:
            return torch.tensor(order)
        col = K[:, i] / math.sqrt(max(K[i, i], 1e-300))
        K -= col[:, None] * col[None, :]
        i = min(left, key=lambda j: K[j, j])


def _thin(logw, keep, gen):
    """Fearnhead-Clifford resampling of weighted distinct particles: keep every
    weight above a threshold c, keep the others with probability w / c at weight c.
    Unbiased, and exact while there are at most `keep` particles."""
    alive = (logw > logw.max() - 60.0).nonzero().squeeze(-1)     # the rest is below 1e-26
    if len(alive) <= keep:
        return alive, logw[alive]
    if len(alive) < len(logw):
        idx, lw = _thin(logw[alive], keep, gen)
        return alive[idx], lw
    w = torch.softmax(logw, 0)
    total = torch.logsumexp(logw, 0)
    ws = w.sort(descending=True).values
    tail = ws.flip(0).cumsum(0).flip(0)              # tail[a] = sum_{j >= a} ws[j]
    a = torch.arange(keep)
    c = tail[:keep] / (keep - a)
    big = int((ws[:keep] > c).long().cumprod(0).sum())   # first a with ws[a] <= c[a]
    big = min(big, keep - 1)
    thr = float(c[big])
    p = (w / thr).clamp(max=1.0)
    u = torch.rand((), generator=gen, dtype=DTYPE)
    cum = p.cumsum(0)
    hit = torch.floor(cum - u) > torch.floor(torch.cat([cum.new_zeros(1), cum[:-1]]) - u)
    idx = hit.nonzero().squeeze(-1)
    return idx, total + torch.where(w[idx] > thr, w[idx], torch.full_like(w[idx], thr)).log()


def histories(H_opts, K, mean, keep, gen):
    """Weighted histories from p(h(X) | y) and an estimate of log p(y) up to the
    Jacobian of g, which does not depend on the hyperparameters or the branch.

    Points are added one at a time.  Given a partial history the next value is
    Gaussian, so each partial history has an exact density."""
    n, b = H_opts.shape
    order = _order(K)
    L = torch.linalg.cholesky(K[order][:, order])
    R = H_opts[order] - mean
    Z = torch.zeros(1, n, dtype=DTYPE)
    B = torch.zeros(1, n, dtype=torch.long)
    logw = torch.zeros(1, dtype=DTYPE)
    for i in range(n):
        m = Z[:, :i] @ L[i, :i]
        z = (R[i].unsqueeze(0) - m.unsqueeze(-1)) / L[i, i]                 # (P, b)
        lw = (logw.unsqueeze(-1) - 0.5 * z * z - L[i, i].log() - 0.5 * math.log(2 * math.pi)).reshape(-1)
        idx, logw = _thin(lw, keep, gen)
        par, br = idx // b, idx % b
        Z, B = Z[par], B[par]
        Z[:, i], B[:, i] = z.reshape(-1)[idx], br
    logZ = float(torch.logsumexp(logw, 0))
    H = torch.empty(len(B), n, dtype=DTYPE)
    H[:, order] = torch.gather(H_opts[order].expand(len(B), n, b), 2, B.unsqueeze(-1)).squeeze(-1)
    return H, torch.softmax(logw, 0), logZ


# --------------------------------------------------------------------------
# Fitting
# --------------------------------------------------------------------------
class _ExpectedMLL(ExactMarginalLogLikelihood):
    """ExactMarginalLogLikelihood averaged over weighted target vectors, which
    enter only through their mean and covariance."""

    def set_targets(self, mean, cov):
        self.t_mean, self.t_cov = mean, cov

    def forward(self, function_dist, target, *params):
        out = self.likelihood(function_dist, *params)
        L = torch.linalg.cholesky(out.covariance_matrix)
        r = (self.t_mean - out.mean).unsqueeze(-1)
        A = torch.cholesky_solve(self.t_cov + r @ r.transpose(-1, -2), L)
        n = len(self.t_mean)
        res = -0.5 * (A.diagonal().sum() + 2.0 * L.diagonal().log().sum() + n * math.log(2 * math.pi))
        return self._add_other_terms(res, params).div(n)


def fit_params(X, H, w) -> Params:
    """The maximization step.  For a single history this is the fit that
    FittedCompositeArm does: SingleTaskGP on the standardized values."""
    n = len(X)
    hbar = w @ H
    centered = H - H.mean(1, keepdim=True)
    mu, sd = float(hbar.mean()), math.sqrt(float(w @ centered.square().sum(1)) / (n - 1))
    D = (H - hbar) / sd
    t = (hbar - mu) / sd
    model = SingleTaskGP(X, t.unsqueeze(-1))
    mll = _ExpectedMLL(model.likelihood, model)
    mll.set_targets(t, D.T @ (w.unsqueeze(-1) * D))
    try:
        fit_gpytorch_mll(mll)
    except Exception:       # as the other arms: keep the initial hyperparameters
        model.eval()
    with torch.no_grad():
        lp = sum(float(prior.log_prob(closure(mod)).sum())
                 for _, mod, prior, closure, _ in mll.named_priors())
        return Params(mean=mu + sd * float(model.mean_module.constant),
                      var=sd ** 2 * float(model.covar_module.outputscale),
                      ls=model.covar_module.base_kernel.lengthscale.detach().squeeze(0).clone(),
                      noise=sd ** 2 * float(model.likelihood.noise), log_prior=lp)


# --------------------------------------------------------------------------
# Arms
# --------------------------------------------------------------------------
class _MixtureArm:
    """Mixture of GP conditionals, one per history, sharing hyperparameters."""

    def __init__(self, problem):
        if problem.outer.k != 1:
            raise ValueError("one intermediate only")
        self.problem = problem

    def _true_params(self):
        dr = self.problem.draws[0]
        if dr.kernel != "matern":
            raise ValueError("true-prior arms assume Matern-5/2 draws")
        ls = torch.full((self.problem.d,), dr.lengthscale, dtype=DTYPE)
        return Params(dr.prior_mean, dr.prior_var, ls, TRUE_JITTER * dr.prior_var)

    def _set(self, X, H, w, params):
        self.X, self.H, self.w, self.p = X, H, w, params
        self.L = torch.linalg.cholesky(params.gram(X))

    def prepare_samples(self, n: int, seed: int):
        # the normals of arms.FittedCompositeCRN
        gen = torch.Generator().manual_seed(seed * 131)
        self.eps = torch.randn(n, 1, generator=gen, dtype=DTYPE)
        # histories in proportion to their weights (systematic), in random order
        g2 = torch.Generator().manual_seed(seed * 131 + 77)
        u = (torch.arange(n, dtype=DTYPE) + torch.rand((), generator=g2, dtype=DTYPE)) / n
        idx = torch.searchsorted(self.w.cumsum(0), u).clamp(max=len(self.w) - 1)
        idx = idx[torch.randperm(n, generator=g2)]
        uniq, self.inv = idx.unique(return_inverse=True)
        self.alpha = torch.cholesky_solve((self.H[uniq] - self.p.mean).T, self.L)    # (n, U)

    def sample_h(self, Xc):
        Ks = self.p.var * matern52(Xc, self.X, self.p.ls)
        mean = self.p.mean + (Ks @ self.alpha).T                                      # (U, m)
        V = torch.linalg.solve_triangular(self.L, Ks.T, upper=False)
        sd = (self.p.var - V.square().sum(0)).clamp_min(1e-12).sqrt()
        return mean[self.inv] + sd.unsqueeze(0) * self.eps

    def sample_f(self, Xc):
        return self.problem.g(self.sample_h(Xc).unsqueeze(-1))


class TrueCompositeArm(_MixtureArm):
    name = "composite_true"

    def fit(self, X, H, y):
        self._set(X, H.T, torch.ones(1, dtype=DTYPE), self._true_params())

    def diagnostics(self):
        return {"u_lost": 0.0}


class InducedArm(_MixtureArm):
    """fitted: empirical-Bayes hyperparameters, by expectation-maximization on
    log p(y | theta) + log prior(theta), from the previous solution and two
    fixed starts; the best objective wins."""

    def __init__(self, problem, fitted: bool, seed: int = 0, keep: int = 2048,
                 max_em: int = 10, tol: float = 1e-2):
        super().__init__(problem)
        self.name = "induced_mle" if fitted else "induced_true"
        self.fitted, self.keep, self.max_em, self.tol = fitted, keep, max_em, tol
        self.gen = torch.Generator().manual_seed(seed)
        self.prev: Optional[Params] = None
        self.stats: dict = {}

    def _e_step(self, X, opts, p):
        H, w, logZ = histories(opts, p.gram(X), p.mean, self.keep, self.gen)
        return H, w, logZ + p.log_prior

    def _em(self, X, opts, H, w):
        last, best = -math.inf, None
        for it in range(self.max_em):
            p = fit_params(X, H, w)
            H, w, obj = self._e_step(X, opts, p)
            if best is None or obj > best[0]:
                best = (obj, p, H, w)
            if obj - last < self.tol:
                break
            last = obj
        return best + (it + 1,)

    def fit(self, X, H, y):
        del H                                   # never seen by this arm
        opts = branches(self.problem, y)
        if not self.fitted:
            p = self._true_params()
            Hs, w, _ = self._e_step(X, opts, p)
        elif opts.shape[1] == 1:
            Hs, w = opts.T, torch.ones(1, dtype=DTYPE)
            p = fit_params(X, Hs, w)
        else:
            starts = [(opts[:, :1].T, torch.ones(1, dtype=DTYPE))]        # all on one side of c
            c, r2 = float(opts.mean()), float((opts[:, 0] - opts[:, 1]).square().mean()) / 4
            wide = Params(c, r2, torch.full((X.shape[1],), 0.5, dtype=DTYPE), 1e-4 * r2)
            starts.append(self._e_step(X, opts, wide)[:2])                # both sides
            if self.prev is not None:
                starts.append(self._e_step(X, opts, self.prev)[:2])
            runs = [self._em(X, opts, *s) for s in starts]
            obj, p, Hs, w, its = max(runs, key=lambda r: r[0])
            self.stats["em_iters"] = [r[4] for r in runs]
            self.prev = p
        self._set(X, Hs, w, p)
        self.stats.update(u_lost=float((w @ (Hs - w @ Hs).square()).mean()),
                          n_eff=float(1.0 / w.square().sum()), ls=p.ls.tolist(),
                          mean=p.mean, var=p.var, noise=p.noise)

    def diagnostics(self):
        return dict(self.stats)
