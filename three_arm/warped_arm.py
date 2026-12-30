"""BlackBox-Warped: a GP on a learned increasing transform of the score
(Snelson, Ghahramani and Rasmussen, 2004).  It sees y only and knows neither g
nor h, so it asks how much of "knowing g" a more flexible black box recovers.

With t the standardized score, z = w(t) is standardized again and gets the same
SingleTaskGP as BlackBox-GP (kernel, priors, optimizer).  The warp is fitted
jointly with the hyperparameters, by maximizing

    log N(z; GP) + sum_i log dz_i/dt_i + log priors,

from several starts, one of them the identity warp, which is BlackBox-GP.
Predictions are draws of z mapped back through the inverse warp, so expected
improvement is computed on the original score, as for every other arm.

    TanhWarp    w(t) = t + sum_j a_j tanh(b_j (t + c_j)), three terms: the warp
                of the 2004 paper.
    PowerWarp   w(t) = ((t - c)^lam - 1) / lam with c below the best score: a
                Box-Cox warp with a learned shift.  It contains the square root
                that undoes a one-sided square, so it is a generous baseline here.
"""
from __future__ import annotations

import math

import numpy as np
import torch
from scipy.optimize import minimize
from botorch.models import SingleTaskGP
from gpytorch.mlls import ExactMarginalLogLikelihood
from linear_operator.utils.errors import NanError, NotPSDError

from three_arm.arms import DTYPE


MAX_ITER, FTOL = 500, 2.2e-9


def _normal(x, m, s):
    return (-0.5 * ((x - m) / s) ** 2).sum()


class IdentityWarp(torch.nn.Module):
    starts = [()]

    def __init__(self, t, start=()):
        super().__init__()

    def forward(self, t):
        return t, torch.zeros_like(t)

    def inverse(self, w):
        return w

    def log_prior(self):
        return torch.zeros((), dtype=DTYPE)


class TanhWarp(torch.nn.Module):
    """Priors: log a ~ N(log 0.3, 1.5^2), log b ~ N(0, 1.5^2), c ~ N(0, 1.5^2)."""
    starts = [(0.02, 1.0, (-1.0, 0.0, 1.0)), (1.0, 2.0, (1.0, 0.8, 0.0)), (1.0, 2.0, (-1.0, 0.0, 1.0))]

    def __init__(self, t, start):
        super().__init__()
        a, b, c = start
        # c is where the terms start; near the lowest score for the second start
        self.la = torch.nn.Parameter(torch.full((3,), math.log(a), dtype=DTYPE))
        self.lb = torch.nn.Parameter(torch.full((3,), math.log(b), dtype=DTYPE) + torch.tensor([0.4, 0.0, -0.4], dtype=DTYPE))
        self.c = torch.nn.Parameter(torch.tensor(c, dtype=DTYPE))

    def _ab(self):
        return self.la.clamp(-12, 4).exp(), self.lb.clamp(-6, 6).exp()

    def forward(self, t):
        a, b = self._ab()
        u = torch.tanh(b * (t.unsqueeze(-1) + self.c))
        return t + (a * u).sum(-1), torch.log1p((a * b * (1 - u * u)).sum(-1))

    def inverse(self, w):
        """Bracketed on a grid, then safeguarded Newton; the last step carries the gradient."""
        a, b = (v.detach() for v in self._ab())
        with torch.no_grad():
            A = float(a.sum())
            grid = torch.linspace(float(w.min()) - A - 1e-9, float(w.max()) + A + 1e-9, 8192, dtype=DTYPE)
            wg = self.forward(grid)[0]
            i = torch.searchsorted(wg, w.detach().contiguous()).clamp(1, len(grid) - 1)
            lo, hi = grid[i - 1], grid[i]
            t = lo + (hi - lo) * ((w - wg[i - 1]) / (wg[i] - wg[i - 1])).clamp(0, 1)
            for _ in range(2):
                f, ld = self.forward(t)
                t = torch.minimum(torch.maximum(t - (f - w) * torch.exp(-ld), lo), hi)
            f, ld = self.forward(t)
        return t - (f - w) * torch.exp(-ld)

    def log_prior(self):
        return _normal(self.la, math.log(0.3), 1.5) + _normal(self.lb, 0.0, 1.5) + _normal(self.c, 0.0, 1.5)


class PowerWarp(torch.nn.Module):
    """lam = 2 sigmoid(r) in (0, 2), r ~ N(0, 1.5^2); the gap between c and the
    lowest score has log gap ~ N(log 0.1, 3^2).  Without that prior the
    likelihood is unbounded as c reaches the lowest score."""
    starts = [(0.0, 0.1), (-1.1, 0.01), (-2.5, 0.1)]

    def __init__(self, t, start):
        super().__init__()
        self.tmin = float(t.min())
        self.r = torch.nn.Parameter(torch.tensor(start[0], dtype=DTYPE))
        self.lg = torch.nn.Parameter(torch.tensor(math.log(start[1]), dtype=DTYPE))

    def lam(self):
        return 2 * torch.sigmoid(self.r)

    def forward(self, t):
        lam, l = self.lam(), (t - self.tmin + self.lg.exp()).log()
        return torch.expm1(lam * l) / lam, (lam - 1) * l

    def inverse(self, w):
        lam = self.lam().detach()
        return self.tmin - float(self.lg.detach().exp()) + torch.exp(torch.log((1 + lam * w).clamp_min(1e-12)) / lam)

    def log_prior(self):
        return _normal(self.r, 0.0, 1.5) + _normal(self.lg, math.log(0.1), 3.0)


class _WarpedMLL(ExactMarginalLogLikelihood):
    def __init__(self, likelihood, model, warp, t):
        super().__init__(likelihood, model)
        self.warp = warp
        self.t = t

    def targets(self):
        w, ld = self.warp(self.t)
        s = w.std()
        return (w - w.mean()) / s, ld - s.log(), w.mean(), s

    def forward(self, function_dist, target, *params):
        z, ld, _, _ = self.targets()
        return super().forward(function_dist, z, *params) + (ld.sum() + self.warp.log_prior()) / len(z)


def _gamma(x, a, b):
    return (a * math.log(b) - math.lgamma(a) + (a - 1) * x.log() - b * x).sum()


def maximize(mll, model, warp, X, t):
    """Maximizes `mll` with L-BFGS-B in SingleTaskGP's own parameters.  The value is
    written out in plain torch, about five times faster than through gpytorch;
    check_warped.py compares the two."""
    base = model.covar_module.base_kernel
    ps = [model.likelihood.noise_covar.raw_noise, model.mean_module.raw_constant, model.covar_module.raw_outputscale,
          base.raw_lengthscale] + list(warp.parameters())
    sizes, n = [p.numel() for p in ps], len(t)
    D2, eye, sp = (X[:, None] - X[None]).square(), torch.eye(n, dtype=DTYPE), torch.nn.functional.softplus

    def value():
        noise, mean, var, ls = ps[0], ps[1], sp(ps[2]), sp(ps[3])
        w, ld = warp(t)
        s = w.std()
        r = ((D2 / ls.square()).sum(-1) * 5.0 + 1e-30).sqrt()
        L = torch.linalg.cholesky(var * (1 + r + r * r / 3) * torch.exp(-r) + noise * eye)
        a = torch.linalg.solve_triangular(L, ((w - w.mean()) / s - mean).unsqueeze(-1), upper=False)
        lp = (-0.5 * a.square().sum() - L.diagonal().log().sum() - 0.5 * n * math.log(2 * math.pi)
              + (ld - s.log()).sum() + warp.log_prior()
              + _gamma(noise, 1.1, 0.05) + _gamma(var, 2.0, 0.15) + _gamma(ls, 3.0, 6.0))
        return lp / n

    def put(v):
        with torch.no_grad():
            for p, q in zip(ps, torch.as_tensor(v).split(sizes)):
                p.copy_(q.view_as(p))

    best = [math.inf, None]

    def fun(v):
        put(v)
        try:
            f = -value()
        except torch.linalg.LinAlgError:
            return 1e10, 0.0 * v
        g = torch.cat([q.reshape(-1) for q in torch.autograd.grad(f, ps)]).numpy()
        if not (math.isfinite(float(f.detach())) and np.isfinite(g).all()):
            return 1e10, 0.0 * v
        if float(f.detach()) < best[0]:
            best[:] = float(f.detach()), v.copy()
        return float(f.detach()), g

    v0 = torch.cat([p.detach().reshape(-1) for p in ps]).numpy().copy()
    minimize(fun, v0, jac=True, method="L-BFGS-B", bounds=[(1e-4, None)] + [(None, None)] * (len(v0) - 1),
             options={"maxiter": MAX_ITER, "ftol": FTOL})
    put(best[1])                               # the best point seen, whatever the stopping reason
    return -best[0]


class WarpedArm:
    def __init__(self, problem, warp):
        self.problem, self.cls, self.prev = problem, warp, None
        self.stats = {}

    def _fit(self, X, t, start, state=None):
        warp = self.cls(t, start)
        model = SingleTaskGP(X, t.unsqueeze(-1))
        mll = _WarpedMLL(model.likelihood, model, warp, t)
        if state is not None:
            mll.load_state_dict(state)
        first = {k: v.clone() for k, v in mll.state_dict().items()}
        # one L-BFGS run per start; fit_gpytorch_mll would restart up to five times
        maximize(mll, model, warp, X, t)
        mll.train()
        try:
            obj, z, m, s = self._objective(mll, model, X)
        except (NotPSDError, NanError):        # singular kernel
            mll.load_state_dict(first)
            obj, z, m, s = self._objective(mll, model, X)
        if not math.isfinite(obj):
            return None
        state = {k: v.clone() for k, v in mll.state_dict().items()}
        model.set_train_data(X, z, strict=False)
        mll.eval()
        return obj, model, warp, m, s, state

    @staticmethod
    def _objective(mll, model, X):
        with torch.no_grad():
            z, _, m, s = mll.targets()
            return float(mll(model(X), None)), z, m, s

    def fit(self, X, H, y):
        del H                                   # never seen by this arm
        self.m0, self.s0 = y.mean(), y.std()
        t = (y - self.m0) / self.s0
        fits = [self._fit(X, t, s) for s in self.cls.starts]
        if self.prev is not None:
            fits.append(self._fit(X, t, self.cls.starts[0], self.prev))
        objs = [f[0] if f else -math.inf for f in fits]
        i = max(range(len(fits)), key=objs.__getitem__)
        _, self.model, self.warp, self.m, self.s, self.prev = fits[i]
        self.stats = {"start": i, "warp": {k: v.tolist() for k, v in self.warp.state_dict().items()}}

    def prepare_samples(self, n: int, seed: int):      # the normals of DirectArm
        self.eps = torch.randn(n, generator=torch.Generator().manual_seed(seed), dtype=DTYPE)

    def sample_f(self, Xc):
        post = self.model.posterior(Xc)
        sd = post.variance.clamp_min(1e-12).sqrt().squeeze(-1)
        z = post.mean.squeeze(-1).unsqueeze(0) + sd.unsqueeze(0) * self.eps.unsqueeze(-1)
        return self.m0 + self.s0 * self.warp.inverse(self.m + self.s * z)

    def diagnostics(self):
        return dict(self.stats)


WARPS = {"warped_tanh": TanhWarp, "warped_power": PowerWarp, "warped_identity": IdentityWarp}
