"""Exact numerical checks of the generalised Proposition 1 (note/prop_general.tex).

Every check compares two posteriors that share the GP prior on h and differ only
in what they condition on:

    Composite          P( f(x*) in . | H )     H = h(x_1..n), the intermediates
    BlackBox-Induced   P( f(x*) in . | F )     F = g(h(x_1..n)), the objective

and reports the Kolmogorov distance  sup_t |P(f <= t | H) - P(f <= t | F)|,
the metric note/channels.tex uses (``Information'' column), averaged over test
points and random draws.  Where both posteriors are Gaussian we also report the
KL divergence of the *joint* posterior over all test points, which is zero iff
the two coincide as processes, not just pointwise.

No Monte Carlo is involved except in the noisy-logistic check (``noisy_logistic``),
which needs a sampler because its likelihood is not Gaussian.

    python three_arm/prop_exact.py                # every table, ~3 min on 4 cores
    python three_arm/prop_exact.py --only sep nonsep
    python three_arm/prop_exact.py --out results/prop_general

Checks (names match the tables in the note)

    sep        g = phi(A y + b), separable covariance: the separable corollary says 0.
    meanfn     the same with arbitrary, unequal mean functions: still 0.
    multiobj   vector-valued g = (phi_1(a_1'y), phi_2(a_2'y)): still 0.
    aligned    NONseparable LMC whose second latent lies in ker A: still 0
               (separability is sufficient, not necessary).
    nonsep     LMC / independent outputs with lengthscale ratio r: 0 at r=1,
               grows with r up to r ~ 3.  This is the case the paper's fitted affine
               benchmarks (truss, power flow) are in.
    noise      noisy intermediates, F computed from them: 0 when the noise
               covariance is proportional to B, > 0 for isotropic noise here.
    fold       non-injective phi after a sufficient statistic: > 0.
    symmetry   phi = |.|, zero mean: exactly 0 at n = 1 (global sign symmetry),
               > 0 from n = 2 on, and > 0 at n = 1 once the
               mean breaks the symmetry.
    logistic   I = 1 soft constraint, f = sigmoid((a - h)/tau), noisy y and
               noisy h at equal relative precision: the predictive variance
               of h under Induced, relative to Composite, grows as tau shrinks
               and the logistic saturates (noise section).  Uses ESS, ~1 min.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import os
from pathlib import Path

import numpy as np
from scipy.special import expit, log_ndtr, ndtr
from scipy.stats import norm

JIT = 1e-10


# --------------------------------------------------------------------------
# Multi-output GP machinery
# --------------------------------------------------------------------------
def rbf(X1, X2, ls):
    d2 = ((X1[:, None, :] - X2[None, :, :]) / ls) ** 2
    return np.exp(-0.5 * d2.sum(-1))


class LMC:
    """Linear model of coregionalisation:  C((x,i),(x',j)) = sum_q k_q(x,x') B_q[i,j].

    One term is exactly the separable case k(x,x') B.  Vectors are stacked
    output-major: vec(H)[j*n + i] = h_j(x_i).
    """

    def __init__(self, terms, mean=None):
        self.terms = [(float(ls), np.asarray(B, float)) for ls, B in terms]
        self.m = self.terms[0][1].shape[0]
        self.mean = mean or (lambda X: np.zeros((len(X), self.m)))

    def cov(self, X1, X2):
        return sum(np.kron(B, rbf(X1, X2, ls)) for ls, B in self.terms)

    def mvec(self, X):
        return self.mean(X).T.reshape(-1)

    def sample(self, X, rng):
        C = self.cov(X, X)
        L = np.linalg.cholesky(C + 1e-9 * np.eye(len(C)))
        v = self.mvec(X) + L @ rng.standard_normal(len(C))
        return v.reshape(self.m, len(X)).T          # (N, m)


def gauss_condition(mu_t, C_tt, C_td, mu_d, C_dd, d):
    """Posterior of a Gaussian target given Gaussian data d."""
    S = C_dd + JIT * np.eye(len(C_dd))
    G = np.linalg.solve(S, C_td.T).T
    return mu_t + G @ (d - mu_d), C_tt - G @ C_td.T


def kl_gauss(m0, S0, m1, S1):
    k = len(m0)
    S0 = S0 + 1e-10 * np.eye(k)
    S1 = S1 + 1e-10 * np.eye(k)
    L1 = np.linalg.cholesky(S1)
    A = np.linalg.solve(L1, S0)
    tr = np.trace(np.linalg.solve(L1.T, A))
    dm = np.linalg.solve(L1, m1 - m0)
    _, ld0 = np.linalg.slogdet(S0)
    ld1 = 2 * np.log(np.diag(L1)).sum()
    return max(0.0, 0.5 * (tr + dm @ dm - k + ld1 - ld0))


def ks_gauss(m0, s0, m1, s1):
    """sup_t |Phi((t-m0)/s0) - Phi((t-m1)/s1)|.  Invariant under any strictly
    monotone phi, so it is the Kolmogorov distance for f = phi(z) as well."""
    lo, hi = min(m0 - 8 * s0, m1 - 8 * s1), max(m0 + 8 * s0, m1 + 8 * s1)
    t = np.linspace(lo, hi, 4001)
    return float(np.abs(ndtr((t - m0) / s0) - ndtr((t - m1) / s1)).max())


def linear_obs_posteriors(model, A, X, Xs, H, noise_cov=None, Hobs=None):
    """Joint Gaussian posteriors of z(Xs) = A h(Xs) given
         Composite: the (possibly noisy) intermediates  Hobs = H + E
         Induced:   their linear statistic             A Hobs
    The objective F = phi(A Hobs + b) with phi injective determines A Hobs, so
    conditioning on F is conditioning on A Hobs (sufficient-statistic theorem)."""
    n, m = H.shape
    p = A.shape[0]
    Hobs = H if Hobs is None else Hobs
    C_dd = model.cov(X, X)
    if noise_cov is not None:
        C_dd = C_dd + np.kron(noise_cov, np.eye(n))
    C_sd = model.cov(Xs, X)
    C_ss = model.cov(Xs, Xs)
    ns = len(Xs)
    As = np.kron(A, np.eye(ns))                     # z(Xs) = As vec h(Xs)
    An = np.kron(A, np.eye(n))
    mu_t, mu_d = As @ model.mvec(Xs), model.mvec(X)
    d = Hobs.T.reshape(-1)
    C_tt, C_td = As @ C_ss @ As.T, As @ C_sd
    mc, Cc = gauss_condition(mu_t, C_tt, C_td, mu_d, C_dd, d)
    mi, Ci = gauss_condition(mu_t, C_tt, C_td @ An.T, An @ mu_d, An @ C_dd @ An.T, An @ d)
    return (mc, Cc), (mi, Ci), p, ns


def compare_linear(model, A, n=8, ns=12, d=3, trials=50, seed=0, noise_cov=None):
    rng = np.random.default_rng(seed)
    kls, kss = [], []
    for _ in range(trials):
        X, Xs = rng.random((n, d)), rng.random((ns, d))
        H = model.sample(X, rng)
        Hobs = None
        if noise_cov is not None:
            Hobs = H + rng.multivariate_normal(np.zeros(len(noise_cov)), noise_cov, size=n)
        (mc, Cc), (mi, Ci), p, ns_ = linear_obs_posteriors(model, A, X, Xs, H, noise_cov, Hobs)
        kls.append(kl_gauss(mc, Cc, mi, Ci))
        # pointwise KS on the first coordinate of z, at every test point
        kss.append(np.mean([ks_gauss(mc[j], math.sqrt(max(Cc[j, j], 1e-300)),
                                     mi[j], math.sqrt(max(Ci[j, j], 1e-300)))
                            for j in range(ns_)]))
    return {"kl_joint": float(np.mean(kls)), "kl_max": float(np.max(kls)),
            "ks": float(np.mean(kss)), "ks_se": float(np.std(kss) / math.sqrt(trials))}


def random_B(m, rng, corr=0.6):
    W = rng.standard_normal((m, m))
    B = corr * W @ W.T / m + (1 - corr) * np.eye(m)
    D = np.sqrt(np.diag(B))
    return B / np.outer(D, D)


# --------------------------------------------------------------------------
# The checks
# --------------------------------------------------------------------------
def check_sep(args):
    rng = np.random.default_rng(1)
    rows = []
    for m, A in [(2, [[1.0, 1.0]]), (3, [[1.0, -2.0, 0.5]]), (5, [rng.standard_normal(5).tolist()])]:
        B = random_B(m, rng)
        r = compare_linear(LMC([(0.4, B)]), np.array(A), trials=args.trials)
        rows.append({"case": f"separable, m={m}", **r})
    return rows


def check_meanfn(args):
    rng = np.random.default_rng(2)
    B = random_B(3, rng)
    W = rng.standard_normal((3, 3))

    def mean(X):            # unequal, nonlinear mean per output
        return np.stack([2 * np.sin(4 * X[:, 0]) + X[:, 1], 3 * X[:, 2] ** 2 - 1.0,
                         np.cos(3 * X @ W[0])], 1)
    r = compare_linear(LMC([(0.4, B)], mean=mean), np.array([[1.0, 2.0, -1.0]]), trials=args.trials)
    return [{"case": "separable, nonzero unequal means", **r}]


def check_multiobj(args):
    rng = np.random.default_rng(3)
    B = random_B(4, rng)
    A = rng.standard_normal((2, 4))
    r = compare_linear(LMC([(0.4, B)]), A, trials=args.trials)
    return [{"case": "separable, two objectives (p=2)", **r}]


def check_aligned(args):
    """Nonseparable LMC with h = b1 u1 + b2 u2, ls_1 != ls_2, and A b2 = 0.
    A h = (A b1) u1 only, and H reveals u2 separately, which is independent of
    u1: the condition of the Gaussian if-and-only-if theorem holds."""
    b1, b2 = np.array([1.0, 0.5]), np.array([1.0, -1.0])
    A = np.array([[1.0, 1.0]])                         # A b2 = 0
    model = LMC([(0.3, np.outer(b1, b1)), (1.0, np.outer(b2, b2))])
    r = compare_linear(model, A, trials=args.trials)
    r2 = compare_linear(model, np.array([[1.0, 0.0]]), trials=args.trials)
    return [{"case": "LMC, ls 0.3/1.0, A b2 = 0 (aligned)", **r},
            {"case": "same LMC, A = e1 (not aligned)", **r2}]


def check_nonsep(args):
    rows = []
    A = np.array([[1.0, 1.0]])
    for r_ in [1.0, 1.25, 1.5, 2.0, 3.0, 4.0]:
        # independent outputs with their own lengthscales: what fitting one GP
        # per intermediate produces (the paper's truss / power-flow setting)
        ind = LMC([(0.25 * r_, np.diag([1.0, 0.0])), (0.25, np.diag([0.0, 1.0]))])
        rows.append({"case": "independent", "ratio": r_,
                     **compare_linear(ind, A, trials=args.trials)})
        lmc = LMC([(0.25 * r_, np.outer([1.0, 0.6], [1.0, 0.6])),
                   (0.25, np.outer([0.3, 1.0], [0.3, 1.0]))])
        rows.append({"case": "LMC", "ratio": r_, **compare_linear(lmc, A, trials=args.trials)})
    return rows


def check_noise(args):
    rng = np.random.default_rng(5)
    B = random_B(2, rng, corr=0.9)
    model = LMC([(0.4, B)])
    # not [1, 1]: with unit-diagonal 2x2 B that is an eigenvector of B, and
    # isotropic noise is then aligned with it (aligned-LMC corollary) and changes nothing
    A = np.array([[1.0, 0.3]])
    rows = []
    for s in [0.01, 0.1, 0.3]:
        rows.append({"case": "noise cov = s^2 B", "s": s,
                     **compare_linear(model, A, trials=args.trials, noise_cov=s * s * B)})
        rows.append({"case": "noise cov = s^2 I", "s": s,
                     **compare_linear(model, A, trials=args.trials, noise_cov=s * s * np.eye(2))})
    return rows


# ------------------------------------------------------------- finite fibers
def mixture_ks(n, phi, fiber, mean0, ls=0.4, d=2, ns=12, trials=40, seed=0):
    """z ~ GP(mean0, k) scalar.  Composite conditions on Z = z(X); Induced on
    phi(Z), enumerating every plausible history (note.tex, Section 2).
    For the maps used here |phi'| is equal on each fiber, so the
    change-of-variables factor cancels from the weights."""
    rng = np.random.default_rng(seed)
    out = []
    for _ in range(trials):
        X, Xs = rng.random((n, d)), rng.random((ns, d))
        P = np.vstack([X, Xs])
        K = rbf(P, P, ls) + 1e-9 * np.eye(len(P))
        z = mean0 + np.linalg.cholesky(K) @ rng.standard_normal(len(P))
        Z = z[:n]
        Kxx, Ksx = K[:n, :n], K[n:, :n]
        W = np.linalg.solve(Kxx, Ksx.T).T              # kriging weights
        s2 = np.clip(1.0 - (W * Ksx).sum(1), 1e-12, None)
        s = np.sqrt(s2)
        hist = np.array(list(itertools.product(*[fiber(phi(v)) for v in Z])))   # (R, n)
        Linv = np.linalg.inv(np.linalg.cholesky(Kxx))
        r = (hist - mean0) @ Linv.T
        logw = -0.5 * (r * r).sum(1)
        w = np.exp(logw - logw.max()); w /= w.sum()
        mu_hist = mean0 + (hist - mean0) @ W.T         # (R, ns)
        mu_true = mean0 + W @ (Z - mean0)
        ks = []
        for j in range(ns):
            # CDF of f = phi(z) on a grid of t, via the preimage {phi <= t}
            ts = np.linspace(0, phi_range_hi(phi, mu_true[j], s[j]), 600)
            Ft = cdf_phi(phi, ts, mu_true[j], s[j])
            Fm = sum(wk * cdf_phi(phi, ts, mk, s[j]) for wk, mk in zip(w, mu_hist[:, j]) if wk > 1e-14)
            ks.append(np.abs(Ft - Fm).max())
        out.append(np.mean(ks))
    return float(np.mean(out)), float(np.std(out) / math.sqrt(trials))


def phi_range_hi(phi, m, s):
    return max(phi(m + 7 * s), phi(m - 7 * s), 1e-6)


def cdf_phi(phi, t, m, s):
    """P(phi(z) <= t) for z ~ N(m, s^2), phi = (z - c)^2 or |z - c|: both are
    'distance to c', so {phi <= t} = [c - r(t), c + r(t)]."""
    c, rad = phi.c, phi.radius(t)
    return ndtr((c + rad - m) / s) - ndtr((c - rad - m) / s)


class SqDist:
    def __init__(self, c): self.c = c
    def __call__(self, z): return (z - self.c) ** 2
    def radius(self, t): return np.sqrt(np.clip(t, 0, None))


class AbsDist(SqDist):
    def __call__(self, z): return abs(z - self.c)
    def radius(self, t): return np.clip(t, 0, None)


def check_fold(args):
    rows = []
    phi = SqDist(0.5)
    fib = lambda v: [phi.c + math.sqrt(v), phi.c - math.sqrt(v)]
    for n in [1, 2, 4, 6, 8]:
        k, se = mixture_ks(n, phi, fib, mean0=0.0, trials=args.trials)
        rows.append({"case": "(a'y - 0.5)^2, separable", "n": n, "ks": k, "ks_se": se})
    return rows


def check_symmetry(args):
    rows = []
    phi = AbsDist(0.0)
    fib = lambda v: [v, -v]
    for mean0 in [0.0, 0.5]:
        for n in [1, 2, 4, 8]:
            k, se = mixture_ks(n, phi, fib, mean0=mean0, trials=args.trials)
            rows.append({"case": f"|a'y|, prior mean {mean0}", "n": n, "ks": k, "ks_se": se})
    return rows


# ------------------------------------------------------------ noisy logistic
def ess_chain(K, mean0, loglik, n_samp, burn, rng, init):
    """Elliptical slice sampling (Murray, Adams & MacKay 2010) on z ~ N(mean0, K)."""
    L = np.linalg.cholesky(K)
    z = init.copy()
    ll = loglik(z)
    out = []
    for t in range(burn + n_samp):
        nu = L @ rng.standard_normal(len(z))
        logy = ll + math.log(rng.random())
        th = rng.random() * 2 * math.pi
        lo, hi = th - 2 * math.pi, th
        while True:
            zp = mean0 + (z - mean0) * math.cos(th) + nu * math.sin(th)
            llp = loglik(zp)
            if llp > logy:
                z, ll = zp, llp
                break
            if th < 0: lo = th
            else: hi = th
            th = rng.uniform(lo, hi)
        if t >= burn:
            out.append(z.copy())
    return np.array(out)


def check_logistic(args):
    """I = 1 soft constraint f = sigmoid((a - h)/tau) with P(h <= a) = 0.1.
    Composite sees h + N(0, s_h^2); Induced sees f + N(0, s_y^2), with both
    noise levels 1% of the prior sd of what they measure."""
    rows = []
    rng0 = np.random.default_rng(11)
    a = norm.ppf(0.1)
    n, ns, d, ls = 10, 10, 2, 0.4
    rel = 0.01
    for tau in [3.0, 1.0, 0.3, 0.1, 0.03]:
        phi = lambda h: expit((a - h) / tau)
        sd_f = phi(rng0.standard_normal(200000)).std()
        s_h, s_y = rel, rel * sd_f
        vr, fisher = [], []
        rng = np.random.default_rng(100)
        for _ in range(max(4, args.trials // 2)):
            X, Xs = rng.random((n, d)), rng.random((ns, d))
            P = np.vstack([X, Xs])
            K = rbf(P, P, ls) + 1e-9 * np.eye(n + ns)
            h = np.linalg.cholesky(K) @ rng.standard_normal(n + ns)
            Ht = h[:n] + s_h * rng.standard_normal(n)
            Ft = phi(h[:n]) + s_y * rng.standard_normal(n)
            Kxx, Ksx = K[:n, :n], K[n:, :n]
            # composite: exact Gaussian
            W = np.linalg.solve(Kxx + s_h ** 2 * np.eye(n), Ksx.T).T
            mc = W @ Ht
            vc = np.clip(1 - (W * Ksx).sum(1), 1e-12, None)
            # induced: ESS on h(X) given noisy F, annealed start from the inverse
            init = a - tau * np.log(np.clip(Ft, 1e-6, 1 - 1e-6) ** -1 - 1)
            init = np.clip(init, -3.5, 3.5)
            loglik = lambda z: -0.5 * (((Ft - phi(z)) / s_y) ** 2).sum()
            Kx = Kxx + 1e-8 * np.eye(n)
            S = np.vstack([ess_chain(Kx, 0.0, loglik, args.mcmc, args.mcmc, rng, init)
                           for _ in range(2)])
            Wn = np.linalg.solve(Kx, Ksx.T).T
            s0 = np.sqrt(np.clip(1 - (Wn * Ksx).sum(1), 1e-12, None))
            mi = S @ Wn.T                              # (S, ns) conditional means
            vi = s0 ** 2 + mi.var(0)
            vr.append(np.mean(vi / vc))
            # A KS distance is not meaningful here: the two arms see independent
            # noise draws, so their posteriors differ even when the two data
            # sources are equally informative.  The predictive variance of h at
            # the test points does not depend on the realised noise for the
            # Gaussian arm, so its ratio is the clean measure of lost information.
            # Fisher information about h_i from y_i, relative to composite's
            fisher.append(np.median((expit((a - h[:n]) / tau) * (1 - expit((a - h[:n]) / tau)) / tau) ** 2
                                    / s_y ** 2 * s_h ** 2))
        rows.append({"case": "soft constraint I=1", "tau": tau,
                     "var_ratio": float(np.mean(vr)),
                     "var_ratio_se": float(np.std(vr) / math.sqrt(len(vr))), "fisher_ratio_median": float(np.median(fisher))})
    return rows


CHECKS = {"sep": check_sep, "meanfn": check_meanfn, "multiobj": check_multiobj,
          "aligned": check_aligned, "nonsep": check_nonsep, "noise": check_noise,
          "fold": check_fold, "symmetry": check_symmetry, "logistic": check_logistic}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", nargs="*", default=list(CHECKS))
    ap.add_argument("--trials", type=int, default=40)
    ap.add_argument("--mcmc", type=int, default=3000)
    ap.add_argument("--out", default="results/prop_general")
    args = ap.parse_args()
    out = Path(args.out); out.mkdir(parents=True, exist_ok=True)
    for name in args.only:
        rows = CHECKS[name](args)
        (out / f"exact_{name}.json").write_text(json.dumps(rows, indent=1))
        print(f"\n== {name}")
        for r in rows:
            print("  " + "  ".join(f"{k}={v:.3g}" if isinstance(v, float) else f"{k}={v}"
                                   for k, v in r.items()))


if __name__ == "__main__":
    main()
