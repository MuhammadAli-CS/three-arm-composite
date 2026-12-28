"""Check the exact BlackBox-Induced sampler (exact_induced.ExactSampler) against brute force.

Two designs a short distance apart, so the exact posterior ties them together.  Truth: draw
h at both from the prior millions of times and keep the draws whose scores match the
observed ones (within 1.5% of the interquartile range of the score; exactly for a rejection).  Compared: the
mean of every output at both designs and of the product of the two designs' values, in
standard errors.  About a minute.

    python applications/check_exact.py [config ...]
"""
import sys
import warnings

import numpy as np

import induced_bo as ib
from exact_induced import RULES, ExactSampler

warnings.filterwarnings("ignore")
names = sys.argv[1:] or ["shampoo", "injection_molding", "barrier_coating", "wastewater", "electronics_cooling",
                         "microgrid_dispatch", "heat_treatment", "irrigation", "electronics_cooling/ungated",
                         "barrier_coating/target", "injection_molding/yield", "dryer_energy"]
for name in names:
    make, variant, _ = ib.factory(name)
    p = make(variant, 1)
    xs = 2 * ib.sobol_points(ib.SCAN, p.dimension, 5) - 1
    hs, ys = p.evaluate(xs)
    pr, rng = ib.Prior(xs, hs), np.random.default_rng(0)
    x = np.stack([xs[0], xs[0] + 0.35 * (xs[1] - xs[0])])
    Ls = pr.chol(x)

    def prior(n):
        return pr.to_h(np.stack([rng.standard_normal((n, 2)) @ L.T for L in Ls], -1))

    f = p.score(prior(200_000))
    v = f[f != 0] if p.gated else f
    tol = 0.015 * (np.quantile(v, 0.75) - np.quantile(v, 0.25))     # not the sd: some scores have huge outliers
    cases = {"accept,reject": (0.0, 1), "accept,accept": None} if p.gated else {"scores": None}
    for case, how in cases.items():
        ok = (f != 0).all(1) if how is None and p.gated else ((f[:, 0] != 0) & (f[:, 1] == 0) if p.gated else np.ones(len(f), bool))
        if ok.sum() < 200:
            print(f"{name:28s} {case:14s} too rare for brute force ({ok.mean():.1e})")
            continue
        y = np.array([np.median(f[ok, 0]), 0.0 if how else np.median(f[ok, 1])])
        if name == "injection_molding/yield":                 # nearly all prior scores are ~0
            y = np.quantile(f, 0.93, 0)
            tol = 0.05 * y.min()
        kept = []
        for _ in range(40):
            h = prior(250_000)
            s = p.score(h)
            hit = np.where(y == 0, s == 0, (np.abs(s - y) < tol) & (s != 0 if p.gated else True)).all(1)
            kept.append(h[hit])
        B = pr.to_z(np.concatenate(kept))
        if len(B) < 200:
            print(f"{name:28s} {case:14s} only {len(B)} brute-force draws")
            continue
        E = []
        for r in range(12):                                   # independent runs, for an honest error
            S = ExactSampler(p, RULES[name], pr, np.random.default_rng(r), slices=40, gibbs=4)
            E.append(S.fit(x, y, Ls))
        E = np.array(E)
        T = lambda z: np.concatenate([z.reshape(*z.shape[:-2], -1), z[..., 0, :] * z[..., 1, :], z ** 2 @ np.ones(pr.k)], -1)
        tb, te = T(B), T(E).mean(1)
        se = np.sqrt(tb.var(0) / len(B) + te.var(0, ddof=1) / len(te) + (0.02 * tb.std(0)) ** 2)
        z = (te.mean(0) - tb.mean(0)) / se
        big = np.abs(te.mean(0) - tb.mean(0)) / tb.std(0).clip(1e-3)
        print(f"{name:28s} {case:14s} brute n={len(B):6d}  largest gap {np.abs(z).max():.1f} se, "
              f"{big.max():.3f} posterior sd", "ok" if np.abs(z).max() < 4 else "CHECK", flush=True)
