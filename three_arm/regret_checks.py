"""Numerical checks for note/regret.tex (regret with and without the intermediate h).

Run: python three_arm/regret_checks.py   (about a minute; writes nothing)
"""
from itertools import product

import numpy as np
from scipy.stats import chi2, norm


def last_evaluation_gap():
    """Theorem 1, scalar h, two observations, query x and an independent candidate x0.

    H lives on a grid that is symmetric about c, so values with equal scores are exact ties
    and conditioning on the scores is a group average. Reports the largest gap over the
    prior mean of h(x0).
    """
    mu, c = 0.3, 0.8
    S = np.array([[1, 0.3, 0.6], [0.3, 1, 0.55], [0.6, 0.55, 1.0]])
    Si = np.linalg.inv(S[:2, :2])
    w = Si @ S[:2, 2]
    sd = np.sqrt(1 - S[2, :2] @ w)
    rules = {
        "z^3": lambda z: z**3,
        "exp(z)": np.exp,
        "min(z,c)": lambda z: np.minimum(z, c),
        "max(z,0)": lambda z: np.maximum(z, 0),
        "1{z>=c}": lambda z: (z >= c) * 1.0,
        "-(z-c)^2": lambda z: -((z - c) ** 2),
    }
    step = 0.08
    z = c + step * np.arange(-75, 76)
    u = np.linspace(-9, 9, 3601)
    pu = norm.pdf(u) / norm.pdf(u).sum()
    means = np.linspace(-7, 8, 601)
    A, B = np.meshgrid(z, z, indexing="ij")
    X = np.stack([A - mu, B - mu], -1)
    P = np.exp(-0.5 * np.einsum("...i,ij,...j", X, Si, X))
    P = (P / P.sum()).ravel()
    M = mu + X @ w
    pos = (M - means[0]) / (means[1] - means[0])
    lo = np.clip(pos.astype(int), 0, len(means) - 2)
    frac = pos - lo
    print("rule        Delta     largest gap")
    for name, g in rules.items():
        levels, idx = np.unique(np.round(g(z), 9), return_inverse=True)
        future = g(means[:, None] + sd * u[None, :])
        EI = np.stack([np.maximum(future - y, 0) @ pu for y in levels])
        best = np.maximum(idx[:, None], idx[None, :])
        I = (EI[best, lo] * (1 - frac) + EI[best, lo + 1] * frac).ravel()
        _, inv = np.unique((idx[:, None] * len(levels) + idx[None, :]).ravel(), return_inverse=True)
        pF = np.maximum(np.bincount(inv, P), 1e-300)
        I_F = np.bincount(inv, P * I) / pF
        best_F = np.zeros(len(pF), int)
        best_F[inv] = best.ravel()
        pred = np.interp(M, means, future @ pu).ravel()
        Delta = P @ (pred - (np.bincount(inv, P * pred) / pF)[inv]) ** 2
        gap = max(
            P @ np.maximum(I, EI[best.ravel(), j]) - pF @ np.maximum(I_F, EI[best_F, j])
            for j in range(200, 480, 4)
        )
        print(f"{name:10s} {Delta:.5f}   {gap:.1e}")


def ordinary_problem(runs=1500, seed=2):
    """One evaluation left on an ordinary stationary problem: no candidate is added.

    Squared-exponential kernel (lengthscale 0.2) on 41 points of [0,1], g(z) = -(z-c)^2.
    The gap is averaged over all sign patterns consistent with the scores.
    """
    rng = np.random.default_rng(seed)
    G = np.linspace(0, 1, 41)
    K = np.exp(-((G[:, None] - G[None]) ** 2) / 2 / 0.2**2) + 1e-9 * np.eye(41)
    L = np.linalg.cholesky(K)
    t, wt = np.polynomial.hermite_e.hermegauss(60)
    wt = wt / wt.sum()
    print("c    n  regret with h   without h   gap (s.e.)")
    for c, n in product((0.0, 0.7), (2, 3, 4, 6)):
        out = []
        for _ in range(runs):
            h = L @ rng.normal(size=41)
            D = rng.choice(41, n, replace=False)
            F = -((h[D] - c) ** 2)
            b = F.max()
            KD = K[np.ix_(D, D)]
            A = np.linalg.solve(KD, K[D])
            sd = np.sqrt(np.maximum(1 - (K[D] * A).sum(0), 0))
            r = np.sqrt(-F)
            fibre = c + r * np.array(list(product((1, -1), repeat=n)))
            q = -0.5 * np.einsum("ij,ij->i", fibre, np.linalg.solve(KD, fibre.T).T)
            q = np.exp(q - q.max())
            q /= q.sum()
            fut = -(((fibre @ A)[..., None] + sd[None, :, None] * t - c) ** 2)
            ei = np.maximum(fut - b, 0) @ wt
            with_h, without = q @ ei.max(1), (q @ ei).max()
            top = (-((h - c) ** 2)).max() - b
            out.append((top - with_h, top - without, with_h - without))
        o = np.array(out)
        m, s = o.mean(0), o.std(0) / runs**0.5
        print(f"{c:.1f}  {n}  {m[0]:.4f}          {m[1]:.4f}      {m[2]:.4f} ({s[2]:.4f})")


def two_measurements(N=2_000_000, seed=0):
    """Theorem 1 for f = h1 + h2 with independent GPs: zero gap iff the weights agree."""
    rng = np.random.default_rng(seed)
    x = np.array([0.0, 1.0, 0.45])

    def ei(m, s, b):
        u = (m - b) / s
        return (m - b) * norm.cdf(u) + s * norm.pdf(u)

    for l1, l2 in ((1.0, 1.0), (0.5, 1.5)):
        S1, S2 = (np.exp(-((x[:, None] - x[None]) ** 2) / 2 / l**2) for l in (l1, l2))
        H1, H2 = (rng.multivariate_normal([0, 0], S[:2, :2], N) for S in (S1, S2))
        wt = lambda S: np.linalg.solve(S[:2, :2], S[:2, 2])
        rv = lambda S: S[2, 2] - S[2, :2] @ wt(S)
        F, S = H1 + H2, S1 + S2
        b = F.max(1)
        I_H = ei(H1 @ wt(S1) + H2 @ wt(S2), np.sqrt(rv(S1) + rv(S2)), b)
        I_F = ei(F @ wt(S), np.sqrt(rv(S)), b)
        other = ei(0.0, np.sqrt(2), b)
        d = np.maximum(I_H, other) - np.where(I_F >= other, I_H, other)
        print(f"lengthscales {l1}, {l2}: gap {d.mean():.2e} (s.e. {d.std() / N**0.5:.0e})")


def recommendation_identity():
    """Theorem 3: the regret reduction integrated over the reference level is Delta/2."""
    c0, th = 0.8, 0.7
    z = np.linspace(-9, 9, 4001) + c0
    p = norm.pdf(z) / norm.pdf(z).sum()
    f_H = -((th * z - c0) ** 2 + 1 - th**2)
    f_F = (p * f_H + (p * f_H)[::-1]) / (p + p[::-1])
    c = np.linspace(-80, 5, 40001)
    r = np.array([p @ np.maximum(f_H, a) - p @ np.maximum(f_F, a) for a in c])
    print(f"Delta/2 {p @ (f_H - f_F) ** 2 / 2:.6f}, integral {r.sum() * (c[1] - c[0]):.6f}, "
          f"largest reduction {r.max():.4f} at c = {c[r.argmax()]:.2f}")


def sphere(tau=0.5, seed=1):
    """Theorem 2: pass probability, the n for which the regret bound is 1/2, and a search."""
    rng = np.random.default_rng(seed)
    for d in (10, 20, 40, 80):
        p, some = norm.sf(tau * d**0.5), chi2.sf(tau**2 * d, d)
        print(f"d={d}: p={p:.1e}, regret >= 1/2 up to n = {int((some - 0.5) / p)}")
    d = 20
    p = norm.sf(tau * d**0.5)
    U = rng.normal(size=(20000, d))
    Q = [np.linalg.qr(rng.normal(size=(d, d)))[0] for _ in range(2)]
    order = np.vstack([Q[0], -Q[0], Q[1], -Q[1]])
    for n in (10, 20, 40):
        hit = (U @ order[:n].T >= tau * d**0.5).any(1).mean()
        print(f"d=20, n={n}: a pass found in {hit:.3f} of runs, bound {n * p:.3f}")
    # square score: 2d-1 evaluations identify u up to sign
    u, e = U[0], np.eye(d)
    f = lambda x: (u @ x) ** 2
    a = np.sqrt([f(v) for v in e])
    signs = [1.0] + [np.sign(2 * f((e[0] + e[j]) / 2**0.5) - a[0] ** 2 - a[j] ** 2) for j in range(1, d)]
    v = a * np.array(signs)
    print(f"square score, 2d-1 evaluations: |cos(estimate, u)| = {abs(v @ u) / np.linalg.norm(v) / np.linalg.norm(u):.12f}")


if __name__ == "__main__":
    for check in (last_evaluation_gap, ordinary_problem, two_measurements, recommendation_identity, sphere):
        print(f"\n== {check.__name__}")
        check()
