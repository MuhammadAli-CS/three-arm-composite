"""Independent checks of the formulas used in the three experiments (about 10 seconds).

    python theory_experiments/check.py
"""
import numpy as np

import common as c

rng = np.random.default_rng(1)
Z, W = np.polynomial.hermite_e.hermegauss(120)
W = W / W.sum()

# 1. Closed-form mean and variance of g(N(mu, v)) against quadrature.
for rule in (c.Cosine(), c.Bump(), c.Wave()):
    worst = 0
    for mu, v in zip(rng.normal(0, 1.5, 200), rng.uniform(0, 1, 200)):
        f = rule.g(mu + np.sqrt(v) * Z)
        M, V = rule.moments(mu, v)
        worst = max(worst, abs(M - W @ f), abs(V - (W @ f**2 - (W @ f) ** 2)))
    print(f"moments     {rule.name:7s} largest error {worst:.1e}")
    assert worst < 1e-8

# 2. Derivatives against finite differences.
z, h = np.linspace(-4, 4, 401), 1e-4
for rule in (c.Bump(), c.Wave()):
    e1 = np.abs((rule.g(z + h) - rule.g(z - h)) / (2 * h) - rule.dg(z)).max()
    e2 = np.abs((rule.g(z + h) - 2 * rule.g(z) + rule.g(z - h)) / h**2 - rule.d2g(z)).max()
    print(f"derivatives {rule.name:7s} largest error {e1:.1e} {e2:.1e}")
    assert max(e1, e2) < 1e-6

# 3. The two routes to the BlackBox-Induced posterior: solving g(z) = F_i, and scanning.
X, x = np.array([0.6, 1.7, 3.1]), 2.4
w, v = c.condition(X, x)
for rule, m in ((c.Square(), 0.0), (c.Cosine(), 0.5), (c.Bump(), 0.7), (c.Wave(), 0.0)):
    worst = 0
    for _ in range(5):
        H = m + np.linalg.cholesky(c.se(X, X)) @ rng.standard_normal(3)
        r = []
        for Hs, p in (c.candidates(rule, rule.g(H), X, m), c.scan(rule, rule.g(H), X, m, 1e-5)):
            f = rule.g(m + ((Hs - m) @ w[:, 0])[:, None] + np.sqrt(v[0]) * Z) @ W
            r.append([p @ f, p @ f**2])
        worst = max(worst, np.abs(np.subtract(*r)).max())
    print(f"posterior   {rule.name:7s} largest difference {worst:.1e}")
    assert worst < 1e-3

# 4. Plain simulation: E D(H) = Var of f(x) not explained by F minus that not explained by H.
#    Keep simulated (h(x1), h(x)) whose f(x1) is within 0.005 of y, and take the variance of f(x).
n, eps, m, y = 20_000_000, 0.8, 0.7, 0.6
bump, r = c.Bump(), np.exp(-0.32)
h1 = rng.standard_normal(n)
h1 = h1[np.abs(bump.g(m + h1) - y) < 0.005]
f = bump.g(m + r * h1 + np.sqrt(1 - r * r) * rng.standard_normal(len(h1)))
Hs, p = c.candidates(bump, [y], np.zeros(1), m)
M, V = bump.moments(m + r * (Hs[:, 0] - m), 1 - r * r)
exact = p @ (V + (M - p @ M) ** 2)
se = np.sqrt(np.mean((f - f.mean()) ** 4) - f.var() ** 2) / len(f) ** 0.5
print(f"simulation  Var(f(x) | F={y}) = {f.var():.5f} +- {se:.5f}, exact {exact:.5f}")
assert abs(f.var() - exact) < 4 * se + 1e-4
print("all checks passed")
