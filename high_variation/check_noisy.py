"""Checks of noisy.py. Every line must say ok. Designs include a repeated measurement."""
import itertools
import numpy as np
from scipy.stats import multivariate_normal as mvn
import learned
from core import PZ, Z, POOL
from noisy import *

def ok(name, err, tol): print(f"{'ok  ' if err < tol else 'FAIL'} {name}: {err:.2g} (tolerance {tol})", flush=True)

rng, tau = np.random.default_rng(5), 0.2
_, C = draw(0.3, rng)
for w, n in ((0, 6), (8, 3)):
    r = Ripple(w); idx = list(rng.permutation(N_POOL)[:n - 1]); idx.append(idx[0])
    z = (C @ rng.standard_normal(N_POOL))[idx] + tau * rng.standard_normal(n)
    q = HiddenRipple(r, rng, tau, 10**6)
    for j, a in zip(idx, z): q.add(j, r.g(a))
    H = np.array(list(itertools.product(*[r.roots(r.g(a)) for a in z])))
    J = np.log(np.abs(r.dg(H))).sum(1)
    le, parts = np.zeros((7, 9)), {}
    for l, K in enumerate(KS):
        for k, (m, s) in enumerate(MS):
            V = s * s * K[np.ix_(idx, idx)] + tau**2 * np.eye(n)
            lp = mvn.logpdf(H, np.full(n, m), V) - J
            le[l, k] = np.logaddexp.reduce(lp); p = np.exp(lp - le[l, k]); b = p > 1e-9
            W = np.linalg.solve(V, s * s * K[idx]); v = np.maximum(s * s - (s * s * K[idx] * W).sum(0), 0)
            parts[l, k] = p[b] @ (r.g((m + (H[b] - m) @ W)[..., None] + np.sqrt(v)[:, None] * Z) @ PZ)
    live = le > le.max() - 15
    ok(f"w={w} log evidence", np.abs((q.le - q.le.max()) - (le - le.max()))[live].max(), 1e-3)
    p = weights(le); ref = sum(p[a] * parts[a] for a in parts)
    ok(f"w={w} prediction", np.abs(q.expect(Table(r.g)) - ref).max(), 5e-3)

class Mono(Ripple):
    def __init__(self): self.knots = np.array([-8.0, 8.0])
    def g(self, z): return z + z**3
    def dg(self, z): return 1 + 3 * z**2
r = Mono(); idx = list(range(9)) + [0]; z = (C @ rng.standard_normal(N_POOL))[idx] + tau * rng.standard_normal(10)
q = HiddenRipple(r, rng, tau)
for j, a in zip(idx, z): q.add(j, r.g(a))
ok("one-to-one score: Induced equals Composite", np.abs(q.expect(Table(np.tanh)) - Seen(idx, z, tau).expect(Table(np.tanh))).max(), 1e-6)

c = ndtri(PASS); idx = list(rng.permutation(N_POOL)[:4]); idx.append(idx[0])
s = (C @ rng.standard_normal(N_POOL))[idx] + tau * rng.standard_normal(5) <= c
q = HiddenSigns(c, rng, tau, 4000, 20)
for j, t in zip(idx, s): q.add(j, bool(t))
le, pp = np.zeros((7, 3, 3)), np.zeros((7, 3, 3, N_POOL))
for l, K in enumerate(KS):
    for a in range(3):
        G = rng.standard_normal((200000, 5)) @ np.linalg.cholesky(K[np.ix_(idx, idx)] + q.nu[a] * np.eye(5)).T
        W, v, _ = gp(K, idx, q.nu[a])
        for b in range(3):
            hit = G[((G <= q.t[a, b, 0]) == s).all(1)]
            le[l, a, b] = np.log(max(len(hit), 1e-3) / 200000)
            if len(hit): pp[l, a, b] = ndtr((q.t[a, b, 0] - hit[:3000] @ W) / np.sqrt(v)).mean(0)
ok("pass/fail pass probability", np.abs(q.p_pass() - np.einsum("lab,labx", weights(le), pp)).max(), 0.03)

mu, sd = rng.uniform(-4, 4, 20000), 10 ** rng.uniform(-3, 0.3, 20000)
r = Ripple(8)
for n, g in (("score", r.g), ("improvement over 0.5", lambda x: np.maximum(r.g(x) - 0.5, 0))):
    e = np.abs(Table(g)(mu, sd) - g(mu[:, None] + sd[:, None] * Z) @ PZ)
    ok(f"table of the {n}, mean error", e.mean(), 2e-4)
    ok(f"table of the {n}, largest error", e.max(), 0.02)
ok("table of the score at sd = 0", np.abs(Table(r.g)(mu, 0 * sd) - r.g(mu)).max(), 1e-4)
for p in (8, "gate"):
    d = [run(p, 0.4, 1e-6, s, "composite").mean() - learned.run(p, 0.4, s, "composite").mean() for s in range(12)]
    print(f"     {p}: vanishing noise minus noiseless Composite run, average regret: {np.mean(d):+.4f} +- {np.std(d, ddof=1) / 12**.5:.4f}, largest {np.abs(d).max():.3f}")
