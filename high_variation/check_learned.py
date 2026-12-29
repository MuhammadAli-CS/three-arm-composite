"""Checks of learned.py. Every line must say ok."""
import itertools
import numpy as np
from scipy.stats import multivariate_normal as mvn
from core import POOL
from learned import *

def ok(name, err, tol): print(f"{'ok  ' if err < tol else 'FAIL'} {name}: {err:.2g} (tolerance {tol})")

rng = np.random.default_rng(3)
_, C = draw(0.3, rng)
# evidence and mean against full listing of histories, for every candidate prior
for w, n in ((0, 7), (8, 3)):
    r = Ripple(w); h = C @ rng.standard_normal(N_POOL); idx = list(rng.permutation(N_POOL)[:n])
    q = HiddenRipple(r, rng, 10**6)
    for j in idx: q.add(j, r.g(h[j]))
    H = np.array(list(itertools.product(*[r.roots(r.g(h[j])) for j in idx])))
    J = np.log(np.abs(r.dg(H))).sum(1)
    le, out = np.zeros((7, 9)), 0
    T = Table(r.g); parts = {}
    for l, K in enumerate(KS):
        Kn = K[np.ix_(idx, idx)]; W, v = gp(K, idx)
        for k, (m, s) in enumerate(MS):
            lp = mvn.logpdf(H, np.full(n, m), s * s * (Kn + 1e-10 * np.eye(n)), allow_singular=True) - J
            le[l, k] = np.logaddexp.reduce(lp); p = np.exp(lp - le[l, k]); b = p > 1e-9
            parts[l, k] = p[b] @ (r.g((m + (H[b] - m) @ W)[..., None] + s * np.sqrt(v)[:, None] * Z) @ PZ)
    d = (q.le - q.le.max()) - (le - le.max()); live = le > le.max() - 15
    ok(f"w={w} log evidence, all live priors", np.abs(d[live]).max(), 1e-3)
    p = weights(le); ref = sum(p[a] * parts[a] for a in parts)
    ok(f"w={w} averaged prediction", np.abs(q.expect(T) - ref).max(), 5e-3)

# one-to-one score: Induced must equal Composite
class Mono(Ripple):
    def __init__(self): self.knots = np.array([-8.0, 8.0])
    def g(self, z): return z + z**3
    def dg(self, z): return 1 + 3 * z**2
r = Mono(); h = C @ rng.standard_normal(N_POOL); idx = list(range(10)); q = HiddenRipple(r, rng)
for j in idx: q.add(j, r.g(h[j]))
T = Table(np.tanh)
ok("one-to-one score: Induced equals Composite", np.abs(q.expect(T) - Seen(idx, h).expect(T)).max(), 1e-6)

# pass/fail: evidence and pass probability against plain Monte Carlo from every candidate prior
c = ndtri(PASS); idx = list(rng.permutation(N_POOL)[:5]); s = h[idx] <= c
q = HiddenSigns(c, rng, 4000, 20)
for j, t in zip(idx, s): q.add(j, bool(t))
le, pp = np.zeros((7, 9)), np.zeros((7, 9, N_POOL))
for l, K in enumerate(KS):
    G = rng.standard_normal((200000, 5)) @ np.linalg.cholesky(K[np.ix_(idx, idx)] + 1e-10 * np.eye(5)).T
    W, v = gp(K, idx)
    for k in range(9):
        t = q.t[k, 0]; hit = G[((G <= t) == s).all(1)]
        le[l, k] = np.log(max(len(hit), 1e-3) / 200000)
        if len(hit): pp[l, k] = ndtr((t - hit[:3000] @ W) / np.sqrt(v)).mean(0)
ref = np.einsum("lk,lkx", weights(le), pp)
ok("pass/fail averaged pass probability", np.abs(q.p_pass() - ref).max(), 0.03)
