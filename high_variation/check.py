"""Checks of the BlackBox-Induced posteriors. Every line must say ok."""
import itertools
import numpy as np
from scipy.special import ndtr, ndtri
from core import *

def ok(name, err, tol):
    print(f"{'ok  ' if err < tol else 'FAIL'} {name}: {err:.2g} (tolerance {tol})")

rng = np.random.default_rng(1)
for w in (0, 2, 8):
    r = Ripple(w); z = rng.normal(size=300)
    ok(f"w={w} roots contain the true h", max(np.abs(r.roots(r.g(t)) - t).min() for t in z), 1e-5)
    e = 1e-5
    ok(f"w={w} derivatives", np.abs((r.g(z+e)-r.g(z-e))/(2*e)-r.dg(z)).max() + np.abs((r.dg(z+e)-r.dg(z-e))/(2*e)-r.d2g(z)).max(), 1e-5)

# full listing of histories, against the sequential version without and with thinning
for w, n in ((0, 11), (2, 6)):
    r = Ripple(w)
    for L in (0.1, 0.4):
        K, C = draw(L, rng); h = C @ rng.standard_normal(N_POOL)
        idx = list(rng.permutation(N_POOL)[:n])
        R = [r.roots(r.g(h[j])) for j in idx]
        H = np.array(list(itertools.product(*R)))
        P = np.linalg.inv(K[np.ix_(idx, idx)])
        lw = -0.5 * np.einsum("ij,jk,ik->i", H, P, H) - np.log(np.abs(r.dg(H))).sum(1)
        p = np.exp(lw - lw.max()); p /= p.sum()
        W, v = gp(K, idx)
        big = p > 1e-9
        full = p[big] @ np.array([smooth(r.g, m, np.sqrt(v)) for m in H[big] @ W])
        a = Histories(K, r, rng, 10**6); b = Histories(K, r, rng, 1000)
        for j in idx: a.add(j, r.g(h[j])); b.add(j, r.g(h[j]))
        ok(f"w={w} L={L} listing of {len(H)} vs sequential", np.abs(a.expect(r.g) - full).max(), 2e-3)
        ok(f"w={w} L={L} listing vs thinned to 1000", np.abs(b.expect(r.g) - full).max(), 0.05)

# pass/fail against rejection sampling
c = ndtri(PASS)
for L in (0.1, 0.4, 1.6):
    K, C = draw(L, rng); h = C @ rng.standard_normal(N_POOL)
    idx = list(rng.permutation(N_POOL)[:6]); s = h[idx] <= c
    H = rng.standard_normal((4000000, 6)) @ np.linalg.cholesky(K[np.ix_(idx, idx)]).T
    H = H[((H <= c) == s).all(1)][:20000]
    W, v = gp(K, idx)
    ref = ndtr((c - H @ W) / np.sqrt(v)).mean(0)
    q = Signs(K, c, rng, n=4000)
    for j, t in zip(idx, s): q.add(j, bool(t))
    ok(f"pass/fail L={L} vs {len(H)} rejection draws", np.abs(q.p_pass() - ref).max(), 0.03)

# where nothing is hidden the two methods must agree: y = g(h) with one root
class Mono(Ripple):
    def __init__(self): self.knots = np.array([-8.0, 8.0])
    def g(self, z): return z + z**3
    def dg(self, z): return 1 + 3 * z**2
r = Mono(); K, C = draw(0.2, rng); h = C @ rng.standard_normal(N_POOL); idx = list(range(10))
a = Histories(K, r, rng)
for j in idx: a.add(j, r.g(h[j]))
W, v = gp(K, idx)
ok("one-to-one g: Induced equals Composite", np.abs(a.expect(r.g) - smooth(r.g, h[idx] @ W, np.sqrt(v))).max(), 1e-6)
