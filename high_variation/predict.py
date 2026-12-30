"""(a) One observation, exact: expected gain E_y[Delta] / Var f against rho, for each ripple rate, with
the closed formula joining both limits. (b) After 10 random points on the BO pool:
mean (Composite mean - Induced mean)^2 / Var f, and squared errors of all methods."""
import json
from multiprocessing import Pool
import numpy as np
from core import *

RHO = np.concatenate([np.linspace(0, 0.9, 19), 1 - np.geomspace(0.08, 0.001, 14)])
LS = (0, 0.05, 0.1, 0.2, 0.4, 0.8, 1.6)

def var_f(r):
    z = np.linspace(-8, 8, 40001); p = np.exp(-z**2 / 2); p /= p.sum()
    return p @ r.g(z) ** 2 - (p @ r.g(z)) ** 2

def one_obs(w):
    r = Ripple(w); u = (np.arange(3000) + 0.5) / 3000; H = ndtri(u); z = np.linspace(-6, 6, 1201)
    pz = np.exp(-z**2 / 2); pz /= pz.sum()
    b1, b2 = pz @ r.dg(z), pz @ r.d2g(z)
    ex, fo = np.zeros(len(RHO)), np.zeros(len(RHO))
    for h in H:
        t = r.roots(r.g(h)); p = np.exp(-t**2 / 2) / (np.abs(r.dg(t)) + 1e-300); p /= p.sum()
        M = r.g(RHO[:, None, None] * t[:, None] + np.sqrt(1 - RHO**2)[:, None, None] * z) @ pz
        A = r.d2g(t) - t * r.dg(t); B1, B2 = b1 * t, b2 * (t**2 - 1) / 2
        q = B1 + RHO[:, None] * (B1 + B2) + RHO[:, None] ** 2 * (A - 2 * B1 - B2)
        v = lambda x: (x**2) @ p - (x @ p) ** 2
        ex += v(M); fo += (RHO * (1 - RHO)) ** 2 * v(q)
    return (ex / len(H) / var_f(r)).tolist(), (fo / len(H) / var_f(r)).tolist()

def after10(a):
    w, L, seed = a
    rng = np.random.default_rng([seed, int(L * 1000), 11]); r = Ripple(w)
    K, C = draw(L, rng); h = C @ rng.standard_normal(N_POOL); f = r.g(h)
    idx = list(rng.permutation(N_POOL)[:10])
    q = Histories(K, r, rng, 4000 if w == 8 else 1000)
    for j in idx: q.add(j, f[j])
    W, v = gp(K, idx)
    c, i, g = smooth(r.g, h[idx] @ W, np.sqrt(v)), q.expect(r.g), gp_fit(idx, f[idx])[0]
    rest = np.setdiff1d(np.arange(N_POOL), idx)
    return [np.mean(x[rest] ** 2) / var_f(r) for x in (c - i, f - c, f - i, f - g)]

if __name__ == "__main__":
    out = {"rho": RHO.tolist(), "L": LS}
    with Pool(4) as p:
        for w, (e, fo) in zip((0, 2, 4, 8), p.map(one_obs, (0, 2, 4, 8))):
            out[f"one_{w}"], out[f"formula_{w}"] = e, fo
        R = np.array(p.map(after10, [(w, L, s) for w in (0, 2, 4, 8) for L in LS for s in range(200)], chunksize=10)).reshape(4, 7, 200, 4)
    for w, x in zip((0, 2, 4, 8), R):
        out[f"ten_{w}"] = x.mean(1).tolist(); out[f"ten_se_{w}"] = (x.std(1, ddof=1) / 200**.5).tolist()
        e, fo = np.array(out[f"one_{w}"]), np.array(out[f"formula_{w}"])
        print(f"w={w}: one-point peak {e.max():.3f} at rho={RHO[e.argmax()]:.3f}; formula peak {fo.max():.3f} at {RHO[fo.argmax()]:.3f}, worst error {np.abs(e-fo).max()/e.max():.0%} of peak")
        for L, m, s in zip(LS, *map(np.array, (out[f"ten_{w}"], out[f"ten_se_{w}"]))):
            print(f"   L={L}: gain {m[0]:.4f}+-{s[0]:.4f}  err C {m[1]:.3f} I {m[2]:.3f} GP {m[3]:.3f}")
    json.dump(out, open("results/predict.json", "w"))
