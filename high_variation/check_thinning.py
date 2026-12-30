"""Does thinning to 1000 histories matter? Induced means with 1000 (twice) against 20000 histories.
Prints rms differences over the pool, next to the rms gap Composite - Induced they must resolve."""
import sys
from multiprocessing import Pool
import numpy as np
from core import *

def one(a):
    w, L, seed = a
    rng = np.random.default_rng([seed, 5]); r = Ripple(w)
    K, C = draw(L, rng); h = C @ rng.standard_normal(N_POOL)
    idx = list(rng.permutation(N_POOL)[:20])
    M = []
    for k, s in ((1000, 1), (1000, 2), (20000, 3)):
        q = Histories(K, r, np.random.default_rng([seed, s]), k)
        for j in idx: q.add(j, r.g(h[j]))
        M.append(q.expect(r.g))
    W, v = gp(K, idx)
    m = smooth(r.g, h[idx] @ W, np.sqrt(v))
    return [np.mean((x - y) ** 2) for x, y in ((M[0], M[1]), (M[0], M[2]), (m, M[2]))]

if __name__ == "__main__":
    cells = [(w, L) for w in (0, 2, 4, 8) for L in (0.1, 0.2, 0.4, 0.8)]
    with Pool(4) as p:
        R = np.array(p.map(one, [(w, L, s) for w, L in cells for s in range(12)], chunksize=2)).reshape(-1, 12, 3)
    print("w  L    1000 vs 1000   1000 vs 20000   Composite vs Induced")
    for (w, L), x in zip(cells, np.sqrt(R.mean(1))):
        print(w, L, *(f"{t:.4f}" for t in x))
