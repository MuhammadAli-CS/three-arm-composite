"""No covariance: 300 new draws per rule. Choices are blind, so Induced - Composite must be 0."""
from multiprocessing import Pool
import numpy as np
from core import run
def one(a): return [run(a[0], 0, a[1], m)[1:].mean() for m in ("composite", "induced", "random")]
if __name__ == "__main__":
    with Pool(2) as p:
        for w in (2, 4, 8):
            v = np.array(p.map(one, [(w, s) for s in range(1000, 1300)], chunksize=5))
            for n, d in (("Induced - Composite", v[:, 1] - v[:, 0]), ("random - Induced", v[:, 2] - v[:, 1])):
                print(f"w={w} {n}: {d.mean():+.4f} +- {d.std(ddof=1) / 300**.5:.4f}", flush=True)
