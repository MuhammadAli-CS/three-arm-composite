"""Learned prior, L=0.4: does more BlackBox-Induced sampling effort shrink the gap? 60 draws."""
from multiprocessing import Pool
import numpy as np
from learned import run
def one(a): return run(a[0], 0.4, a[1], "induced", 1000, 600, 12)[1:].mean()
if __name__ == "__main__":
    with Pool(4) as p:
        for w in (8, "gate"):
            v = np.array(p.map(one, [(w, s) for s in range(60)], chunksize=1))
            r = np.load(f"results/bo_learned/{w}_0.4.npy")[:60, :, 1:].mean(-1)
            for n, d in (("grid effort, Induced - Composite", r[:, 1] - r[:, 0]), ("3x effort, Induced - Composite", v - r[:, 0]), ("3x - grid", v - r[:, 1])):
                print(f"{w} {n}: {d.mean():+.4f} +- {d.std(ddof=1) / 60**.5:.4f}", flush=True)
