"""Noise 0.2, L=0.4: does more BlackBox-Induced sampling effort shrink the gap? 60 draws."""
import sys
from multiprocessing import Pool
import numpy as np
from noisy import run
def one(a): return run(a[0], 0.4, 0.2, a[1], "induced", 1000, 600, 12)[1:].mean()
if __name__ == "__main__":
    with Pool(4) as p:
        for w in [int(a) if a.isdigit() else a for a in sys.argv[1:]] or (8, "gate"):
            v = np.array(p.map(one, [(w, s) for s in range(60)], chunksize=1))
            r = np.load(f"results/bo_noisy/{w}_0.4_0.2.npy")[:60, :, 1:].mean(-1)
            for n, d in (("grid effort, Induced - Composite", r[:, 1] - r[:, 0]), ("3x effort, Induced - Composite", v - r[:, 0]), ("3x - grid", v - r[:, 1])):
                print(f"{w} {n}: {d.mean():+.4f} +- {d.std(ddof=1) / 60**.5:.4f}", flush=True)
