"""Ripple rate 8: does the BO gap from seeing h move with the number of histories kept (1000 vs 4000)?"""
from multiprocessing import Pool
import numpy as np
from core import run
def one(a): return run(8, a[0], a[1], "induced", 1000)[1:].mean()
if __name__ == "__main__":
    with Pool(4) as p:
        for L in (0.4, 0.2):
            v = np.array(p.map(one, [(L, s) for s in range(100)], chunksize=2))
            r = np.load(f"results/bo/8_{L}.npy")[..., 1:].mean(-1)
            for n, d in (("1000", v - r[:, 0]), ("4000", r[:, 1] - r[:, 0]), ("1000 - 4000", v - r[:, 1])):
                print(f"L={L} {n}: {d.mean():+.4f} +- {d.std(ddof=1) / 10:.4f}", flush=True)
