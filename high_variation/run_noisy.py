"""BO with noisy measurements, one file per cell in results/bo_noisy/, resumable. About 2 hours on 4 cores."""
from multiprocessing import Pool
from pathlib import Path
import numpy as np
from noisy import run

OUT = Path(__file__).parent / "results" / "bo_noisy"
METHODS = ("composite", "induced", "gp", "random")

def one(a):
    return [run(*a, m) for m in METHODS]

if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    with Pool(4) as p:
        for L in (0.4, 0.2):
            for tau in (0.1, 0.4, 0.2, 0.05):
                for problem in (8, "gate", 0):
                    f = OUT / f"{problem}_{L}_{tau}.npy"
                    if not f.exists():
                        np.save(f, np.array(p.map(one, [(problem, L, tau, s) for s in range(100)], chunksize=1), dtype=np.float32))
                        print(f.name, flush=True)
