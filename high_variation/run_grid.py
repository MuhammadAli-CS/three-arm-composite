"""The BO grid, one file per cell in results/bo/, resumable. About 10 minutes on 4 cores."""
import sys
from multiprocessing import Pool
from pathlib import Path
import numpy as np
from core import run

OUT = Path(__file__).parent / "results" / "bo"
SEEDS = 100
METHODS = ("composite", "induced", "gp", "random")
LS = (0, 0.05, 0.1, 0.2, 0.4, 0.8, 1.6)

def one(a):
    problem, L, seed = a
    return [run(problem, L, seed, m, 4000 if problem == 8 else 1000) for m in METHODS]

if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as p:
        for problem in (0, 2, "gate", 4, 8):
            for L in LS:
                f = OUT / f"{problem}_{L}.npy"
                if not f.exists():
                    np.save(f, np.array(p.map(one, [(problem, L, s) for s in range(SEEDS)], chunksize=4), dtype=np.float32))
                    print(f.name, flush=True)
