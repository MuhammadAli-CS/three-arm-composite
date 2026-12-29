"""BO with a learned prior, one file per cell in results/bo_learned/, resumable. About 45 minutes on 4 cores."""
from multiprocessing import Pool
from pathlib import Path
import numpy as np
from learned import run

OUT = Path(__file__).parent / "results" / "bo_learned"

def one(a):
    return [run(*a, m) for m in ("composite", "induced")]

if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    with Pool(4) as p:
        for L in (0.4, 0.2, 0.8, 0.1, 0):
            for problem in (8, "gate", 0):
                f = OUT / f"{problem}_{L}.npy"
                if not f.exists():
                    np.save(f, np.array(p.map(one, [(problem, L, s) for s in range(100)], chunksize=2), dtype=np.float32))
                    print(f.name, flush=True)
