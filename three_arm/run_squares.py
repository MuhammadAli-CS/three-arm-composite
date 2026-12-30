"""Split Composite's gain on shifted squares into knowing g and seeing h.

Same problems, initial designs, candidate pools, budget and seeds as
three_arm/results_matern2 (Matern-5/2 draws, d = 6, 5 + 40 evaluations), where
only BlackBox-GP ("direct") and Composite ("composite_mle") were run.

    direct             BlackBox-GP, fitted
    induced_mle        BlackBox-Induced, fitted: knows g, sees y only
    composite_mle_crn  Composite, fitted: knows g, sees h
    induced_true       the last two with the generator's kernel and mean
    composite_true

    warped_tanh, warped_power  BlackBox-Warped (warped_arm.py): sees y only,
                       learns an increasing transform of it.  Not in the default arms.

    direct - induced_mle             = knowing g
    induced_mle - composite_mle_crn  = seeing h

One file per run; existing files are skipped, so a stopped grid resumes.

    python three_arm/run_squares.py --draws 0-3 --seeds 5 --jobs 4
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import os
import sys
import time
import warnings
from pathlib import Path

import torch
from torch.quasirandom import SobolEngine

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from three_arm.arms import DirectArm, FittedCompositeCRN                # noqa: E402
from three_arm.fiber_arms import InducedArm, TrueCompositeArm           # noqa: E402
from three_arm.run import Config, optimize_acq                          # noqa: E402
from three_arm.test_functions import DTYPE, make_problem                # noqa: E402
from three_arm.warped_arm import WARPS, WarpedArm                       # noqa: E402

SQUARES = ["shiftsq_c0", "shiftsq_c0.5", "shiftsq_c1", "shiftsq_c2", "shiftsq_c3"]
INJECTIVE = ["identity", "exp_b1", "sinh_b1", "mono3", "mono5"]
ARMS = ["direct", "induced_mle", "composite_mle_crn", "induced_true", "composite_true"]
OUT = Path(__file__).resolve().parent.parent / "results" / "squares_split"


def make_arm(name, problem, seed):
    return {"direct": lambda: DirectArm(problem),
            "composite_mle_crn": lambda: FittedCompositeCRN(problem),
            "composite_true": lambda: TrueCompositeArm(problem),
            "induced_mle": lambda: InducedArm(problem, fitted=True, seed=seed),
            "induced_true": lambda: InducedArm(problem, fitted=False, seed=seed),
            **{w: (lambda c=c: WarpedArm(problem, c)) for w, c in WARPS.items()}}[name]()


def run_one(map_name, draw, seed, arm_name, cfg):
    """run.run_bo, also storing the design."""
    p = make_problem(map_name, d=cfg.d, lengthscale=cfg.lengthscale, draw_seed=draw, kernel="matern")
    X = SobolEngine(p.d, scramble=True, seed=seed).draw(cfg.n0).to(DTYPE)
    H = p.h(X)
    y = p.g(H)
    arm = make_arm(arm_name, p, seed)
    best, diag, t0 = [y.min().item()], [], time.time()
    for t in range(cfg.budget):
        arm.fit(X, H, y)
        arm.prepare_samples(cfg.n_mc, seed * 7919 + t)
        x = optimize_acq(arm, y.min().item(), p.d, seed * 104729 + t, cfg)
        h = p.h(x)
        X, H, y = torch.cat([X, x]), torch.cat([H, h]), torch.cat([y, p.g(h)])
        best.append(y.min().item())
        d = arm.diagnostics()
        diag.append({k: d[k] for k in ("u_lost", "n_eff", "em_iters", "start", "warp") if k in d})
    return {"map": map_name, "draw": draw, "seed": seed, "arm": arm_name, "f_min": p.f_min,
            "best": best, "h": H[:, 0].tolist(), "X": [[round(v, 6) for v in r] for r in X.tolist()],
            "diagnostics": diag if diag[0] else None, "n_mc": cfg.n_mc, "seconds": time.time() - t0}


def path_of(out, map_name, draw, seed, arm):
    return Path(out) / map_name / f"{arm}_d{draw}_s{seed}.json"


def _job(job):
    out, map_name, draw, seed, arm, cfg = job
    torch.set_num_threads(1)
    torch.set_default_dtype(DTYPE)
    warnings.filterwarnings("ignore")
    try:
        res = run_one(map_name, draw, seed, arm, cfg)
    except Exception as e:                      # leave no file, so a rerun retries it
        return f"FAILED {map_name} {arm} d{draw} s{seed}: {e!r}", 0.0
    path = path_of(out, map_name, draw, seed, arm)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(res))
    tmp.rename(path)
    return f"{path.parent.name}/{path.stem}", res["seconds"]


def span(text):
    lo, _, hi = text.partition("-")
    return range(int(lo), int(hi or lo) + 1)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--maps", nargs="+", default=SQUARES + INJECTIVE)
    ap.add_argument("--arms", nargs="+", default=ARMS, choices=ARMS + list(WARPS))
    ap.add_argument("--draws", type=span, default=span("0-3"), help="first-last")
    ap.add_argument("--seeds", type=int, default=5)
    ap.add_argument("--budget", type=int, default=Config.budget)
    ap.add_argument("--n-mc", type=int, default=Config.n_mc)
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--out", default=str(OUT))
    a = ap.parse_args()
    cfg = Config(budget=a.budget, n_mc=a.n_mc, kernel="matern")
    # whole blocks of (draw, seed) first, so a stopped grid is still paired
    jobs = [(a.out, m, d, s, arm, cfg) for d in a.draws for s in range(a.seeds) for m in a.maps for arm in a.arms
            if not path_of(a.out, m, d, s, arm).exists()]
    print(f"{len(jobs)} runs to do", flush=True)
    t0 = time.time()
    with mp.get_context("spawn").Pool(a.jobs) as pool:
        for i, (name, sec) in enumerate(pool.imap_unordered(_job, jobs), 1):
            print(f"[{i}/{len(jobs)}] {name} {sec:.0f}s  ({(time.time() - t0) / 60:.1f} min)", flush=True)


if __name__ == "__main__":
    main()
