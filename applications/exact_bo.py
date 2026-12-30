"""BlackBox-Induced with exact observations of y, on the same trials as induced_bo.py.

induced_bo.InducedSampler assumes Gaussian noise of 1% of the score's spread and can also
mix slowly.  Here the posterior of h given y = g(h) is sampled exactly (exact_induced.py).
Everything else, that is seeds, initial designs, candidate pools, normals, hyperparameters
and acquisition, is induced_bo's, so runs pair with results/applications_induced.
BlackBox-GP and Composite are rerun too, as a check that they reproduce the stored runs.

    OMP_NUM_THREADS=1 python applications/exact_bo.py --only shampoo --jobs 4
"""
import argparse
import concurrent.futures as cf
import math
import time
import traceback
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.special import ndtri
from threadpoolctl import threadpool_limits

import induced_bo as ib
from exact_induced import RULES, ExactSampler, Target, Yield

ROOT = Path(__file__).resolve().parent.parent / "results"
GATES = ["shampoo", "injection_molding", "barrier_coating", "wastewater", "electronics_cooling",
         "microgrid_dispatch", "heat_treatment", "warehouse_dispatch", "irrigation"]
UNGATED = ["barrier_coating/target", "electronics_cooling/ungated", "injection_molding/yield",
           "dryer_energy", "dryer_energy/nonseparable", "dryer_energy/separable-exponential"]


def effort(rule, scale):
    """(slices, gibbs) per new evaluation; the two smooth rules only have (slow) Gibbs moves."""
    return (0, max(1, round(2 * scale))) if isinstance(rule, (Target, Yield)) else (round(40 * scale), round(4 * scale))


def run_trial(name, trial, out, scale, args):
    path = out / name / f"trial_{trial:02d}.npz"
    if path.exists():
        return f"{path} exists"
    make, variant, start = ib.factory(name)
    seed = int(np.random.SeedSequence(2026).generate_state(30)[trial])
    problem = make(variant, seed)
    rng = np.random.default_rng(seed)
    seeds = rng.integers(0, 2**32, size=(41, 2))
    rule, rec = RULES[name], {}
    slices, gibbs = effort(rule, scale)
    with threadpool_limits(limits=1, user_api="blas"):
        x0, h0, y0, _ = ib.initial_design(problem, 5, start, int(seeds[0, 0]))
        cands = [2 * ib.sobol_points(1024, problem.dimension, int(c)) - 1 for c, _ in seeds[1:]]
        normals = [ndtri(np.clip(ib.sobol_points(128, len(problem.response_names), int(d)), 1e-12, 1 - 1e-12))
                   for _, d in seeds[1:]]
        xs = 2 * ib.sobol_points(ib.SCAN, problem.dimension, int(seeds[0, 1]) ^ 0x5EED) - 1
        hs, ys = problem.evaluate(xs)
        prior_h, prior_y = ib.Prior(xs, hs), ib.Prior(xs, ys[:, None])
        for arm in (["BlackBox-Induced"] if args.induced_only else ib.ARMS):
            if arm == "BlackBox-Induced":
                r = induced(problem, rule, prior_h, x0, h0, y0, cands, normals, slices, gibbs,
                            np.random.default_rng([seed, 11]))
            else:
                r = ib.optimize(problem, arm, x0, h0, y0, cands, normals, prior_h, prior_y, 1.0,
                                np.random.default_rng([seed, 7]))
            rec[arm] = dict(zip(("x", "h", "y", "seconds", "stats"), r))
    path.parent.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(path, methods=np.asarray(list(rec)), seed=seed, gated=problem.gated, initial=5,
                        slices=slices, gibbs=gibbs,
                        **{f"{k}__{m}": v for m, r in rec.items() for k, v in r.items()})
    return f"{name} {trial} ({rec['BlackBox-Induced']['seconds']:.0f}s)"


def induced(problem, rule, prior, x0, h0, y0, cands, normals, slices, gibbs, rng):
    """induced_bo.optimize's BlackBox-Induced loop with the exact sampler."""
    x, h, y = x0.copy(), h0.copy(), y0.copy()
    sampler, t0 = ExactSampler(problem, rule, prior, rng, slices=slices, gibbs=gibbs), perf_counter()
    for pool, nrm in zip(cands, normals):
        Ls = prior.chol(x)
        Fz = sampler.fit(x, y, Ls)
        acq = ib._mc_ei(problem, prior, x, Ls, Fz, pool, nrm[:, :prior.k], y.max(), True, np.arange(len(nrm)) % len(Fz))
        new = pool[[np.argmax(acq)]]
        hn, yn = problem.evaluate(new)
        x, h, y = np.vstack([x, new]), np.vstack([h, hn]), np.append(y, yn)
    return x, h, y, perf_counter() - t0, np.array(sampler.stats)


def safe(*a):
    try:
        return run_trial(*a)
    except Exception:
        return f"FAILED {a[0]} {a[1]}\n{traceback.format_exc()}"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--only", nargs="+", default=GATES + UNGATED)
    ap.add_argument("--trials", type=int, default=30)
    ap.add_argument("--effort", type=float, default=1.0, help="multiplies the MCMC moves per evaluation")
    ap.add_argument("--out", default="applications_exact")
    ap.add_argument("--induced-only", action="store_true")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--minutes", type=float, default=math.inf, help="start no new trial after this long")
    args = ap.parse_args()
    out, stop = ROOT / args.out, time.time() + 60 * args.minutes
    jobs = iter([(n, t) for t in range(args.trials) for n in args.only
                 if not (out / n / f"trial_{t:02d}.npz").exists()])
    with cf.ProcessPoolExecutor(args.jobs) as ex:
        pending = set()
        while True:
            while len(pending) < args.jobs and time.time() < stop and (j := next(jobs, None)):
                pending.add(ex.submit(safe, *j, out, args.effort, args))
            if not pending:
                break
            fin, pending = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for f in fin:
                print(f.result(), flush=True)


if __name__ == "__main__":
    main()
