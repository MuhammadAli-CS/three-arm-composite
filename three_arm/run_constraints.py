"""BO on the multiple-constraint family (three_arm/constraints.py).

Same acquisition, candidate pool and paired initial designs as run.py, so the
surrogate is the only difference between arms.  Adds a random-search arm,
because on the hard indicator a surrogate of y alone should do no better than
space-filling search until its first feasible point, and that is a claim to
measure rather than assume.

Reported per condition, paired over (function draw, initial design):

    hits      fraction of runs that found a feasible point within the budget
    T         adaptive evaluations to the first feasible point, censored at
              budget + 1 (runs whose initial design is already feasible are
              dropped: every arm scores 0 there and they carry no signal)
    regret    final log10 regret, for the soft problems where f has a minimum
              inside the feasible set

    python three_arm/run_constraints.py --maps feas_I2_r1_sub --draws 0 1 --seeds 3
    python three_arm/run_constraints.py --collect --out results/constraints
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import itertools
import json
import math
import sys
import time
import warnings
from dataclasses import asdict, replace
from pathlib import Path

import torch
from torch.quasirandom import SobolEngine

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from functools import partial  # noqa: E402

from three_arm.arms import ARMS, LatentArm  # noqa: E402
from three_arm.baselines import GPCArm  # noqa: E402
from three_arm.exact_latent import ExactLatentArm  # noqa: E402
from three_arm.constraints import ConstraintProblem, ObjectiveProblem, make_constraint_problem  # noqa: E402
from three_arm.run import Config, log_regret, optimize_acq, paired  # noqa: E402
from three_arm.test_functions import DTYPE  # noqa: E402

warnings.filterwarnings("ignore")
# latent_heavy: the same sampler with twice the chains, 3x the burn-in and
# 6x the thinning, keeping the same number of posterior draws (4 x 50 = 200,
# as the default 2 x 100).  The predictive cycles its 256 MC samples through
# the kept draws, so keeping more draws would silently drop chains; this way
# only mixing improves.  Checks whether the latent arm's error shrinks with
# sampler effort.
ARMS = dict(ARMS, gpc=GPCArm, latent_exact=ExactLatentArm,
            latent_exact_heavy=partial(ExactLatentArm, slices=120, gibbs=12, seed=1),
            latent_heavy=partial(LatentArm, n_chains=4, burn_first=1500, burn=450, keep=600, thin=12))
ARM_CHOICES = ["random", "direct", "gpc", "latent", "latent_heavy", "latent_exact", "latent_exact_heavy", "composite", "composite_mle",
               "composite_mle_crn"]


def design_spread(X: torch.Tensor, lengthscale: float) -> dict:
    """How clustered the evaluated design is: mean and min nearest-neighbour
    distance, in units of the GP lengthscale."""
    D = torch.cdist(X, X) + torch.eye(len(X), dtype=X.dtype) * 1e9
    nn = D.min(1).values / lengthscale
    return {"nn_mean": nn.mean().item(), "nn_min": nn.min().item()}


def best_pad(v: float, budget: int) -> list:
    return [v] * (budget + 1)


def run_bo(problem: ConstraintProblem, arm_name: str, seed: int, cfg: Config) -> dict:
    X = SobolEngine(problem.d, scramble=True, seed=seed).draw(cfg.n0).to(DTYPE)
    H = problem.h(X)
    y = problem.g(H)
    feas0 = bool(problem.feasible(H).any())
    # On the pure feasibility problems f is 0/1, so once a feasible point is in
    # hand the run is solved: stop there and pad the traces (lossless for hits,
    # T and regret, and it cuts the cost of the runs that succeed early).
    stop_when_found = problem.tau == 0 and not isinstance(problem, ObjectiveProblem)
    if stop_when_found and feas0:
        return {"best": best_pad(y.min().item(), cfg.budget), "found": [True] * (cfg.budget + 1),
                "t_first": 0, "feasible_at_start": True, "seconds": 0.0}
    arm = None if arm_name == "random" else ARMS[arm_name](problem)
    rand = SobolEngine(problem.d, scramble=True, seed=10_000 + seed)
    best, found, t_first, secs = [y.min().item()], [feas0], (0 if feas0 else None), 0.0
    diag = []
    for t in range(cfg.budget):
        t0 = time.time()
        if arm is None:
            x = rand.draw(1).to(DTYPE)
        else:
            arm.fit(X, H, y)
            if hasattr(arm, "diagnostics"):
                diag.append(arm.diagnostics())
            arm.prepare_samples(cfg.n_mc, seed * 7919 + t)
            x = optimize_acq(arm, y.min().item(), problem.d, seed * 104729 + t, cfg)
        secs += time.time() - t0
        h = problem.h(x)
        X, H, y = torch.cat([X, x]), torch.cat([H, h]), torch.cat([y, problem.g(h)])
        best.append(y.min().item())
        hit = bool(problem.feasible(h).any())
        found.append(found[-1] or hit)
        if hit and t_first is None:
            t_first = t + 1
        if stop_when_found and found[-1]:
            pad = cfg.budget + 1 - len(best)
            best, found = best + [best[-1]] * pad, found + [True] * pad
            break
    out = {"best": best, "found": found, "t_first": t_first, "feasible_at_start": feas0,
           "seconds": secs, "design": design_spread(X, problem.lengthscale)}
    for key in ("ess_accept", "u_lost"):
        vals = [dg[key] for dg in diag if isinstance(dg.get(key), float)]
        if vals:
            out[key] = sum(vals) / len(vals)
    return out


def run_condition(name: str, draw: int, arms, cfg: Config, out: Path) -> Path:
    torch.set_num_threads(1)
    torch.set_default_dtype(DTYPE)
    warnings.filterwarnings("ignore")
    try:
        problem = make_constraint_problem(name, d=cfg.d, lengthscale=cfg.lengthscale,
                                          draw_seed=draw, kernel=cfg.kernel)
    except RuntimeError as err:   # e.g. a draw with no feasible reference point
        return f"skipped {name}@d{draw}: {err}"
    out.mkdir(parents=True, exist_ok=True)
    path = out / f"{name}@d{draw}.json"
    old = json.loads(path.read_text())["results"] if path.exists() else {}
    results = dict(old, **{a: [run_bo(problem, a, s, cfg) for s in range(cfg.seeds)]
                           for a in arms if a not in old})
    path.write_text(json.dumps({
        "map": name, "draw": draw, "config": asdict(replace(cfg, draw_seed=draw)),
        "f_min": problem.f_min, "rho_ref": problem.rho_ref, "thresholds": problem.a.tolist(),
        "describe": problem.describe(), "results": results}, indent=1))
    return path


# --------------------------------------------------------------------------
# Collection
# --------------------------------------------------------------------------
def collect(out: Path):
    pooled = {}
    for path in sorted(out.glob("*.json")):
        blob = json.loads(path.read_text())
        acc = pooled.setdefault(blob["map"], {"draws": 0, "f_min": [], "runs": {}})
        acc["draws"] += 1
        for arm, runs in blob["results"].items():
            acc["runs"].setdefault(arm, []).extend(
                dict(r, f_min=blob["f_min"], budget=blob["config"]["budget"]) for r in runs)
    rows = []
    for name, acc in pooled.items():
        runs = acc["runs"]
        arms = list(runs)
        n = len(runs[arms[0]])
        # drop (draw, design) pairs whose initial design is already feasible
        keep = [i for i in range(n) if not runs[arms[0]][i]["feasible_at_start"]]
        B = runs[arms[0]][0]["budget"]
        T = {a: [runs[a][i]["t_first"] if runs[a][i]["t_first"] is not None else B + 1
                 for i in keep] for a in arms}
        row = {"map": name, "n": len(keep), "dropped": n - len(keep), "draws": acc["draws"]}
        for a in arms:
            row[f"hits_{a}"] = sum(t <= B for t in T[a]) / max(len(keep), 1)
            row[f"T_{a}"] = sum(T[a]) / max(len(keep), 1)
            row[f"reg_{a}"] = sum(log_regret(r["best"][-1], r["f_min"]) for r in runs[a]) / n
        if {"direct", "composite_mle"} <= set(arms) and len(keep) > 1:
            row["dT"] = paired(T["direct"], T["composite_mle"])
            row["dreg"] = paired([log_regret(r["best"][-1], r["f_min"]) for r in runs["direct"]],
                                 [log_regret(r["best"][-1], r["f_min"]) for r in runs["composite_mle"]])
        rows.append(row)

    arms = [a for a in ARM_CHOICES if any(f"hits_{a}" in r for r in rows)]
    head = f"{'problem':24s} {'n':>3s} " + " ".join(f"{'hit ' + a[:6]:>11s}" for a in arms) \
        + " " + " ".join(f"{'T ' + a[:6]:>9s}" for a in arms) + f" {'T dir-cmp':>14s} {'log-reg dir-cmp':>16s}"
    print(head)
    print("-" * len(head))
    for r in rows:
        s = f"{r['map']:24s} {r['n']:3d} " + " ".join(f"{r.get('hits_' + a, math.nan):11.2f}" for a in arms)
        s += " " + " ".join(f"{r.get('T_' + a, math.nan):9.1f}" for a in arms)
        for key in ("dT", "dreg"):
            s += (f" {r[key][0]:+7.2f}+/-{r[key][1]:4.2f}" if key in r else f" {'-':>14s}")
        print(s)
    print("T = adaptive evaluations to first feasible point (budget+1 if never); "
          "differences > 0 favour composite")
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--maps", nargs="+")
    ap.add_argument("--draws", nargs="+", type=int, default=[0])
    ap.add_argument("--arms", nargs="+", default=[a for a in ARM_CHOICES if not a.startswith("latent_exact")], choices=ARM_CHOICES)
    ap.add_argument("--seeds", type=int, default=5)
    ap.add_argument("--budget", type=int, default=40)
    ap.add_argument("--n0", type=int, default=5)
    ap.add_argument("--d", type=int, default=6)
    ap.add_argument("--kernel", default="matern", choices=["rbf", "matern"],
                    help="kernel h is drawn from; use rbf with the known-prior arms (composite, latent)")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--collect", action="store_true")
    ap.add_argument("--skip-existing", action="store_true",
                    help="skip (problem, draw) pairs whose JSON is already in --out, to resume a cut-off grid")
    ap.add_argument("--out", default="results/constraints")
    args = ap.parse_args()
    out = Path(args.out)
    if args.collect:
        collect(out)
        return
    if not args.maps:
        ap.error("give --maps or --collect")
    cfg = Config(d=args.d, n0=args.n0, budget=args.budget, seeds=args.seeds, kernel=args.kernel)
    jobs = list(itertools.product(args.maps, args.draws))
    if args.skip_existing:
        # a saved pair is skipped only if it already has every requested arm,
        # so adding an arm to a finished grid runs just that arm
        def done(m, d):
            p = out / f"{m}@d{d}.json"
            return p.exists() and set(args.arms) <= set(json.loads(p.read_text())["results"])
        jobs = [(m, d) for m, d in jobs if not done(m, d)]
    with cf.ProcessPoolExecutor(max_workers=args.jobs) as ex:
        futs = {ex.submit(run_condition, m, d, args.arms, cfg, out): (m, d) for m, d in jobs}
        for i, fut in enumerate(cf.as_completed(futs), 1):
            print(f"[{i}/{len(jobs)}] {fut.result()}", flush=True)
    collect(out)


if __name__ == "__main__":
    main()
