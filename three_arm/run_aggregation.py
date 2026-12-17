"""Max-of-k aggregation grid (three_arm/aggregation.py), resumable.

Arms (paper names):
    direct         BlackBox-GP       GP on y, hyperparameters by MLE
    latent         BlackBox-Induced  the true GP prior on h, observes only y (MCMC)
    composite      Composite         the same prior on h, observes h
    composite_mle  Composite (MLE)   GPs on each h_j fitted by MLE, observes h

    prior channel        = direct - latent       (knowing g and the prior on h)
    information channel  = latent - composite    (observing h)

One JSON per (map, draw, arm), so a cut-off grid resumes with --skip-existing
at the granularity of a single arm.  Same BO loop as run.py (run.run_bo).

    python three_arm/run_aggregation.py --draws 0 1 2 3 --seeds 4 --jobs 4 --skip-existing \
        --time-limit 1700
    python three_arm/run_aggregation.py --collect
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

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from three_arm import aggregation as A  # noqa: E402  (registers the maps)
from three_arm.run import Config, log_regret, paired, run_bo  # noqa: E402
from three_arm.test_functions import DTYPE, make_problem  # noqa: E402
from three_arm import arms as _arms  # noqa: E402


class FittedCompositeCRN(_arms.FittedCompositeArm):
    """composite_mle with the same Monte Carlo normals at every candidate.

    FittedCompositeArm draws fresh normals per candidate, while DirectArm and
    CompositeArm reuse one draw across candidates (common random numbers).  That
    changes the acquisition surface, not the model, so it can move nAUC on a
    problem where the two models are identical (large lead s).  This arm removes
    that difference; it is the fitted-hyperparameter Composite used for the
    practical gain in the paper text.
    """

    name = "composite_mle_crn"

    def sample_f(self, Xc):
        draws = []
        for j, m in enumerate(self.models):
            post = m.posterior(Xc)
            gen = torch.Generator().manual_seed(self.seed * 131 + j)
            eps = torch.randn(self.n, 1, generator=gen, dtype=DTYPE)
            draws.append(post.mean.squeeze(-1).unsqueeze(0)
                         + post.variance.clamp_min(1e-12).sqrt().squeeze(-1).unsqueeze(0) * eps)
        return self.problem.g(torch.stack(draws, dim=-1))


_arms.ARMS["composite_mle_crn"] = FittedCompositeCRN

warnings.filterwarnings("ignore")
ARMS = ["direct", "latent", "composite", "composite_mle", "composite_mle_crn"]
LABEL = {"direct": "BB-GP", "latent": "BB-Ind", "composite": "Comp", "composite_mle": "Comp-MLE",
         "composite_mle_crn": "MLE-CRN"}


def job(map_name, draw, arm, cfg, out: Path) -> str:
    torch.set_num_threads(1)
    torch.set_default_dtype(DTYPE)
    warnings.filterwarnings("ignore")
    cfg = replace(cfg, draw_seed=draw)
    p = make_problem(map_name, d=cfg.d, lengthscale=cfg.lengthscale, draw_seed=draw, kernel=cfg.kernel)
    with torch.no_grad():
        from torch.quasirandom import SobolEngine
        ref = SobolEngine(p.d, scramble=True, seed=31337).draw(1 << 14).to(DTYPE)
        f_med = p.f(ref).median().item()
    t0 = time.time()
    runs = [run_bo(p, arm, s, cfg) for s in range(cfg.seeds)]
    path = out / f"{map_name}@d{draw}@{arm}.json"
    out.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"map": map_name, "draw": draw, "arm": arm, "config": asdict(cfg),
                                "f_min": p.f_min, "f_med": f_med, "switch": A.switch_stats(p),
                                "seconds": time.time() - t0, "results": runs}))
    return f"{path.name} ({time.time() - t0:.0f}s)"


def nauc(r, f_min, f_med):
    """1 - mean normalised gap over the adaptive evaluations; gap 1 = median f, 0 = optimum."""
    g = [min(max((v - f_min) / (f_med - f_min), 0.0), 1.0) for v in r["best"][1:]]
    return 1 - sum(g) / len(g)


def collect(out: Path):
    swfile = out.parent / f"{out.name}_switch.json"   # switch_stats recomputed with top_lead
    sw_all = json.loads(swfile.read_text()) if swfile.exists() else {}
    pooled = {}
    for p in sorted(out.glob("*.json")):
        b = json.loads(p.read_text())
        acc = pooled.setdefault(b["map"], {"sw": {}, "arms": {}})
        acc["sw"][b["draw"]] = sw_all.get(f"{b['map']}@d{b['draw']}", b["switch"])
        acc["arms"].setdefault(b["arm"], {})[b["draw"]] = [
            (nauc(r, b["f_min"], b["f_med"]), log_regret(r["best"][-1], b["f_min"])) for r in b["results"]]
    rows = []
    key = lambda n: (int(n.split("_k")[1].split("_")[0]), float(n.split("_s")[1]))
    for name in sorted(pooled, key=key):
        acc = pooled[name]
        draws = sorted(set.intersection(*[set(v) for v in acc["arms"].values()]))
        if not draws:
            continue
        vals = {a: [x for d in draws for x in acc["arms"][a][d]] for a in acc["arms"]}
        k, s = key(name)
        sw = [acc["sw"][d] for d in draws]
        row = {"map": name, "k": k, "s": s, "draws": len(draws), "n": len(next(iter(vals.values()))),
               "lead_share": sum(x["lead_share"] for x in sw) / len(sw),
               "switch_nn": sum(x["switch_nn"] for x in sw) / len(sw),
               "top_lead": sum(x.get("top_lead", math.nan) for x in sw) / len(sw)}
        for a, v in vals.items():
            row[f"nauc_{a}"] = sum(x[0] for x in v) / len(v)
            row[f"reg_{a}"] = sum(x[1] for x in v) / len(v)
        N = {a: [x[0] for x in v] for a, v in vals.items()}
        R = {a: [x[1] for x in v] for a, v in vals.items()}
        for lab, (a, b) in {"total": ("composite_mle", "direct"), "total_crn": ("composite_mle_crn", "direct"), "total_exact": ("composite", "direct"),
                            "prior": ("latent", "direct"), "info": ("composite", "latent")}.items():
            if a in N and b in N:
                row[f"d_{lab}"] = paired(N[a], N[b])
                row[f"r_{lab}"] = paired(R[b], R[a])   # log-regret: > 0 favours a
        rows.append(row)

    arms = [a for a in ARMS if any(f"nauc_{a}" in r for r in rows)]
    f = lambda t: f"{t[0]:+.3f}±{t[1]:.3f}" if t else "      -     "
    print(f"{'map':16s} {'n':>3s} {'lead':>5s} {'top':>5s} {'sw':>5s} | " + " ".join(f"{LABEL[a]:>8s}" for a in arms)
          + " | ΔnAUC  total(MLE)   total(MLE,CRN) total(exact)   prior(Ind-BB)  info(Comp-Ind)")
    for r in rows:
        print(f"{r['map']:16s} {r['n']:3d} {r['lead_share']:5.2f} {r['top_lead']:5.2f} {r['switch_nn']:5.3f} | "
              + " ".join(f"{r.get('nauc_' + a, math.nan):8.3f}" for a in arms) + " | "
              + "  ".join(f(r.get(f"d_{x}")) for x in ("total", "total_crn", "total_exact", "prior", "info")))
    print("nAUC: higher is better (1 - mean normalised gap; gap 1 = median f).  Δ > 0 favours the first arm named.")
    print("lead = share of x where component 0 binds; top = same among the best 1% of x; sw = P(binding component changes over a 0.05 step).")
    print("\nfinal log10 regret differences (> 0 favours first arm):")
    for r in rows:
        print(f"{r['map']:16s} " + "  ".join(f(r.get(f"r_{x}")) for x in ("total", "total_crn", "total_exact", "prior", "info")))
    (out.parent / f"{out.name}_summary.json").write_text(json.dumps(rows, indent=1))
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--ks", nargs="+", type=int, default=list(A.KS))
    ap.add_argument("--ss", nargs="+", type=float, default=list(A.SS))
    ap.add_argument("--draws", nargs="+", type=int, default=[0, 1, 2, 3])
    ap.add_argument("--arms", nargs="+", default=ARMS[:4], choices=ARMS)
    ap.add_argument("--seeds", type=int, default=4)
    ap.add_argument("--budget", type=int, default=30)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--skip-existing", action="store_true")
    ap.add_argument("--time-limit", type=float, default=0,
                    help="stop submitting new jobs after this many seconds (for ~30 min chunks)")
    ap.add_argument("--collect", action="store_true")
    ap.add_argument("--out", default="results/aggregation")
    args = ap.parse_args()
    out = Path(args.out)
    if args.collect:
        collect(out)
        return
    A.register(args.ks, args.ss)
    cfg = Config(budget=args.budget, seeds=args.seeds, kernel="rbf")
    # cheap arms first so every condition has its baselines before the MCMC arm
    order = {a: i for i, a in enumerate(["composite", "direct", "composite_mle", "latent", "composite_mle_crn"])}
    jobs = sorted(itertools.product([A.name(k, s) for k in args.ks for s in args.ss], args.draws, args.arms),
                  key=lambda j: (order[j[2]], j[1], j[0]))
    if args.skip_existing:
        jobs = [j for j in jobs if not (out / f"{j[0]}@d{j[1]}@{j[2]}.json").exists()]
    print(f"{len(jobs)} jobs", flush=True)
    t0 = time.time()
    with cf.ProcessPoolExecutor(max_workers=args.jobs) as ex:
        pending, it = set(), iter(jobs)
        while True:
            while len(pending) < args.jobs and not (args.time_limit and time.time() - t0 > args.time_limit):
                j = next(it, None)
                if j is None:
                    break
                pending.add(ex.submit(job, *j, cfg, out))
            if not pending:
                break
            done, pending = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for d in done:
                print(d.result(), flush=True)
    collect(out)


if __name__ == "__main__":
    main()
