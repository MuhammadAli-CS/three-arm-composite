"""Summarise the competing-objective constraint family (constraints.ObjectiveProblem).

Per problem, pooled over (draw, initial design) pairs whose initial design is infeasible:
    hit       fraction of runs that found a feasible point
    T         adaptive evaluations to the first feasible point (budget + 1 if never)
    gap       final normalised gap (best - f_min) / (M - f_min); 1 = nothing feasible found,
              0 = the reference optimum (can go slightly negative: f_min is a Sobol estimate)
    nAUC      1 - mean normalised gap over the adaptive evaluations (higher is better)
and paired Composite-minus-direct differences (positive favours Composite).

    python three_arm/obj_tables.py results/constraints_obj
"""
import json
from functools import lru_cache
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_arm.run import paired  # noqa: E402


@lru_cache(None)
def _M(draw):
    """max h_0 on the reference set; h_0 depends only on the draw, not on I or c."""
    from three_arm.constraints import make_constraint_problem
    return make_constraint_problem("obj_I1_r1_full_c0", draw_seed=draw).M

out = Path(sys.argv[1] if len(sys.argv) > 1 else "results/constraints_obj")
pooled = {}
for p in sorted(out.glob("*.json")):
    b = json.loads(p.read_text())
    m = re.search(r"Spearman\(-h0, binding slack\)=([+-][0-9.]+)", b["describe"])
    acc = pooled.setdefault(b["map"], {"rho": float(m.group(1)) if m else float("nan"), "runs": {}})
    # an infeasible design scores exactly M, so any run that starts infeasible reveals it
    M = _M(b["draw"])
    for a, runs in b["results"].items():
        acc["runs"].setdefault(a, []).extend(dict(r, f_min=b["f_min"], M=M, B=b["config"]["budget"]) for r in runs)

arms = ["random", "direct", "composite_mle"]
print("n = runs starting infeasible (hit and T use these); gap, nAUC and wins use all runs")
print(f"{'problem':22s} {'rho':>6s} {'n':>3s} | " + " | ".join(f"{a[:9]:>9s} hit/T/gap" for a in arms)
      + " | dT (cmp-dir)   | dnAUC (cmp-dir)  wins")
for name, acc in pooled.items():
    runs = acc["runs"]
    n = len(runs["direct"])
    keep = [i for i in range(n) if not runs["direct"][i]["feasible_at_start"]]
    stats, T, nauc = {}, {}, {}
    for a in arms:
        rs = [runs[a][i] for i in keep]
        T[a] = [r["t_first"] or r["B"] + 1 for r in rs]
        gaps = [[(v - r["f_min"]) / (r["M"] - r["f_min"]) for v in r["best"][1:]] for r in runs[a]]
        nauc[a] = [1 - sum(g) / len(g) for g in gaps]
        stats[a] = (sum(t <= r["B"] for t, r in zip(T[a], rs)) / max(len(rs), 1),
                    sum(T[a]) / max(len(rs), 1), sum(g[-1] for g in gaps) / len(gaps))
    dT = paired(T["direct"], T["composite_mle"]) if len(keep) > 1 else (float("nan"),) * 2
    dA = paired(nauc["composite_mle"], nauc["direct"])
    wins = sum(c > d for c, d in zip(nauc["composite_mle"], nauc["direct"]))
    keep_n = len(keep)
    print(f"{name:22s} {acc['rho']:+6.2f} {len(keep):3d} | "
          + " | ".join(f"{stats[a][0]:4.2f}/{stats[a][1]:4.1f}/{stats[a][2]:5.3f}" for a in arms)
          + f" | {dT[0]:+6.2f}+/-{dT[1]:4.2f} | {dA[0]:+6.3f}+/-{dA[1]:5.3f} {wins}/{n}")
print("rho = Spearman(-h0, binding slack) on the reference set; c = 0 is the non-competing control.")
