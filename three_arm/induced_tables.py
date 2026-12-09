"""Summarise the BlackBox-Induced split on the I = 1 constraint problems.

Three comparisons on the same paired (draw, initial design) runs:
    knowing g     BlackBox-GP (direct)  vs BlackBox-Induced (latent):  same data y, different prior
    observing h   BlackBox-Induced      vs Composite (known prior):    same prior, different data
    fitted        BlackBox-GP           vs Composite (fitted, composite_mle)
Plus the GP-classifier and random-search baselines.

    python three_arm/induced_tables.py results/constraints_induced
"""
import json, math, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_arm.run import log_regret, paired  # noqa: E402

out = Path(sys.argv[1] if len(sys.argv) > 1 else "results/constraints_induced")
pooled = {}
for p in sorted(out.glob("*.json")):
    b = json.loads(p.read_text())
    acc = pooled.setdefault(b["map"], {})
    for a, runs in b["results"].items():
        acc.setdefault(a, []).extend(dict(r, f_min=b["f_min"], B=b["config"]["budget"]) for r in runs)

PAIRS = [("knowing g", "direct", "latent"), ("observing h", "latent", "composite"),
         ("fitted", "direct", "composite_mle"), ("GPC vs fitted comp.", "gpc", "composite_mle")]
for name, runs in pooled.items():
    arms = list(runs)
    n = len(runs[arms[0]])
    keep = [i for i in range(n) if not runs[arms[0]][i]["feasible_at_start"]]
    B = runs[arms[0]][0]["B"]
    T = {a: [runs[a][i]["t_first"] or B + 1 for i in keep] for a in arms}
    R = {a: [log_regret(r["best"][-1], r["f_min"]) for r in runs[a]] for a in arms}
    print(f"\n{name}   pairs={len(keep)} (dropped {n - len(keep)} feasible starts)")
    print("  arm            hit    mean T   final log10 regret")
    for a in arms:
        print(f"  {a:13s} {sum(t <= B for t in T[a]) / len(keep):5.2f} {sum(T[a]) / len(keep):8.1f} {sum(R[a]) / n:10.2f}")
    for lab, a, b in PAIRS:
        if a in runs and b in runs:
            dT, sT = paired(T[a], T[b])
            dR, sR = paired(R[a], R[b])
            print(f"  {lab:20s} {a}->{b}:  dT {dT:+6.2f}+/-{sT:4.2f}   dlogreg {dR:+5.2f}+/-{sR:4.2f}")
print("\nd > 0 favours the second arm (fewer evaluations, lower regret).")
