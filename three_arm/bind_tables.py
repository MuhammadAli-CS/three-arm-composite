"""Summarise the controlled binding experiment (constraints.BindingProblem).

For each pass rate rho, the ``in`` and ``out`` conditions share the h_0 draw,
the pass rate and the initial designs, and differ only in where the constraint
sits relative to the unconstrained optimum.  Reported per condition, over all
(draw, design) pairs:

    nAUC      1 - mean normalised gap (best - f_min) / (M - f_min) over the
              adaptive evaluations, f_min the constrained reference optimum
    gap       final normalised gap
and paired differences (positive favours the first-named arm):
    Comp - BB-GP        composite_mle - direct  (fitted hyperparameters, the practical comparison)
    Comp - BB-Induced   composite - latent      (same exact prior: the information channel)
    BB-Induced - BB-GP  latent - direct         (knowing g and the prior)
and, paired over (draw, design), the out-minus-in change in Comp - BB-GP.

    python three_arm/bind_tables.py results/constraints_bind          # text
    python three_arm/bind_tables.py results/constraints_bind --tex    # LaTeX rows
"""
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_arm.run import paired  # noqa: E402

args = [a for a in sys.argv[1:] if not a.startswith("--")]
tex = "--tex" in sys.argv
out = Path(args[0] if args else "results/constraints_bind")
NAMES = {"composite_mle_crn": "Comp (CRN)", "random": "Random", "direct": "BB-GP", "latent": "BB-Induced",
         "composite_mle": "Comp (MLE)", "composite": "Comp (prior)"}

pooled = {}
crn = out.parent / (out.name + "_crn")      # composite_mle_crn, run separately
extra = {p.name: json.loads(p.read_text()) for p in sorted(crn.glob("*.json"))} if crn.exists() else {}
for p in sorted(out.glob("*.json")):
    b = json.loads(p.read_text())
    rho, mode = re.match(r"bind_I1_r([0-9.]+)_(in|out|slack)", b["map"]).groups()
    desc = b["describe"]
    if p.name in extra:
        b["results"].update(extra[p.name]["results"])
    elif extra:
        continue                             # keep only pairs that have the fixed arm
    acc = pooled.setdefault((float(rho), mode), {"runs": {}, "top1": [], "keys": []})
    acc["top1"].append(float(re.search(r"top-1% pass share ([0-9.]+)", desc).group(1)))
    M = b.get("M")
    for a, runs in b["results"].items():
        acc["runs"].setdefault(a, []).extend(dict(r, f_min=b["f_min"], M=M, draw=b["draw"], seed=i)
                                            for i, r in enumerate(runs))


def nauc(r):
    M = r["M"]
    gaps = [(v - r["f_min"]) / (M - r["f_min"]) for v in r["best"][1:]]
    return 1 - sum(gaps) / len(gaps), gaps[-1]


def _fill_M():
    """M = max h_0 on the reference set; any run that starts infeasible reveals it."""
    from three_arm.constraints import make_constraint_problem
    cache = {}
    for acc in pooled.values():
        for runs in acc["runs"].values():
            for r in runs:
                if r["M"] is None:
                    if r["draw"] not in cache:
                        cache[r["draw"]] = make_constraint_problem(
                            "obj_I1_r1_full_c0", draw_seed=r["draw"], kernel="rbf").M
                    r["M"] = cache[r["draw"]]


_fill_M()
arms = ["random", "direct", "latent", "composite_mle", "composite_mle_crn", "composite"]
summary = {}
for key in sorted(pooled, key=lambda k: (-k[0], {'slack': 0, 'in': 1, 'out': 2}[k[1]])):
    acc = pooled[key]
    runs = {a: sorted(acc["runs"][a], key=lambda r: (r["draw"], r["seed"])) for a in arms if a in acc["runs"]}
    A = {a: [nauc(r) for r in rs] for a, rs in runs.items()}
    n = len(next(iter(A.values())))
    row = {"n": n, "top1": sum(acc["top1"]) / len(acc["top1"]),
           "nauc": {a: sum(x[0] for x in v) / n for a, v in A.items()},
           "gap": {a: sum(x[1] for x in v) / n for a, v in A.items()},
           "ids": [(r["draw"], r["seed"]) for r in runs["direct"]]}
    for name, (u, v) in {"crn_dir": ("composite_mle_crn", "direct"), "cmp_dir": ("composite_mle", "direct"), "cmp_lat": ("composite", "latent"),
                         "lat_dir": ("latent", "direct")}.items():
        if u in A and v in A:
            du, dv = [x[0] for x in A[u]], [x[0] for x in A[v]]
            row[name] = (*paired(du, dv), sum(x > y for x, y in zip(du, dv)))
            row[name + "_raw"] = [x - y for x, y in zip(du, dv)]
    summary[key] = row

if not tex:
    print(f"{'rho':>4s} {'mode':4s} {'n':>3s} {'top1%':>6s} | " + " ".join(f"{NAMES[a]:>12s}" for a in arms)
          + " | CompCRN-BBGP (wins)     | Comp-BBGP (wins)        | Comp-Induced (wins)     | Induced-BBGP (wins)")
    for (rho, mode), r in summary.items():
        s = f"{rho:4.0f} {mode:4s} {r['n']:3d} {r['top1']:6.3f} | "
        s += " ".join(f"{r['nauc'].get(a, float('nan')):6.3f}/{r['gap'].get(a, float('nan')):5.3f}" for a in arms)
        for k in ("crn_dir", "cmp_dir", "cmp_lat", "lat_dir"):
            s += f" | {r[k][0]:+.3f}+/-{r[k][1]:.3f} ({r[k][2]:2d}/{r['n']})" if k in r else " | -"
        print(s)
    print("cells: nAUC/final gap; differences are paired nAUC, positive favours the first arm")
    for rho in sorted({k[0] for k in summary}):
        for hi, lo in (("out", "in"), ("out", "slack"), ("in", "slack")):
            if (rho, hi) not in summary or (rho, lo) not in summary:
                continue
            i, o = summary[(rho, lo)], summary[(rho, hi)]
            common = [k for k in o["ids"] if k in i["ids"]]
            for k in ("crn_dir", "cmp_dir", "cmp_lat"):
                if k not in i or k not in o:
                    continue
                di = dict(zip(i["ids"], i[k + "_raw"]))
                do = dict(zip(o["ids"], o[k + "_raw"]))
                m, se = paired([do[c] for c in common], [di[c] for c in common])
                print(f"rho={rho:g}%: {hi} - {lo} of {k}: {m:+.3f}+/-{se:.3f} over {len(common)} pairs")
else:
    for (rho, mode), r in summary.items():
        label = {"out": "outside", "in": "inside, near boundary", "slack": "inside, most slack"}[mode]
        cells = [f"{rho:g}\\%", label, f"{100 * r['top1']:.0f}\\%"]
        cells += [f"{r['nauc'][a]:.3f}" for a in ("direct", "latent", "composite_mle_crn", "composite")]
        cells += [f"${r[k][0]:+.3f}\\pm{r[k][1]:.3f}$ ({r[k][2]}/{r['n']})" for k in ("crn_dir", "cmp_lat", "lat_dir")]
        print(" & ".join(cells) + r" \\")
