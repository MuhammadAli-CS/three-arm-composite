"""Rows of the paper's constraint tables (paper/main.tex, Table tab:comp and the
S5 summary), always from the fitted-Composite arm with common random numbers.

    python three_arm/paper_constraint_rows.py

Definitions (same as obj_tables.py / constraint_tex.py):
    hit, dT   over (draw, design) pairs whose initial design is infeasible
    nAUC      1 - mean normalised gap over the adaptive evaluations, all pairs
    wins      pairs where Composite's nAUC beats BlackBox-GP's
Exits with an error if a condition lacks the composite_mle_crn arm, so the
paper can never silently fall back to the old arm.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_arm.constraint_tex import R, first, pool  # noqa: E402
from three_arm.run import paired  # noqa: E402

CMP = "composite_mle_crn"


def need(acc, name):
    if CMP not in acc["runs"]:
        sys.exit(f"{name}: no {CMP} results; run three_arm/crn_rerun.sh first")
    if len(acc["runs"][CMP]) != len(acc["runs"]["direct"]):
        sys.exit(f"{name}: {CMP} has {len(acc['runs'][CMP])} runs, direct has {len(acc['runs']['direct'])}")


def obj_rows(folder):
    accs = pool(R / folder, R / (folder + "_crn"))
    for name, acc in sorted(accs.items(), key=lambda kv: (kv[0].split("_c")[0], float(kv[0].split("_c")[1]))):
        need(acc, name)
        keep, T, hit, B = first(acc, ["direct", CMP])
        runs = acc["runs"]
        nauc = {a: [1 - sum((v - r["f_min"]) / (r["M"] - r["f_min"]) for v in r["best"][1:]) / (len(r["best"]) - 1)
                    for r in runs[a]] for a in ("direct", CMP)}
        d = paired(nauc[CMP], nauc["direct"])
        wins = sum(x > y for x, y in zip(nauc[CMP], nauc["direct"]))
        rho = float(re.search(r"binding slack\)=([+-][0-9.]+)", acc["desc"]).group(1))
        I, c = re.match(r"obj_I(\d+)_r[0-9.]+_full_c([0-9.]+)", name).groups()
        dT = (f"${paired(T['direct'], T[CMP])[0]:+.1f}\\pm{paired(T['direct'], T[CMP])[1]:.1f}$"
              if len(keep) > 1 and hit["direct"] < 1 else "--")
        print(f"$I={I}$, $c={c}$ & ${rho:+.2f}$ & {len(keep)} & {hit['direct']:.2f} / {hit[CMP]:.2f} & {dT}"
              f" & ${d[0]:+.3f}\\pm{d[1]:.3f}$ & {wins}/{len(nauc[CMP])} \\\\")


def hard_rows():
    accs = pool(R / "constraints", R / "constraints_gpc", R / "constraints_crn")
    lo = {"direct": 1, "gpc": 1, CMP: 1}
    hi = {"direct": 0, "gpc": 0, CMP: 0}
    for name, acc in accs.items():
        if not name.startswith("feas"):
            continue
        need(acc, name)
        keep, T, hit, B = first(acc, ["direct", "gpc", CMP])
        dT = paired(T["direct"], T[CMP])
        print(f"{name:20s} n={len(keep):2d} hit BB {hit['direct']:.2f} GPC {hit['gpc']:.2f} Comp {hit[CMP]:.2f}"
              f"  T BB {sum(T['direct'])/len(keep):5.1f} Comp {sum(T[CMP])/len(keep):5.1f}  dT {dT[0]:+5.1f}+/-{dT[1]:.1f}")
        for a in lo:
            lo[a], hi[a] = min(lo[a], hit[a]), max(hi[a], hit[a])
    print("hit-rate ranges:", {a: (round(lo[a], 2), round(hi[a], 2)) for a in lo})


if __name__ == "__main__":
    print("% 1% feasible (budget 60)")
    obj_rows("constraints_obj")
    print("% 20% feasible (budget 40)")
    obj_rows("constraints_obj20")
    print("% hard grid")
    hard_rows()
