"""LaTeX tables for note/constraints.tex from the constraint result folders.

    python three_arm/constraint_tex.py > note/constraints_tables.tex
"""
import json
from functools import lru_cache
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_arm.run import log_regret, paired  # noqa: E402


@lru_cache(None)
def _M(draw):
    """max h_0 on the reference set; h_0 depends only on the draw, not on I or c."""
    from three_arm.constraints import make_constraint_problem
    return make_constraint_problem("obj_I1_r1_full_c0", draw_seed=draw).M

R = Path("results")


def pool(folder, *extras):
    """Pool a result folder by problem; arms found in each extra folder (same
    file names) are merged in, truncated to the base folder's budget."""
    out = {}
    for p in sorted(folder.glob("*.json")):
        b = json.loads(p.read_text())
        for extra in extras:
            if extra is None:
                continue
            q = extra / p.name
            if q.exists():
                B = b["config"]["budget"]
                for a, rs in json.loads(q.read_text())["results"].items():
                    b["results"][a] = [dict(r, best=r["best"][:B + 1],
                                            t_first=r["t_first"] if r["t_first"] and r["t_first"] <= B else None)
                                       for r in rs]
        acc = out.setdefault(b["map"], {"runs": {}, "desc": b["describe"]})
        M = None
        if b["map"].startswith("obj"):
            M = _M(b["draw"])
        for a, rs in b["results"].items():
            acc["runs"].setdefault(a, []).extend(dict(r, f_min=b["f_min"], M=M, B=b["config"]["budget"]) for r in rs)
    return out


def first(acc, arms):
    runs = acc["runs"]
    n = len(runs["direct"])
    keep = [i for i in range(n) if not runs["direct"][i]["feasible_at_start"]]
    T = {a: [runs[a][i]["t_first"] or runs[a][i]["B"] + 1 for i in keep] for a in arms if a in runs}
    B = runs["direct"][0]["B"]
    hit = {a: sum(t <= B for t in T[a]) / len(keep) for a in T}
    return keep, T, hit, B


def label(name):
    m = re.match(r"(feas|soft|obj)_I(\d+)_r([0-9.]+)_(full|sub)(?:_[tc]([0-9.]+))?", name)
    kind, I, rho, dep, k = m.groups()
    s = f"$I={I}$, $\\rho={rho}\\%$, {dep}"
    if kind == "soft":
        s += f", $\\tau={k}$"
    if kind == "obj":
        s += f", $c={k}$"
    return s


def f2(x):
    return f"{x:.2f}"


def pm(d, k=1):
    return f"${d[0]:+.{k}f}\\pm{d[1]:.{k}f}$"


def main():
    # -------------------------------------------------- hard grid with classifier
    print("% Table: hard feasibility grid, five arms")
    print(r"\begin{tabular}{@{}lrrrrrrr@{}}\toprule")
    print(r" & \multicolumn{4}{c}{Hit rate} & \multicolumn{2}{c}{Evaluations to first feasible} & \\ \cmidrule(lr){2-5}\cmidrule(lr){6-7}")
    print(r"Problem & Random & GP on $y$ & GP classifier & Composite & GP on $y$ & Composite & $\Delta T$ \\ \midrule")
    for name, acc in pool(R / "constraints", R / "constraints_gpc", R / "constraints_crn").items():
        if not name.startswith("feas"):
            continue
        cmp = "composite_mle_crn" if "composite_mle_crn" in acc["runs"] else "composite_mle"
        keep, T, hit, B = first(acc, ["random", "direct", "gpc", cmp])
        dT = paired(T["direct"], T[cmp])
        print(f"{label(name)} & {f2(hit['random'])} & {f2(hit['direct'])} & {f2(hit['gpc'])} & {f2(hit[cmp])}"
              f" & {sum(T['direct'])/len(keep):.1f} & {sum(T[cmp])/len(keep):.1f} & {pm(dT)} \\\\")
    print(r"\bottomrule\end{tabular}")
    print()

    # -------------------------------------------------- BlackBox-Induced split
    print("% Table: knowing g vs observing h, I = 1")
    print(r"\begin{tabular}{@{}lrrrrrr@{}}\toprule")
    print(r" & \multicolumn{3}{c}{Evaluations to first feasible} & \multicolumn{3}{c}{Paired differences} \\ \cmidrule(lr){2-4}\cmidrule(lr){5-7}")
    print(r"Gate & BlackBox-GP & BB-Induced & Composite & knowing $g$ ($\Delta T$) & observing $h$ ($\Delta T$) & observing $h$ ($\Delta\log_{10}$ regret) \\ \midrule")
    for name, acc in pool(R / "constraints_induced").items():
        keep, T, hit, B = first(acc, ["direct", "latent", "composite"])
        runs = acc["runs"]
        reg = {a: [log_regret(r["best"][-1], r["f_min"]) for r in runs[a]] for a in ("latent", "composite")}
        g = "hard" if name.startswith("feas") else "$\\tau=" + name.split("_t")[1] + "$"
        print(f"{g} & {sum(T['direct'])/len(keep):.1f} & {sum(T['latent'])/len(keep):.1f} & {sum(T['composite'])/len(keep):.1f}"
              f" & {pm(paired(T['direct'], T['latent']))} & {pm(paired(T['latent'], T['composite']))}"
              f" & {pm(paired(reg['latent'], reg['composite']), 2)} \\\\")
    print(r"\bottomrule\end{tabular}")
    print()

    # -------------------------------------------------- competing objective
    for folder in ("constraints_obj", "constraints_obj20"):
        if not (R / folder).exists():
            continue
        print(f"% Table: competing objective ({folder})")
        print(r"\begin{tabular}{@{}lrrrrrrr@{}}\toprule")
        print(r" & & \multicolumn{2}{c}{Hit rate} & \multicolumn{2}{c}{Final gap} & & \\ \cmidrule(lr){3-4}\cmidrule(lr){5-6}")
        print(r"Problem & $\rho_s$ & GP on $y$ & Composite & GP on $y$ & Composite & $\Delta$nAUC & Wins \\ \midrule")
        crn = R / (folder + "_crn")       # fitted Composite with common random numbers, if rerun
        for name, acc in sorted(pool(R / folder, crn if crn.exists() else None).items(),
                                key=lambda kv: (kv[0].split("_c")[0], float(kv[0].split("_c")[1]))):
            cmp = "composite_mle_crn" if "composite_mle_crn" in acc["runs"] else "composite_mle"
            keep, T, hit, B = first(acc, ["direct", cmp])
            runs = acc["runs"]
            gap, nauc = {}, {}
            for a in ("direct", cmp):
                gs = [[(v - r["f_min"]) / (r["M"] - r["f_min"]) for v in r["best"][1:]] for r in runs[a]]
                gap[a] = sum(g[-1] for g in gs) / len(gs)
                nauc[a] = [1 - sum(g) / len(g) for g in gs]
            d = paired(nauc[cmp], nauc["direct"])
            wins = sum(x > y for x, y in zip(nauc[cmp], nauc["direct"]))
            rho = float(re.search(r"binding slack\)=([+-][0-9.]+)", acc["desc"]).group(1))
            print(f"{label(name)} & ${rho:+.2f}$ & {f2(hit['direct'])} & {f2(hit[cmp])} & {gap['direct']:.3f} & {gap[cmp]:.3f}"
                  f" & {pm(d, 3)} & {wins}/{len(runs['direct'])} \\\\")
        print(r"\bottomrule\end{tabular}")
        print()


if __name__ == "__main__":
    main()
