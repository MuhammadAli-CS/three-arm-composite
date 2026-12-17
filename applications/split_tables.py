"""Prior vs information split on the benchmarks, from results/applications_induced.

Same normalised AUC as tables.py (L = scan median, U = best score seen in the scan or in
any run of either result set).  Per configuration, paired over trials:

    prior       nAUC(BlackBox-Induced) - nAUC(BlackBox-GP fixed)
    info        nAUC(Composite fixed)  - nAUC(BlackBox-Induced)
    total       nAUC(Composite fixed)  - nAUC(BlackBox-GP fixed)  = prior + info
    MLE total   nAUC(Composite GP)     - nAUC(BlackBox-GP), the main table's gain

    python split_tables.py   # writes ../results/applications_induced/{split.md,split.tex,split.json}
"""
import json

import numpy as np
from scipy.integrate import trapezoid

from extended_bo import CONFIGS, OUT as MAIN
from induced_bo import OUT
from tables import scan

FIX = ("BlackBox-GP (fixed)", "BlackBox-Induced", "Composite (fixed)")
MLE = ("BlackBox-GP", "Composite GP")


def load(name):
    runs, misfit, trials = {}, [], []
    for f in sorted((OUT / name).glob("trial_*.npz")):
        g = MAIN / name / f.name
        if not g.exists():
            continue
        a, b = np.load(f), np.load(g)
        for m in FIX:
            runs.setdefault(m, []).append(a[f"y__{m}"])
        for m in MLE:
            runs.setdefault(m, []).append(b[f"y__{m}"])
        st = a["stats__BlackBox-Induced"]
        misfit.append(st[:, 0].mean() if len(st) else np.nan)
        trials.append(f.stem)
    return {m: np.array(v) for m, v in runs.items()}, np.array(misfit), bool(a["gated"]) if trials else None


def paired(a, b):
    d = a - b
    return float(d.mean()), float(d.std(ddof=1) / np.sqrt(len(d))), int((d > 0).sum()), len(d)


def main():
    cache = MAIN / "scan_cache.json"
    scans = json.loads(cache.read_text()) if cache.exists() else {}
    rows = []
    for name in CONFIGS:
        runs, misfit, gated = load(name)
        if not runs:
            continue
        if name not in scans:
            s = scan(name)
            scans[name] = {"median": float(np.median(s)), "max": float(s.max()), "pass": float((s > 0).mean())}
        L = scans[name]["median"]
        U = max(scans[name]["max"], max(v.max() for v in runs.values()))
        nauc = {m: trapezoid(np.clip((np.maximum.accumulate(v, 1) - L) / (U - L), 0, 1), axis=1) / (v.shape[1] - 1)
                for m, v in runs.items()}
        bb, ind, cmp_ = (nauc[m] for m in FIX)
        row = {"name": name, "tag": CONFIGS[name][3], "n": len(bb), "gated": gated,
               "pass": scans[name]["pass"] if gated else None,
               "nauc": {m: float(v.mean()) for m, v in nauc.items()},
               "prior": paired(ind, bb), "info": paired(cmp_, ind), "total": paired(cmp_, bb),
               "mle_total": paired(nauc["Composite GP"], nauc["BlackBox-GP"]),
               "fix_vs_mle_comp": paired(cmp_, nauc["Composite GP"]),
               "misfit": float(np.nanmean(misfit))}
        t = row["total"][0]
        row["info_share"] = row["info"][0] / t if abs(t) > 2 * row["total"][1] and t > 0 else None
        rows.append(row)
    cache.write_text(json.dumps(scans, indent=1))
    (OUT / "split.json").write_text(json.dumps(rows, indent=1))

    f = lambda d: f"{d[0]:+.3f} ± {d[1]:.3f} ({d[2]}/{d[3]})"
    md = ["| configuration | mech. | pass | n | nAUC BB-fix / Induced / Comp-fix | prior: Ind−BB (wins) "
          "| information: Comp−Ind (wins) | total: Comp−BB, fixed | info share | main-table total (MLE) | sampler misfit |",
          "|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        na = " / ".join(f"{r['nauc'][m]:.3f}" for m in FIX)
        share = "–" if r["info_share"] is None else f"{100 * r['info_share']:.0f}%"
        md.append(f"| {r['name']} | {r['tag']} | {'' if r['pass'] is None else format(r['pass'], '.1%')} | {r['n']} "
                  f"| {na} | {f(r['prior'])} | {f(r['info'])} | {f(r['total'])} | {share} | {f(r['mle_total'])} "
                  f"| {100 * r['misfit']:.2f}% |")
    (OUT / "split.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))

    g = lambda d: f"${d[0]:+.3f}\\pm{d[1]:.3f}$"
    tex = [r"\begin{tabular}{lllrrrr}", r"\toprule",
           r"Benchmark & Mech. & Pass & Prior channel & Information channel & Total (fixed) & Total (MLE) \\",
           r" & & & Induced $-$ BB & Composite $-$ Induced & & \\", r"\midrule"]
    for r in rows:
        tex.append(f"{r['name'].replace('_', ' ')} & {r['tag']} & "
                   + (f"{100 * r['pass']:.1f}\\%" if r["pass"] is not None else "--")
                   + f" & {g(r['prior'])} & {g(r['info'])} & {g(r['total'])} & {g(r['mle_total'])} \\\\")
    tex += [r"\bottomrule", r"\end{tabular}"]
    (OUT / "split.tex").write_text("\n".join(tex) + "\n")


if __name__ == "__main__":
    main()
