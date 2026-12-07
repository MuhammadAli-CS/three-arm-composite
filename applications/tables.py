"""Tables and the passing-fraction figure from results/applications/**/trial_*.npz.

Normalised AUC: with L the median score over a Sobol scan of the design box and U the
best score seen anywhere (scan or any run), each run's best-so-far curve b_t is mapped
to (b_t - L) / (U - L), clipped to [0, 1], and averaged over the 45 evaluations
(trapezoid).  1 means the best known score from the first evaluation on; rows become
comparable across units.  Positive differences mean Composite found better designs sooner.

    python tables.py            # writes ../results/applications/{tables.md,table.tex,gain_vs_passing.pdf}
"""
import json
from pathlib import Path

import numpy as np
from scipy.integrate import trapezoid

from single_objective_bo import sobol_points
from extended_bo import CONFIGS, OUT, factory

OTHERS = ("BlackBox-GP", "cEI", "PassValue", "Random")


def scan(name):
    make, variant, _ = factory(name)
    p = make(variant, 0)
    n = 512 if name.startswith("warehouse") else 4096
    x = 2 * sobol_points(n, p.dimension, 321) - 1
    return p.evaluate(x)[1]


def load(name):
    runs = {}
    for f in sorted((OUT / name).glob("trial_*.npz")):
        try:
            z = np.load(f)
            for m in z["methods"]:
                runs.setdefault(str(m), []).append(z[f"y__{m}"])
            gated, n0 = bool(z["gated"]), int(z["initial"])
        except Exception as e:  # a file cut off by an interrupted run
            print(f"skip {f}: {e}")
    return {m: np.array(v) for m, v in runs.items()}, gated, n0


def paired(a, b):
    d = a - b
    return d.mean(), d.std(ddof=1) / np.sqrt(len(d)), int((d > 0).sum()), len(d)


def main():
    rows, cache = [], OUT / "scan_cache.json"
    scans = json.loads(cache.read_text()) if cache.exists() else {}
    for name in CONFIGS:
        runs, gated, n0 = load(name)
        if not runs:
            continue
        if name not in scans:
            s = scan(name)
            scans[name] = {"median": float(np.median(s)), "max": float(s.max()), "pass": float((s > 0).mean())}
        L = scans[name]["median"]
        U = max(scans[name]["max"], max(v.max() for v in runs.values()))
        best = {m: np.maximum.accumulate(v, axis=1) for m, v in runs.items()}
        nauc = {m: trapezoid(np.clip((b - L) / (U - L), 0, 1), axis=1) / (b.shape[1] - 1) for m, b in best.items()}
        auc = {m: trapezoid(b, axis=1) for m, b in best.items()}
        row = {"name": name, "tag": CONFIGS[name][3], "n": len(runs["Composite GP"]),
               "pass": scans[name]["pass"] if gated else None, "gated": gated,
               "nauc": {m: float(v.mean()) for m, v in nauc.items()},
               "final": {m: float(b[:, -1].mean()) for m, b in best.items()},
               "dauc_raw": paired(auc["Composite GP"], auc["BlackBox-GP"])}
        for o in OTHERS:
            if o in nauc:
                row[f"d_{o}"] = paired(nauc["Composite GP"], nauc[o])
        if gated:
            row["hit"], row["T"] = {}, {}
            y0 = runs["Composite GP"][:, :n0]
            fresh = ~(y0 > 0).any(1)
            for m, v in runs.items():
                ok = v > 0
                row["hit"][m] = float(ok.any(1).mean())
                first = np.where(ok.any(1), ok.argmax(1) + 1, v.shape[1] + 1)
                row["T"][m] = float(first[fresh].mean()) if fresh.any() else None
            row["fresh"] = int(fresh.sum())
        rows.append(row)
    cache.write_text(json.dumps(scans, indent=1))
    (OUT / "summary.json").write_text(json.dumps(rows, indent=1))

    # markdown
    md = ["| configuration | mech. | pass | n | nAUC BB / Comp / cEI / PV / Rand | ΔnAUC Comp−BB (wins) | Comp−cEI | Comp−PV | Comp−Rand | hit BB/Comp/PV | first pass BB/Comp/cEI/PV (no-pass starts) |",
          "|---|---|---|---|---|---|---|---|---|---|---|"]
    f = lambda d: f"{d[0]:+.3f} ± {d[1]:.3f} ({d[2]}/{d[3]})"
    for r in rows:
        na = " / ".join(f"{r['nauc'][m]:.3f}" if m in r["nauc"] else "–" for m in ("BlackBox-GP", "Composite GP", "cEI", "PassValue", "Random"))
        cells = [f(r[f"d_{o}"]) if f"d_{o}" in r else "–" for o in OTHERS]
        hit = " / ".join(f"{r['hit'][m]:.2f}" for m in ("BlackBox-GP", "Composite GP", "PassValue")) if r["gated"] else "–"
        T = (" / ".join("–" if r["T"][m] is None else f"{r['T'][m]:.1f}" for m in ("BlackBox-GP", "Composite GP", "cEI", "PassValue"))
             + f" ({r['fresh']})") if r["gated"] else "–"
        md.append(f"| {r['name']} | {r['tag']} | {'' if r['pass'] is None else format(r['pass'], '.1%')} | {r['n']} | {na} | {cells[0]} | {cells[1]} | {cells[2]} | {cells[3]} | {hit} | {T} |")
    (OUT / "tables.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))

    # LaTeX main table
    tex = [r"\begin{tabular}{llrrrrrr}", r"\toprule",
           r"Benchmark & Mech. & Pass & \multicolumn{2}{c}{nAUC} & $\Delta$nAUC vs BB & vs PassValue & vs cEI \\",
           r" & & & BB & Comp. & (wins) & (wins) & (wins) \\", r"\midrule"]
    g = lambda d: f"{d[0]:+.3f}$\\pm${d[1]:.3f} ({d[2]}/{d[3]})"
    for r in rows:
        tex.append(f"{r['name'].replace('_', ' ')} & {r['tag']} & "
                   + (f"{100 * r['pass']:.1f}\\%" if r["pass"] is not None else "--")
                   + f" & {r['nauc']['BlackBox-GP']:.3f} & {r['nauc']['Composite GP']:.3f} & {g(r['d_BlackBox-GP'])} & "
                   + (g(r["d_PassValue"]) if "d_PassValue" in r else "--") + " & "
                   + (g(r["d_cEI"]) if "d_cEI" in r else "--") + r" \\")
    tex += [r"\bottomrule", r"\end{tabular}"]
    (OUT / "table.tex").write_text("\n".join(tex) + "\n")

    # figure: gain against competition (Spearman) and against the gate (shampoo sweep)
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import FuncFormatter
    from scipy.stats import spearmanr
    from diagnostics import perf_and_slacks
    pts = [r for r in rows if r["gated"] and not r["name"].endswith("-start")]
    for r in pts:
        make, variant, _ = factory(r["name"])
        p = make(variant, 0)
        x = 2 * sobol_points(512 if r["name"].startswith("warehouse") else 4096, p.dimension, 321) - 1
        h, s = p.evaluate(x)
        r["rho"] = float(spearmanr(perf_and_slacks(r["name"], h)[0], s > 0).statistic)
    fig, (a, b) = plt.subplots(1, 2, figsize=(9.0, 3.5), layout="constrained")
    for r in pts:
        d = r["d_BlackBox-GP"]
        a.errorbar(r["rho"], d[0], yerr=d[1], fmt="o", color="#c65d18", ms=5, capsize=2)
        a.annotate(r["name"].replace("_", " "), (r["rho"], d[0]), fontsize=6.5, xytext=(4, 3), textcoords="offset points")
    rr = spearmanr([r["rho"] for r in pts], [r["d_BlackBox-GP"][0] for r in pts]).statistic
    a.set(xlabel="Spearman ρ(performance if passed, passes)", ylabel="ΔnAUC, Composite − BlackBox-GP",
          title=f"A. Gain vs competition (rank corr. {rr:+.2f})")
    sh = [r for r in rows if r["name"] in ("shampoo/loose", "shampoo", "shampoo/tight")]
    for r in sh:
        d = r["d_BlackBox-GP"]
        b.errorbar(100 * r["pass"], d[0], yerr=d[1], fmt="o-", color="#1d5d9b", ms=5, capsize=2)
        b.annotate((r["name"] + "/medium").split("/")[1], (100 * r["pass"], d[0]),
                   fontsize=7, xytext=(4, 3), textcoords="offset points")
    b.plot([100 * r["pass"] for r in sh], [r["d_BlackBox-GP"][0] for r in sh], color="#1d5d9b", lw=1)
    b.set_xscale("log")
    b.set_xticks([100 * r["pass"] for r in sh])
    b.xaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:.1f}"))
    b.xaxis.set_minor_formatter(FuncFormatter(lambda v, _: ""))
    b.set(xlabel="Designs passing every check (%)", title="B. Shampoo gate sweep")
    for ax in (a, b):
        ax.axhline(0, color="#687382", lw=0.8)
        ax.grid(alpha=0.25)
    fig.savefig(OUT / "gain_figure.pdf")
    fig.savefig(OUT / "gain_figure.png", dpi=200)
    (OUT / "summary.json").write_text(json.dumps(rows, indent=1))

if __name__ == "__main__":
    main()
