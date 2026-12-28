"""Figure 2 of the paper: simple-regret curves from stored runs (no BO is run here).

    python three_arm/paper_regret_fig.py

Top row: three_arm/prop_bo.py grid (results/prop_general/bo), exact shared prior for
BlackBox-Induced and Composite. Bottom row: three_arm/results_matern2, one
intermediate, both models fitted. Lines are medians, bands interquartile ranges.
"""
import json
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
C = {"direct": ("#666666", "-", "BlackBox-GP"), "induced": ("#D55E00", "--", "BlackBox-Induced"),
     "composite": ("#0072B2", "-", "Composite")}
TOP = [("holds:identity", "$y_1+y_2$, separable"), ("holds:exp", "$\\exp(y_1+y_2)$, separable"),
       ("nonsep:r2", "$y_1+y_2$, lengthscale ratio 2"), ("noisy:tau0.1", "soft constraint, $\\tau=0.1$")]
BOTTOM = [("identity", "$z$"), ("mono3", "$z^3$"), ("shiftsq_c0", "$z^2$"), ("shiftsq_c1", "$(z-1)^2$")]


def matern(name):
    out = {"direct": [], "composite": []}
    for d in range(4):
        b = json.loads((ROOT / "three_arm/results_matern2" / f"{name}{f'@d{d}' if d else ''}.json").read_text())
        for arm, key in (("direct", "direct"), ("composite", "composite_mle")):
            out[arm] += [np.log10(np.maximum(np.array(r["best"]) - b["f_min"], 1e-14)) for r in b["results"][key]]
    return {a: np.array(v) for a, v in out.items()}


def main():
    plt.rcParams.update({"font.size": 7, "pdf.fonttype": 42, "font.family": "DejaVu Sans", "axes.spines.top": False,
                         "axes.spines.right": False, "axes.linewidth": 0.6, "axes.titlesize": 7,
                         "legend.frameon": False})
    grid = {r["cond"]: r["curves"] for r in json.loads((ROOT / "results/prop_general/bo/summary.json").read_text())}
    fig, ax = plt.subplots(2, 4, figsize=(6.75, 2.9))
    panels = [({a: np.array(v) for a, v in grid[k].items()}, t) for k, t in TOP] + [(matern(k), t) for k, t in BOTTOM]
    for a, (curves, title) in zip(ax.flat, panels):
        for arm in ("direct", "composite", "induced"):
            if arm not in curves:
                continue
            col, ls, _ = C[arm]
            lo, mid, hi = np.quantile(curves[arm], [0.25, 0.5, 0.75], axis=0)
            t = np.arange(len(mid))
            a.fill_between(t, lo, hi, color=col, alpha=0.13, lw=0)
            a.plot(t, mid, color=col, ls=ls, lw=1.4)
        a.set_title(title, pad=3)
        a.set_xlim(0, len(mid) - 1)
    for a in ax[:, 0]:
        a.set_ylabel("$\\log_{10}$ simple regret")
    fig.supxlabel("evaluations after the initial design", fontsize=7, y=0.075)
    fig.legend([plt.Line2D([], [], color=c, ls=s, lw=1.4) for c, s, _ in C.values()], [n for *_, n in C.values()],
               loc="lower center", ncol=3, fontsize=7, bbox_to_anchor=(0.5, -0.015))
    fig.tight_layout(pad=0.4, w_pad=0.9, h_pad=0.9, rect=(0, 0.09, 1, 1))
    fig.savefig(ROOT / "paper/figs/regret_curves.pdf")
    


if __name__ == "__main__":
    main()
