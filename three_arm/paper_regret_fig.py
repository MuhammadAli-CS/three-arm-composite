"""Figure 2 of the paper, the squares figure and the real-data figure, from stored runs (no BO is run here).

    python three_arm/paper_regret_fig.py

Top row: three_arm/prop_bo.py grid (results/prop_general/bo), exact shared prior for
BlackBox-Induced and Composite. Bottom row: results/paper_bo_curves.json (paper_bo_curves.py),
one intermediate, all models fitted. Lines are medians, bands interquartile ranges. The last
panel shows the mean gain with 95% intervals over function draws.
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
BOTTOM = [("mono3", "$z^3$"), ("shiftsq_c0", "$z^2$"), ("shiftsq_c1", "$(z-1)^2$")]
SQUARES = [("shiftsq_c0", "$z^2$"), ("shiftsq_c0.5", "$(z-0.5)^2$"), ("shiftsq_c1", "$(z-1)^2$"),
           ("shiftsq_c2", "$(z-2)^2$"), ("shiftsq_c3", "$(z-3)^2$")]
REAL = [("agnp", "nanoparticles"), ("perovskite", "solar cells"), ("propeller", "propellers"),
        ("propeller_peak", "propellers, peak")]
GATED = [("agnw", "nanowire electrodes"), ("concrete", "concrete mixes")]
REAL_ARMS = {"Random": ("#AAAAAA", ":", "Random"), "BlackBox-GP": ("#666666", "-", "BlackBox-GP"),
             "Composite": ("#0072B2", "-", "Composite")}


def handles(styles):
    return [plt.Line2D([], [], color=c, ls=s, lw=1.4) for c, s, _ in styles], [n for *_, n in styles]


def regret_panel(a, bands, title):
    for arm in ("direct", "composite", "induced"):
        col, ls, _ = C[arm]
        lo, mid, hi = np.array(bands[arm])
        t = np.arange(len(mid))
        a.fill_between(t, lo, hi, color=col, alpha=0.13, lw=0)
        a.plot(t, mid, color=col, ls=ls, lw=1.4)
    a.set_title(title, pad=3)
    a.set_xlim(0, len(mid) - 1)


def split_panel(a, new):
    for key, ls, name in (("knowing_g", "-", "knowing $g$"), ("seeing_h", "--", "seeing $h$")):
        lo, mid, hi = np.array(new[key])
        a.fill_between(np.arange(len(mid)), lo, hi, color="k", alpha=0.10, lw=0)
        a.plot(mid, color="k", ls=ls, lw=1.4)
        a.text(39.5, mid[30] + 0.52, name, ha="right")
    a.axhline(0, color="#999999", lw=0.6)
    a.set_title("gain on five squares", pad=3)
    a.set(xlim=(0, 40), ylim=(-0.6, 3.6), ylabel="decades of regret")


def squares_figure(new):
    fig, ax = plt.subplots(2, 3, figsize=(6.0, 3.2))
    for a, (name, title) in zip(ax.flat, SQUARES):
        regret_panel(a, new["bands"][name], title)
        a.set_ylim(-9.6, -1)
    split_panel(ax[1, 2], new)
    for a in ax[:, 0]:
        a.set_ylabel("$\\log_{10}$ simple regret")
    fig.supxlabel("evaluations after the initial design", fontsize=7, y=0.07)
    fig.legend(*handles(C.values()), loc="lower center", ncol=3, fontsize=7, bbox_to_anchor=(0.5, -0.015))
    fig.tight_layout(pad=0.4, w_pad=0.9, h_pad=0.9, rect=(0, 0.085, 1, 1))
    fig.savefig(ROOT / "paper/figs/squares_split.pdf")


def real_figure(real, problems, arms, width, file):
    fig, ax = plt.subplots(1, len(problems), figsize=(width, 1.75), sharey=True)
    for a, (name, title) in zip(ax, problems):
        d = real[name]
        for arm, (col, ls, _) in arms.items():
            k = d["arms"].index(arm)
            mean, se = np.array(d["mean"][k]), np.array(d["se"][k])
            t = d["initial"] + np.arange(len(mean))
            a.fill_between(t, mean - se, mean + se, color=col, alpha=0.15, lw=0)
            a.plot(t, mean, color=col, ls=ls, lw=1.4)
        a.set_title(title, pad=3)
        a.set_xlim(t[0], t[-1])
    ax[0].set_ylabel("best score, scaled")
    fig.supxlabel("experiments", fontsize=7, y=0.12)
    fig.legend(*handles(arms.values()), loc="lower center", ncol=len(arms), fontsize=7, bbox_to_anchor=(0.5, -0.03))
    fig.tight_layout(pad=0.4, w_pad=0.9, rect=(0, 0.14, 1, 1))
    fig.savefig(ROOT / "paper/figs" / file)


def main():
    plt.rcParams.update({"font.size": 7, "pdf.fonttype": 42, "font.family": "DejaVu Sans", "axes.spines.top": False,
                         "axes.spines.right": False, "axes.linewidth": 0.6, "axes.titlesize": 7,
                         "legend.frameon": False})
    grid = {r["cond"]: r["curves"] for r in json.loads((ROOT / "results/prop_general/bo/summary.json").read_text())}
    new = json.loads((ROOT / "results/paper_bo_curves.json").read_text())
    fig, ax = plt.subplots(2, 4, figsize=(6.75, 2.9))
    panels = [({a: np.quantile(np.array(v), [0.25, 0.5, 0.75], axis=0) for a, v in grid[k].items()}, t) for k, t in TOP]
    panels += [(new["bands"][k], t) for k, t in BOTTOM]
    for a, (bands, title) in zip(ax.flat, panels):
        regret_panel(a, bands, title)
    split_panel(ax[1, 3], new)
    for a in ax[:, 0]:
        a.set_ylabel("$\\log_{10}$ simple regret")
    fig.supxlabel("evaluations after the initial design", fontsize=7, y=0.075)
    fig.legend(*handles(C.values()), loc="lower center", ncol=3, fontsize=7, bbox_to_anchor=(0.5, -0.015))
    fig.tight_layout(pad=0.4, w_pad=0.9, h_pad=0.9, rect=(0, 0.09, 1, 1))
    fig.savefig(ROOT / "paper/figs/regret_curves.pdf")
    squares_figure(new)
    real_figure(new["real"], REAL, REAL_ARMS, 6.75, "real_data.pdf")
    gated = REAL_ARMS | {"PassValue": ("#CC79A7", "-.", "PassValue")}
    real_figure(new["real"], GATED, gated, 5, "real_gated.pdf")


if __name__ == "__main__":
    main()
