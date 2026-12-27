"""Figures 2 and 3 of the paper, drawn from stored results (no experiments are run).

    python three_arm/paper_result_figs.py

feasible_rate.pdf     share of runs that have found a feasible point (S5), and the
                      channel split for one constraint at 1% feasible (S6)
benchmark_gain.pdf    benchmark gain against the binding test, and the shampoo gate sweep
"""
import json
import re
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parent.parent
RES, OUT = ROOT / "results", ROOT / "paper" / "figs"
INK, INK2, GRID = "#191919", "#666666", "#e6e6e6"
BLUE, ORANGE, VIOLET, AQUA, GREY = "#257de0", "#f47230", "#6a4ce2", "#00b894", "#9c9c9c"
STYLE = {  # model -> color, line style
    "Composite": (BLUE, "-"),
    "BlackBox-Induced": (AQUA, "-."),
    "BlackBox-GP": (ORANGE, "-"),
    "GP classifier": (VIOLET, "--"),
    "Random search": (GREY, ":"),
}
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 6.5, "axes.titlesize": 6.5, "axes.labelsize": 6.5, "xtick.labelsize": 6,
    "ytick.labelsize": 6, "legend.fontsize": 6.5, "axes.edgecolor": "#bbbbbb", "axes.linewidth": 0.6,
    "axes.labelcolor": INK, "axes.titlecolor": INK, "xtick.color": INK2, "ytick.color": INK2,
    "xtick.major.width": 0.6, "ytick.major.width": 0.6, "axes.spines.top": False,
    "axes.spines.right": False, "pdf.fonttype": 42,
})


def found_curves(problem, arms, main="constraints", extra=()):
    """Mean of "has found a feasible point" by evaluation, over runs that start infeasible.

    arms maps a model name to its key in the result files; files in the extra folders are
    merged in by name. Returns the curves and the number of runs.
    """
    runs = {m: [] for m in arms}
    for path in sorted((RES / main).glob(f"{problem}@d*.json")):
        results = json.loads(path.read_text())["results"]
        for folder in extra:
            results.update(json.loads((RES / folder / path.name).read_text())["results"])
        for model, key in arms.items():
            runs[model] += results[key]
    keep = [i for i, r in enumerate(runs["BlackBox-GP"]) if not r["feasible_at_start"]]
    steps = min(len(r["found"]) for r in runs["BlackBox-GP"])
    curves = {m: np.mean([rs[i]["found"][:steps] for i in keep], axis=0, dtype=float) for m, rs in runs.items()}
    return curves, len(keep)


def draw_curves(ax, curves):
    for model, y in curves.items():
        color, ls = STYLE[model]
        ax.plot(np.arange(len(y)), y, color=color, ls=ls, lw=1.4, clip_on=False)
    ax.set(xlim=(0, len(y) - 1), ylim=(0, 1), yticks=[0, 0.5, 1])
    ax.set_yticklabels(["0%", "50%", "100%"])
    ax.set_xticks([0, 20, 40] if len(y) < 50 else [0, 30, 60])
    ax.grid(axis="y", color=GRID, lw=0.6)
    ax.set_axisbelow(True)


def feasible_rate():
    arms = {"Random search": "random", "GP classifier": "gpc", "BlackBox-GP": "direct", "Composite": "composite_mle_crn"}
    cols = [("I1_r{}_full", "1 constraint"), ("I2_r{}_full", "2, all inputs"), ("I2_r{}_sub", "2, own inputs"),
            ("I3_r{}_full", "3, all inputs"), ("I3_r{}_sub", "3, own inputs")]
    fig, axes = plt.subplots(2, 6, figsize=(6.75, 2.75), gridspec_kw={"width_ratios": [1] * 5 + [1.15]})
    for i, rate in enumerate(("1", "0.2")):
        for j, (name, title) in enumerate(cols):
            curves, n = found_curves("feas_" + name.format(rate), arms, extra=("constraints_gpc", "constraints_crn"))
            print(name.format(rate), n, {m: round(float(y[-1]), 2) for m, y in curves.items()})
            draw_curves(axes[i, j], curves)
            if i == 0:
                axes[i, j].set_title(title)
            if j:
                axes[i, j].set_yticklabels([])
        axes[i, 0].set_ylabel(f"{rate}% feasible")
    split = {"BlackBox-GP": "direct", "BlackBox-Induced": "latent", "Composite": "composite"}
    curves, n = found_curves("feas_I1_r1_full", split, main="constraints_induced")
    print("split", n, {m: round(float(y[-1]), 2) for m, y in curves.items()})
    draw_curves(axes[0, 5], curves)
    axes[0, 5].set_title("1, channel split")
    axes[0, 5].set_yticklabels([])
    axes[1, 5].axis("off")
    axes[1, 5].legend(handles=[Line2D([], [], color=c, ls=ls, lw=1.4, label=m) for m, (c, ls) in STYLE.items()],
                      loc="center", frameon=False, handlelength=1.9, borderaxespad=0)
    fig.supxlabel("evaluations after the 5 initial points", fontsize=6.5, color=INK, x=0.46, y=0.02)
    fig.tight_layout(pad=0.4, w_pad=0.9, h_pad=0.9)
    fig.savefig(OUT / "feasible_rate.pdf")


def binding_share():
    """Share of the top 1% of scanned designs that pass, from the stored diagnostics table."""
    share = {}
    for line in (RES / "applications" / "diagnostics.txt").read_text().splitlines()[1:]:
        m = re.match(r"(\S+)\s+([\d.]+)\s+([+-][\d.]+)\s+([\d.]+)\s", line)
        if m:
            share[m[1]] = float(m[4])
    return share


# label offset in points and alignment, where the default (to the right) would collide
LABEL_AT = {
    "wastewater": (8, -3, "left"),
    "heat_treatment": (-7, 0, "right"),
    "irrigation/water-cost": (-3, 11, "right"),
    "irrigation": (-9, -4, "right"),
    "warehouse_dispatch": (3, 15, "right"),
}


def benchmark_gain():
    share = binding_share()
    rows = [r for r in json.loads((RES / "applications" / "summary.json").read_text()) if r["name"] in share]
    size = lambda p: 8 + 110 * p  # marker area, linear in the pass rate
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.75, 2.45), gridspec_kw={"width_ratios": [2.1, 1]})
    for r in rows:
        x, (gain, se) = 100 * share[r["name"]], r["d_BlackBox-GP"][:2]
        base, _, variant = r["name"].partition("/")
        print(f"{r['name']:24s} top1%={x:5.1f} pass={100 * r['pass']:4.1f} gain={gain:+.3f}+-{se:.3f} n={r['n']}")
        a.errorbar(x, gain, yerr=se, color=BLUE, lw=0.9, capsize=1.5, zorder=2)
        a.scatter(x, gain, s=size(r["pass"]), facecolor="white" if variant else BLUE, edgecolor=BLUE, lw=1, zorder=3)
        label = base.replace("_", " ") + (f" ({variant.replace('-', ' ')})" if variant else "")
        dx, dy, ha = LABEL_AT.get(r["name"], (8, 0, "left"))
        a.annotate(label, (x, gain), xytext=(dx, dy), textcoords="offset points", fontsize=6,
                   color=INK, va="center", ha=ha)
    a.set(xlabel="share of the best 1% of designs that pass (%)", ylabel="$\\Delta$nAUC, Composite $-$ BlackBox-GP",
          xlim=(-4, 104), title="A")
    a.legend(handles=[a.scatter([], [], s=size(p), color=BLUE, label=f"{p:.0%}") for p in (0.1, 0.4, 0.7)],
             title="pass rate", title_fontsize=6.5, frameon=False, loc="upper right", ncol=3, columnspacing=1, handletextpad=0.3)
    sweep = sorted((r for r in rows if r["name"].split("/")[0] == "shampoo"), key=lambda r: r["pass"])
    b.errorbar([100 * r["pass"] for r in sweep], [r["d_BlackBox-GP"][0] for r in sweep],
               yerr=[r["d_BlackBox-GP"][1] for r in sweep], fmt="o-", color=BLUE, ms=4.5, lw=1.4, capsize=1.5)
    b.set(xlabel="shampoo designs that pass (%)", title="B", xlim=(0, 42))
    b.set_xticks([100 * r["pass"] for r in sweep], [f"{100 * r['pass']:.1f}" for r in sweep])
    for ax in (a, b):
        ax.axhline(0, color=INK2, lw=0.6)
        ax.grid(axis="y", color=GRID, lw=0.6)
        ax.set_axisbelow(True)
        ax.set_ylim(-0.03, 0.3)
    fig.tight_layout(pad=0.4, w_pad=1.5)
    fig.savefig(OUT / "benchmark_gain.pdf")


if __name__ == "__main__":
    feasible_rate()
    benchmark_gain()
