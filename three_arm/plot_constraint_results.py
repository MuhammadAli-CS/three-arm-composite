"""Plot the constraint grid: feasible-found rate (hard) and log10 regret (soft) over evaluations.

    python three_arm/plot_constraint_results.py results/constraints out_dir
"""
import json, sys
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_arm.run import REGRET_FLOOR  # noqa: E402

RES = Path(sys.argv[1] if len(sys.argv) > 1 else "results/constraints")
OUT = Path(sys.argv[2] if len(sys.argv) > 2 else ".")
INK, INK2, GRID = "#191919", "#666666", "#e6e6e6"
ARMS = [("random", "Random search", "#9c9c9c", "--"),
        ("direct", "Black-box GP on f", "#f47230", "-"),
        ("composite_mle", "Composite (GP on each h)", "#257de0", "-")]
# hard panel: the GP classifier from results/constraints_gpc and fitted Composite with
# common random numbers from results/constraints_crn, merged in by file name
HARD_ARMS = [ARMS[0], ARMS[1], ("gpc", "GP classifier on pass/fail", "#8a5cc2", "-"),
             ("composite_mle_crn", "Composite (GP on each h)", "#257de0", "-")]
EXTRA = [RES.parent / (RES.name + "_gpc"), RES.parent / (RES.name + "_crn")]
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "axes.edgecolor": "#bbbbbb",
                     "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
                     "axes.titlesize": 10.5, "axes.titleweight": "bold", "axes.titlelocation": "left",
                     "axes.titlecolor": INK})


def load(name, arms=ARMS):
    runs = {a: [] for a, *_ in arms}
    fmin = []
    for p in sorted(RES.glob(f"{name}@d*.json")):
        b = json.loads(p.read_text())
        for extra in EXTRA:
            if (extra / p.name).exists():
                b["results"].update(json.loads((extra / p.name).read_text())["results"])
        for a in runs:
            runs[a] += b["results"][a]
        fmin += [b["f_min"]] * len(b["results"]["direct"])
    keep = [i for i, r in enumerate(runs["direct"]) if not r["feasible_at_start"]]
    return runs, fmin, keep


def legend(fig, y, arms=ARMS):
    fig.legend(handles=[Line2D([], [], color=c, ls=ls, lw=2, label=l) for _, l, c, ls in arms],
               loc="upper left", bbox_to_anchor=(0.06, y), ncol=len(arms), frameon=False, fontsize=10)


def hard():
    cols = [("I1_r{}_full", "1 constraint, all inputs"), ("I2_r{}_full", "2 constraints, all inputs"),
            ("I2_r{}_sub", "2 constraints, own inputs"), ("I3_r{}_full", "3 constraints, all inputs"),
            ("I3_r{}_sub", "3 constraints, own inputs")]
    rows = [("1", "1% feasible"), ("0.2", "0.2% feasible")]
    fig, axes = plt.subplots(2, 5, figsize=(17, 7.6), sharey=True, facecolor="white")
    for i, (r, rl) in enumerate(rows):
        for j, (c, cl) in enumerate(cols):
            ax = axes[i, j]
            runs, _, keep = load("feas_" + c.format(r), HARD_ARMS)
            B1 = len(runs["direct"][0]["found"])   # budget + 1; extra folders may have run longer
            for a, _, col, ls in HARD_ARMS:
                F = np.array([runs[a][k]["found"][:B1] for k in keep], float)
                m = F.mean(0)
                ax.plot(np.arange(len(m)), m, color=col, ls=ls, lw=2)
                ax.text(len(m) - 1 + 0.8, m[-1], f"{m[-1]:.0%}", color=INK, fontsize=8.5, va="center")
            ax.set_title(f"{cl}\nfeas_{c.format(r)}  (n={len(keep)})", fontsize=9.5)
            ax.set_ylim(-0.03, 1.05); ax.set_xlim(0, len(m) - 1 + 7)
            ax.grid(axis="y", color=GRID); ax.set_yticks([0, .25, .5, .75, 1])
            ax.set_yticklabels(["0%", "25%", "50%", "75%", "100%"])
            if j == 0: ax.set_ylabel(f"{rl}\nruns that found a feasible point", color=INK)
            if i == 1: ax.set_xlabel("evaluations after the 5 initial points")
    fig.suptitle("Hard constraints: how fast each method finds a feasible point", x=0.06, ha="left",
                 fontsize=14, fontweight="bold", color=INK, y=1.02)
    fig.text(0.06, 0.975, "Share of paired runs (4 function draws × 5 initial designs, minus any whose initial design was already feasible) "
             "that have found a feasible point by each evaluation. Budget 40 at 1%, 60 at 0.2%.", fontsize=9.5, color=INK2)
    legend(fig, 0.955, HARD_ARMS)
    fig.tight_layout(rect=(0, 0, 1, 0.92))
    fig.savefig(OUT / "constraint_results_hard.png", dpi=160, bbox_inches="tight")


def soft():
    rows = [("soft_I1_r1_full_t{}", "1 constraint, all inputs"), ("soft_I3_r1_sub_t{}", "3 constraints, own inputs")]
    taus = [("0.1", "τ = 0.1 (nearly a hard step)"), ("0.3", "τ = 0.3"), ("1", "τ = 1 (gentle slope)")]
    fig, axes = plt.subplots(2, 3, figsize=(14, 7.6), sharey="row", facecolor="white")
    for i, (r, rl) in enumerate(rows):
        for j, (t, tl) in enumerate(taus):
            ax = axes[i, j]; name = r.format(t)
            runs, fmin, _ = load(name)
            for a, _, col, ls in ARMS:
                R = np.log10(np.maximum(np.array([x["best"] for x in runs[a]]) - np.array(fmin)[:, None], REGRET_FLOOR))
                m, se = R.mean(0), R.std(0, ddof=1) / np.sqrt(len(R))
                x = np.arange(len(m))
                ax.fill_between(x, m - se, m + se, color=col, alpha=0.15, lw=0)
                ax.plot(x, m, color=col, ls=ls, lw=2)
            ax.set_title(f"{rl}, {tl}\n{name}  (n={len(R)})", fontsize=9.5)
            ax.grid(axis="y", color=GRID); ax.set_xlim(0, len(m) - 1)
            if j == 0: ax.set_ylabel("mean log10 regret (lower is better)", color=INK)
            if i == 1: ax.set_xlabel("evaluations after the 5 initial points")
    fig.suptitle("Soft constraints (manufacturing version): regret over evaluations", x=0.06, ha="left",
                 fontsize=14, fontweight="bold", color=INK, y=1.02)
    fig.text(0.06, 0.975, "Mean log10 of (best f found − true minimum) over 20 paired runs; bands are ± 1 standard error. "
             "As τ grows the gap between composite and the black-box GP narrows.", fontsize=9.5, color=INK2)
    legend(fig, 0.955)
    fig.tight_layout(rect=(0, 0, 1, 0.92))
    fig.savefig(OUT / "constraint_results_soft.png", dpi=160, bbox_inches="tight")


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    hard(); soft()
