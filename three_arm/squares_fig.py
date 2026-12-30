"""Figure for run_squares.py: regret curves per square, and the two parts of the
gain against the number of evaluations.

    python three_arm/squares_fig.py
"""
import collections
import sys
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from scipy import stats  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from three_arm.run_squares import OUT, SQUARES                 # noqa: E402
from three_arm.squares_tables import FITTED, load              # noqa: E402

C = {"direct": ("#666666", "-", "BlackBox-GP"), "induced_mle": ("#D55E00", "--", "BlackBox-Induced (knows g)"),
     "composite_mle_crn": ("#0072B2", "-", "Composite (knows g, sees h)")}
TITLES = ["$z^2$", "$(z-0.5)^2$", "$(z-1)^2$", "$(z-2)^2$", "$(z-3)^2$"]


def main():
    plt.rcParams.update({"font.size": 8, "pdf.fonttype": 42, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.linewidth": 0.6, "axes.titlesize": 9, "legend.frameon": False})
    runs = load(OUT, range(16))
    fig, ax = plt.subplots(2, 3, figsize=(7.2, 4.4))
    t = np.arange(41)
    for a, m, title in zip(ax.flat, SQUARES, TITLES):
        for arm, (col, ls, _) in C.items():
            v = np.array([c for k, c in runs[arm].items() if k[0] == m])
            lo, mid, hi = np.quantile(v, [0.25, 0.5, 0.75], axis=0)
            a.fill_between(t, lo, hi, color=col, alpha=0.12, lw=0)
            a.plot(t, mid, color=col, ls=ls, lw=1.6)
        a.set(title=title, xlim=(0, 40), ylim=(-9.6, -1))
    a = ax[1, 2]
    for (x, y), ls, name, dy in ((FITTED[:2], "-", "knowing g", 0.45), (FITTED[1:], "--", "seeing h", 0.5)):
        by = collections.defaultdict(list)
        for k, c in runs[x].items():
            if k[0] in SQUARES and k in runs[y]:
                by[k[1]].append(np.subtract(c, runs[y][k]))
        m = np.array([np.mean(v, 0) for v in by.values()])
        mid = m.mean(0)
        half = stats.t.ppf(0.975, len(m) - 1) * m.std(0, ddof=1) / len(m) ** 0.5
        a.fill_between(t, mid - half, mid + half, color="k", alpha=0.10, lw=0)
        a.plot(t, mid, color="k", ls=ls, lw=1.6)
        a.text(39.5, mid[30] + dy, name, ha="right")
    a.axhline(0, color="#999999", lw=0.6)
    a.set(title="Gain from each part, all squares", xlim=(0, 40), ylim=(-0.6, 3.6), ylabel="decades of regret")
    for b in ax[:, 0]:
        b.set_ylabel("$\\log_{10}$ simple regret")
    fig.supxlabel("evaluations after the initial design", fontsize=8, y=0.075)
    fig.legend([plt.Line2D([], [], color=c, ls=s, lw=1.6) for c, s, _ in C.values()], [n for *_, n in C.values()],
               loc="lower center", ncol=3, bbox_to_anchor=(0.5, -0.01))
    fig.tight_layout(pad=0.5, rect=(0, 0.09, 1, 1))
    fig.savefig(OUT / "squares_split.pdf")
    fig.savefig(OUT / "squares_split.png", dpi=220)


if __name__ == "__main__":
    main()
