"""Figure for BlackBox-Warped: regret on the squares, and the simulators.

    python three_arm/warped_fig.py
"""
import json
import sys
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from three_arm.run_squares import OUT, SQUARES                                      # noqa: E402
from three_arm.squares_fig import TITLES                                            # noqa: E402
from three_arm.squares_tables import load                                           # noqa: E402

W = ROOT / "results" / "warped"
C = {"direct": ("#666666", "-", "BlackBox-GP"), "warped_tanh": ("#009E73", "-", "BlackBox-Warped (tanh)"),
     "warped_power": ("#CC79A7", "-", "BlackBox-Warped (power)"),
     "induced_mle": ("#D55E00", "--", "BlackBox-Induced (knows g)"),
     "composite_mle_crn": ("#0072B2", "-", "Composite (knows g, sees h)")}
SIMS = {"wastewater": "wastewater", "shampoo": "shampoo", "barrier_coating": "barrier coating",
        "electronics_cooling": "cooling", "injection_molding": "molding", "barrier_coating/target": "coating target"}


def main():
    plt.rcParams.update({"font.size": 8, "pdf.fonttype": 42, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.linewidth": 0.6, "axes.titlesize": 9, "legend.frameon": False})
    runs = load(OUT, range(16))
    runs.update({a: r for a, r in load(W / "squares", range(16)).items() if a.startswith("warped")})
    keys = set.intersection(*(set(runs[a]) for a in C))
    fig, ax = plt.subplots(2, 3, figsize=(7.2, 4.5))
    for a, m, title in zip(ax.flat, SQUARES, TITLES):
        for arm, (col, ls, _) in C.items():
            a.plot(np.arange(41), np.mean([runs[arm][k] for k in keys if k[0] == m], 0), color=col, ls=ls, lw=1.5)
        a.set(title=title, xlim=(0, 40), ylim=(-9, -1))
    js, a = json.loads((W / "tables.json").read_text()), ax[1, 2]
    for i, (n, label) in enumerate(reversed(SIMS.items())):
        A = {k: np.array(v) for k, v in js[f"sim/{n}"].items()}
        for arm, dy, col in (("ind", 0.16, C["induced_mle"][0]), ("warp", -0.16, C["warped_tanh"][0])):
            d = A[arm] - A["bb"]
            a.errorbar(d.mean(), i + dy, xerr=1.96 * d.std(ddof=1) / len(d) ** 0.5, fmt="o", ms=3.5, color=col, lw=1.2)
    a.axvline(0, color="#999999", lw=0.6)
    a.set(title="Simulators", yticks=range(len(SIMS)), yticklabels=list(SIMS.values())[::-1], xlabel="nAUC gain over BlackBox-GP")
    for b in ax[:, 0]:
        b.set_ylabel("mean $\\log_{10}$ regret")
    for b in (ax[1, 0], ax[1, 1]):
        b.set_xlabel("evaluations")
    fig.legend([plt.Line2D([], [], color=c, ls=s, lw=1.5) for c, s, _ in C.values()], [n for *_, n in C.values()],
               loc="lower center", ncol=3, bbox_to_anchor=(0.5, -0.01))
    fig.tight_layout(pad=0.5, rect=(0, 0.1, 1, 1))
    fig.savefig(W / "warped.pdf")
    fig.savefig(W / "warped.png", dpi=220)


if __name__ == "__main__":
    main()
