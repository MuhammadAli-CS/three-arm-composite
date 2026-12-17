"""Figure for the max-of-k aggregation grid: channel gains against switching near the optimum.

    python three_arm/plot_aggregation.py   # reads results/aggregation_summary.json
"""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

rows = json.loads(Path("results/aggregation_summary.json").read_text())
COL = {2: "#1d5d9b", 4: "#c65d18", 8: "#3a8a4f"}
panels = [("d_total_crn", "A. Total gain, fitted hyperparameters\n(Composite-MLE − BlackBox-GP)"),
          ("d_prior", "B. Prior channel\n(BlackBox-Induced − BlackBox-GP)"),
          ("d_info", "C. Information channel\n(Composite − BlackBox-Induced)")]
fig, axes = plt.subplots(1, 3, figsize=(11, 3.4), sharey=True, layout="constrained")
for ax, (key, title) in zip(axes, panels):
    for k in (2, 4, 8):
        rs = sorted([r for r in rows if r["k"] == k and key in r], key=lambda r: r["top_lead"])
        if not rs:
            continue
        x = [1 - r["top_lead"] for r in rs]
        y = [r[key][0] for r in rs]
        e = [r[key][1] for r in rs]
        ax.errorbar(x, y, yerr=e, fmt="o-", color=COL[k], ms=4, capsize=2, lw=1.2, label=f"k = {k}")
    ax.axhline(0, color="#687382", lw=0.8)
    ax.set_title(title, fontsize=9)
    ax.set_xlabel("share of best 1% of designs where\na non-leading component binds", fontsize=8)
    ax.grid(alpha=0.25)
axes[0].set_ylabel("ΔnAUC (paired, ± s.e.)")
axes[0].legend(fontsize=8, frameon=False)
Path("figures").mkdir(exist_ok=True)
fig.savefig("figures/aggregation_channels.pdf")
fig.savefig("figures/aggregation_channels.png", dpi=200)
print("wrote figures/aggregation_channels.{pdf,png}")
