"""Tables (results/tables.md) and figures from results/predict.json and results/bo/."""
import json
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import ttest_1samp
from core import Ripple

plt.rcParams.update({"font.size": 8, "pdf.fonttype": 42, "axes.spines.top": False, "axes.spines.right": False,
                     "axes.linewidth": .6, "lines.linewidth": 1.5, "legend.frameon": False, "legend.fontsize": 7})
LS = (0, 0.05, 0.1, 0.2, 0.4, 0.8, 1.6); X = np.arange(7); LAB = ["none", *map(str, LS[1:])]
PROB = (0, 2, 4, 8, "gate")
NAME = {0: "no ripples (target)", 2: "ripple rate 2", 4: "ripple rate 4", 8: "ripple rate 8", "gate": "pass/fail"}
M = ("composite", "induced", "gp", "random")
COL = {"composite": "#0072B2", "induced": "#D55E00", "gp": "#009E73", "random": "#888888"}
LABEL = {"composite": "Composite (sees h)", "induced": "BlackBox-Induced (knows g)", "gp": "BlackBox-GP", "random": "Random"}
SEQ = {0: "#a6cee3", 2: "#5aa5d6", 4: "#2171b5", 8: "#08306b"}
R = {(p, L): np.load(f"results/bo/{p}_{L}.npy") for p in PROB for L in LS if Path(f"results/bo/{p}_{L}.npy").exists()}
P = json.load(open("results/predict.json"))
se = lambda d: d.std(ddof=1) / len(d) ** .5

lines, pv = [], []
for title, red in (("Regret averaged over the 25 evaluations (primary)", lambda a: a[..., 1:].mean(-1)), ("Regret at the end", lambda a: a[..., -1])):
    lines += [f"\n## {title}\n", "| problem | L | Composite | Induced | GP | random | seeing h (Induced - Composite) | knowing g (GP - Induced) |", "|---|---|---|---|---|---|---|---|"]
    for (p, L), a in R.items():
        v = red(a.astype(float)); c = [v[:, 1] - v[:, 0], v[:, 2] - v[:, 1]]
        q = ttest_1samp(c[0], 0).pvalue
        if "primary" in title: pv.append((q, NAME[p], L, c[0].mean()))
        lines.append(f"| {NAME[p]} | {L or 'none'} | " + " | ".join(f"{x:.3f}" for x in v.mean(0)) + f" | {c[0].mean():+.3f} ± {se(c[0]):.3f} (p={q:.2g}) | {c[1].mean():+.3f} ± {se(c[1]):.3f} |")
pv.sort(); lines += [f"\n## Seeing h, primary outcome, Holm over {len(pv)} settings\n"]
adj = 0
for i, (q, n, L, d) in enumerate(pv):
    adj = max(adj, min(1, q * (len(pv) - i)))
    if q < 0.05: lines.append(f"- {n}, L={L}: {d:+.3f}, p={q:.2g}, Holm {adj:.2g}")
Path("results/tables.md").write_text("# BO results, 100 draws per row, mean ± standard error\n" + "\n".join(lines) + "\n")
print("\n".join(lines))

# figure 1: the problems and prediction
fig, ax = plt.subplots(1, 3, figsize=(7.2, 2.4), layout="constrained")
z = np.linspace(-2.5, 4, 1500)
for w in (0, 8): ax[0].plot(z, Ripple(w).g(z), color=SEQ[w], lw=1.2, label=f"ripple rate {w}")
ax[0].set(xlabel="hidden response h", ylabel="score f = g(h)", title="A. The score rule", ylim=(-1, 1.45)); ax[0].legend(loc="upper left")
for w in (0, 2, 4, 8):
    ax[1].plot(P["rho"], 100 * np.array(P[f"one_{w}"]), color=SEQ[w], label=f"rate {w}")
    ax[2].errorbar(X, 100 * np.array(P[f"ten_{w}"])[:, 0], 100 * np.array(P[f"ten_se_{w}"])[:, 0], color=SEQ[w], marker="o", ms=3, label=f"rate {w}")
ax[1].set(xlabel="correlation between the two designs", ylabel="error removed by seeing h\n(% of the variance of f)", title="B. After one observation")
ax[2].set(xlabel="lengthscale of h (rough to smooth)", title="C. After ten observations"); ax[2].set_xticks(X, LAB); ax[2].legend(loc="upper left")
[fig.savefig(f"figs/prediction.{e}", dpi=250) for e in ("pdf", "png")]

# figure 2: BO. top: regret by method; bottom: contrasts
fig, ax = plt.subplots(2, 5, figsize=(10, 4.2), layout="constrained", sharex=True, sharey="row")
for k, p in enumerate(PROB):
    v = np.array([R[p, L][..., 1:].mean(-1) for L in LS if (p, L) in R]).astype(float)   # L x seed x method
    x = X[:len(v)]
    for i, m in enumerate(M): ax[0, k].plot(x, v[:, :, i].mean(1), color=COL[m], marker="o", ms=3, label=LABEL[m])
    for d, c, l, o in ((v[:, :, 2] - v[:, :, 1], "#009E73", "knowing g", .06), (v[:, :, 1] - v[:, :, 0], "#0072B2", "seeing h", -.06)):
        ax[1, k].errorbar(x + o, d.mean(1), 1.96 * d.std(1, ddof=1) / d.shape[1] ** .5, color=c, marker="o", ms=3, label=l)
    ax[1, k].axhline(0, color="#999", lw=.6); ax[0, k].set_title(NAME[p]); ax[1, k].set_xticks(X, LAB)
ax[0, 0].set(ylabel="average regret"); ax[1, 0].set(ylabel="regret saved (95% interval)")
fig.supxlabel("lengthscale of h ('none' = no covariance; left is rough, right is smooth)", fontsize=8)
fig.legend(*ax[0, 0].get_legend_handles_labels(), loc="outside upper center", ncol=4); ax[1, 0].legend(loc="upper left")
[fig.savefig(f"figs/bo.{e}", dpi=250) for e in ("pdf", "png")]
