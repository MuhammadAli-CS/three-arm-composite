"""Noise rerun: results/tables_noisy.md and figs/noisy. tau = 0 is the learned-prior run."""
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import ttest_1samp

plt.rcParams.update({"font.size": 8, "pdf.fonttype": 42, "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False, "legend.fontsize": 7})
NAME = {0: "target", 8: "ripple rate 8", "gate": "pass/fail"}; TAUS = (0, 0.05, 0.1, 0.2, 0.4)
ms = lambda d: f"{d.mean():+.3f} ± {d.std(ddof=1) / len(d)**.5:.3f}"
R = {}
for p in NAME:
    for L in (0.2, 0.4):
        R[p, L, 0] = np.concatenate([np.load(f"results/bo_learned/{p}_{L}.npy"), np.load(f"results/bo/{p}_{L}.npy")[:, 2:]], 1).astype(float)
        for t in TAUS[1:]:
            f = Path(f"results/bo_noisy/{p}_{L}_{t}.npy")
            if f.exists():
                R[p, L, t] = np.load(f).astype(float)
avg = {k: a[..., 1:].mean(-1) for k, a in R.items()}; end = {k: a[..., -1] for k, a in R.items()}
new = [k for k in R if k[2]]
q = sorted((ttest_1samp(avg[k][:, 1] - avg[k][:, 0], 0).pvalue, i) for i, k in enumerate(new)); holm, adj = {}, 0
for r, (v, i) in enumerate(q): adj = max(adj, min(1, v * (len(q) - r))); holm[new[i]] = adj
out = [f"# Noisy measurements, 100 draws per row, Holm over {len(new)} noisy settings (primary outcome)"]
for title, V in (("Average regret (primary)", avg), ("Regret at the end", end)):
    out += [f"\n## {title}\n", "| problem | L | noise sd | Composite | Induced | GP | random | seeing h | Holm p | GP - Induced |", "|" + "---|" * 10]
    for k, v in V.items():
        h = f"{holm[k]:.2g}" if k in holm and V is avg else ""
        out.append(f"| {NAME[k[0]]} | {k[1]} | {k[2]} | " + " | ".join(f"{x:.3f}" for x in v.mean(0)) + f" | {ms(v[:,1]-v[:,0])} | {h} | {ms(v[:,2]-v[:,1])} |")
out.append("\n## Seeing h, average over both L\n")
for V, n in ((avg, "average"), (end, "end")):
    for p in NAME:
        out.append(f"- {NAME[p]}, {n} regret: " + "; ".join(f"noise {t}: " + ms(np.concatenate([V[p, L, t][:, 1] - V[p, L, t][:, 0] for L in (0.2, 0.4) if (p, L, t) in V])) for t in TAUS if (p, 0.4, t) in V))
Path("results/tables_noisy.md").write_text("\n".join(out) + "\n"); print("\n".join(out))
fig, ax = plt.subplots(1, 3, figsize=(7.2, 2.4), sharey=True, layout="constrained")
for x, p in zip(ax, NAME):
    for L, c, o in ((0.2, "#5aa5d6", -.06), (0.4, "#08306b", .06)):
        k = [i for i, t in enumerate(TAUS) if (p, L, t) in avg]; d = [avg[p, L, TAUS[i]][:, 1] - avg[p, L, TAUS[i]][:, 0] for i in k]
        x.errorbar(np.array(k) + o, [v.mean() for v in d], [1.96 * v.std(ddof=1) / 10 for v in d], color=c, marker="o", ms=3, label=f"lengthscale {L}")
    x.axhline(0, color="#999", lw=.6); x.set_title(NAME[p]); x.set_xticks(range(5), map(str, TAUS))
ax[0].set_ylabel("regret saved by seeing h\n(95% interval)"); ax[0].legend(loc="upper left"); fig.supxlabel("noise on h (sd, where h itself has sd 1)", fontsize=8)
[fig.savefig(f"figs/noisy.{e}", dpi=250) for e in ("pdf", "png")]
