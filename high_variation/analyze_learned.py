"""True prior against learned prior: results/tables_learned.md and figs/learned."""
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import ttest_1samp

plt.rcParams.update({"font.size": 8, "pdf.fonttype": 42, "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False})
LS = (0, 0.1, 0.2, 0.4, 0.8); NAME = {0: "target", 8: "ripple rate 8", "gate": "pass/fail"}
ms = lambda d: f"{d.mean():+.3f} ± {d.std(ddof=1) / 10:.3f}"
rows, D = [], {}
for p in NAME:
    for L in LS:
        f = Path(f"results/bo_learned/{p}_{L}.npy")
        if f.exists():
            a, b = np.load(f"results/bo/{p}_{L}.npy").astype(float), np.load(f).astype(float)
            assert np.allclose(a[:, 0, 0], b[:, 0, 0], atol=1e-6), "not the same functions"
            rows.append((p, L, a, b))
pv = sorted((ttest_1samp(b[:, 1, 1:].mean(1) - b[:, 0, 1:].mean(1), 0).pvalue, i) for i, (_, _, a, b) in enumerate(rows))
holm, adj = {}, 0
for r, (q, i) in enumerate(pv): adj = max(adj, min(1, q * (len(pv) - r))); holm[i] = adj
out = [f"# Learned prior against true prior, 100 draws per row, Holm over {len(rows)} settings"]
for title, red in (("Average regret (primary)", lambda x: x[..., 1:].mean(-1)), ("Regret at the end", lambda x: x[..., -1])):
    out += [f"\n## {title}\n", "| problem | L | Composite | Induced | GP | random | seeing h, learned prior | Holm p | seeing h, true prior | learned - true | GP - Induced |", "|" + "---|" * 11]
    for i, (p, L, a, b) in enumerate(rows):
        A, B = red(a), red(b); t, l = A[:, 1] - A[:, 0], B[:, 1] - B[:, 0]
        if "primary" in title: D[p, L] = t, l
        out.append(f"| {NAME[p]} | {L or 'none'} | {B[:,0].mean():.3f} | {B[:,1].mean():.3f} | {A[:,2].mean():.3f} | {A[:,3].mean():.3f} | {ms(l)} | {holm[i]:.2g} | {ms(t)} | {ms(l - t)} | {ms(A[:,2] - B[:,1])} |" if "primary" in title else
                   f"| {NAME[p]} | {L or 'none'} | {B[:,0].mean():.3f} | {B[:,1].mean():.3f} | {A[:,2].mean():.3f} | {A[:,3].mean():.3f} | {ms(l)} | | {ms(t)} | {ms(l - t)} | {ms(A[:,2] - B[:,1])} |")
for p in NAME:
    k = [L for L in LS[1:] if (p, L) in D]
    t, l = (np.concatenate([D[p, L][j] for L in k]) for j in (0, 1))
    out.append(f"\n{NAME[p]}, all L with covariance: true {t.mean():+.4f}, learned {l.mean():+.4f}, change {(l-t).mean():+.4f} ± {(l-t).std(ddof=1)/len(t)**.5:.4f}")
Path("results/tables_learned.md").write_text("\n".join(out) + "\n"); print("\n".join(out))
fig, ax = plt.subplots(1, 3, figsize=(7.2, 2.4), sharey=True, layout="constrained")
for x, p in zip(ax, NAME):
    for j, (c, n, o) in enumerate((("#888888", "true prior", -.06), ("#0072B2", "learned prior", .06))):
        k = [i for i, L in enumerate(LS) if (p, L) in D]; v = [D[p, LS[i]][j] for i in k]
        x.errorbar(np.array(k) + o, [d.mean() for d in v], [1.96 * d.std(ddof=1) / 10 for d in v], color=c, marker="o", ms=3, label=n)
    x.axhline(0, color="#999", lw=.6); x.set_title(NAME[p]); x.set_xticks(range(5), ["none", *map(str, LS[1:])])
ax[0].set_ylabel("regret saved by seeing h\n(95% interval)"); ax[0].legend(loc="upper left"); fig.supxlabel("lengthscale of h", fontsize=8)
[fig.savefig(f"figs/learned.{e}", dpi=250) for e in ("pdf", "png")]
