"""2-D illustration of the constraint problems: python three_arm/plot_constraint_shapes.py [draw] [out.png]"""
from matplotlib.lines import Line2D
import sys, torch, numpy as np, matplotlib
matplotlib.use("Agg"); import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_arm.constraints import ConstraintProblem
torch.set_default_dtype(torch.float64)
DRAW = int(sys.argv[1]) if len(sys.argv) > 1 else 0; OUT = sys.argv[2] if len(sys.argv) > 2 else "constraint_shapes.png"
BLUE, ORANGE, AQUA, INK, INK2, GRID = "#257de0", "#f47230", "#00b894", "#191919", "#666666", "#e6e6e6"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "axes.edgecolor": "#bbbbbb",
                     "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2, "axes.titlesize": 11,
                     "axes.titleweight": "bold", "axes.titlelocation": "left", "axes.titlecolor": INK})
n = 300; g = np.linspace(0, 1, n); XX, YY = np.meshgrid(g, g)
X = torch.tensor(np.stack([XX.ravel(), YY.ravel()], 1))
def prob(name): return ConstraintProblem(name, d=2, draw_seed=DRAW)
def grid(p): H = p.h(X).numpy(); return [H[:, j].reshape(n, n) for j in range(p.I)], p.a.numpy()
fig = plt.figure(figsize=(14, 9.6), facecolor="white")
gs = fig.add_gridspec(2, 3, height_ratios=[1, 0.78], hspace=0.95, wspace=0.28)

def region_panel(ax, p, title, sub):
    Hs, a = grid(p)
    if p.I == 1:
        ax.contourf(XX, YY, Hs[0], levels=30, cmap="Greys", alpha=0.55)
        ax.contour(XX, YY, Hs[0], levels=[a[0]], colors=[BLUE], linewidths=2)
        ax.contourf(XX, YY, (Hs[0] <= a[0]).astype(float), levels=[0.5, 1.5], colors=[BLUE], alpha=0.85)
    else:
        for H, ai, c in zip(Hs, a, [BLUE, ORANGE]):
            ax.contourf(XX, YY, (H <= ai).astype(float), levels=[0.5, 1.5], colors=[c], alpha=0.30)
            ax.contour(XX, YY, H, levels=[ai], colors=[c], linewidths=1.5)
        feas = np.logical_and(Hs[0] <= a[0], Hs[1] <= a[1]).astype(float)
        ax.contourf(XX, YY, feas, levels=[0.5, 1.5], colors=[AQUA])
    ax.set_title(title); ax.set_xlabel("x1"); ax.set_ylabel("x2"); ax.set_aspect("equal")
    ax.text(0, -0.30, sub, transform=ax.transAxes, fontsize=9, color=INK2, va="top", wrap=True)
    return Hs, a

p1 = prob("feas_I1_r5_full"); p2 = prob("feas_I2_r5_full"); p3 = prob("feas_I2_r5_sub")
region_panel(fig.add_subplot(gs[0, 0]), p1, "A. One constraint (I1, full)",
  "Grey = the hidden output h1(x), a random smooth surface\n(lighter = lower). Blue = where h1 ≤ a1: the feasible set is\na few irregular blobs around the surface's low valleys.")
H2, a2 = region_panel(fig.add_subplot(gs[0, 1]), p2, "B. Two constraints, all inputs (I2, full)",
  "Blue = h1 ≤ a1, orange = h2 ≤ a2; each uses x1 and x2.\nFeasible (aqua) = where both hold: the overlap of\ntwo blob sets, so even fewer, smaller pieces.")
region_panel(fig.add_subplot(gs[0, 2]), p3, "C. Two constraints, own inputs (I2, sub)",
  "h1 reads only x1, h2 reads only x2, so each region\nis a set of stripes. Feasible (aqua) = blue columns ×\norange rows: rectangles (a product of per-block sets).")

# 1-D cut through B along x1 at the row with the most feasible points
feas = np.logical_and(H2[0] <= a2[0], H2[1] <= a2[1])
row = int(feas.sum(1).argmax()); x2c = g[row]
axB = fig.axes[1]; axB.axhline(x2c, color=INK, lw=1, ls="--")
axB.text(0.02, x2c + 0.02, "cut used below", fontsize=8.5, color=INK)
h1, h2 = H2[0][row], H2[1][row]; fr = feas[row]
def shade(ax):
    on = np.where(fr)[0]
    if len(on):
        runs = np.split(on, np.where(np.diff(on) > 1)[0] + 1)
        for r in runs: ax.axvspan(g[r[0]], g[r[-1]], color=AQUA, alpha=0.18, lw=0)
ax = fig.add_subplot(gs[1, :2]); shade(ax)
ax.plot(g, h1, color=BLUE, lw=2); ax.plot(g, h2, color=ORANGE, lw=2)
ax.axhline(a2[0], color=BLUE, lw=1, ls=":"); ax.axhline(a2[1], color=ORANGE, lw=1, ls=":")
ax.legend(handles=[Line2D([], [], color=BLUE, lw=2, label="h1 (constraint 1)"), Line2D([], [], color=ORANGE, lw=2, label="h2 (constraint 2)"), Line2D([], [], color=INK2, lw=1, ls=":", label="thresholds a1, a2")], loc="upper left", fontsize=8.5, framealpha=0.9)
ax.set_xlim(0, 1); ax.grid(axis="y", color=GRID); ax.set_xlabel(f"x1 (x2 fixed at {x2c:.2f})"); ax.set_ylabel("hidden outputs h(x)")
ax.set_title("D. What Composite sees along the cut: each h_i, and how far it is from its threshold")
ax.text(0, -0.24, "Aqua band = feasible: both curves are below their own threshold. Outside the band, the curves still say\nwhich constraint is failing, by how much, and which way to move.", transform=ax.transAxes, fontsize=9, color=INK2, va="top")

ax = fig.add_subplot(gs[1, 2]); shade(ax)
Hc = torch.tensor(np.stack([h1, h2], 1)); a_t = torch.tensor(a2)
hard = 1 - (Hc <= a_t).all(-1).double().numpy()
greys = ["#9c9c9c", "#666666", "#191919"]
for tau, c in zip([1.0, 0.3, 0.1], greys):
    f = (1 - torch.sigmoid((a_t - Hc) / tau).prod(-1)).numpy()
    ax.plot(g, f, color=c, lw=1.5); 
    i = int(np.argmin(np.abs(g - 0.03)))
ax.plot(g, hard, color=AQUA if False else INK, lw=2.5, drawstyle="steps-mid")
ax.set_ylim(-0.05, 1.12); ax.set_xlim(0, 1); ax.grid(axis="y", color=GRID)
ax.set_title("E. What the black-box GP sees: f only"); ax.set_xlabel("x1 (same cut)"); ax.set_ylabel("f(x)  (0 = all specs met)")
from matplotlib.lines import Line2D
ax.legend(handles=[Line2D([], [], color=INK, lw=2.5, label="feas: hard step"),
                   Line2D([], [], color=greys[2], lw=1.5, label="soft, τ = 0.1"),
                   Line2D([], [], color=greys[1], lw=1.5, label="soft, τ = 0.3"),
                   Line2D([], [], color=greys[0], lw=1.5, label="soft, τ = 1")],
          loc="lower right", fontsize=8.5, frameon=True, framealpha=0.9)
ax.text(0, -0.24, "Hard: f = 1 everywhere outside the band, so it\ngives no hint where to go. Larger τ smooths the\nstep and leaks some of that signal back into f.", transform=ax.transAxes, fontsize=9, color=INK2, va="top")
fig.suptitle("Multi-constraint test problems, drawn in 2-D with the same generator", x=0.06, ha="left", fontsize=14, fontweight="bold", color=INK, y=0.985)
fig.text(0.06, 0.945, "For visibility these use 2 inputs and 5% feasible. The experiments use 6 inputs and 1% or 0.2% feasible, so the real feasible sets are far smaller.",
         fontsize=10, color=INK2)
fig.savefig(OUT, dpi=160, bbox_inches="tight")
print(OUT, x2c, fr.sum())
