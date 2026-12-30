"""Tables and figure for the two pass/fail problems.  Metrics: PROTOCOL_GATED.md."""

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

import summary as s  # noqa: E402

NAMES = ("agnw", "concrete")
PAIRS = {"seeing h": ("Composite (fixed)", "BlackBox-Induced"), "knowing g": ("BlackBox-Induced", "BlackBox-GP (fixed)"),
         "total, refitted": ("Composite", "BlackBox-GP"), "Composite vs random": ("Composite", "Random"),
         "BlackBox-GP vs random": ("BlackBox-GP", "Random")}


def main():
    out = ["# Pass/fail problems on real data", "", "Rule and metrics: `real_data/PROTOCOL_GATED.md`. ± is one standard error over "
           "paired trials, which differ only in starting designs."]
    fig, axes = plt.subplots(1, 2, figsize=(10, 4))
    for name, ax in zip(NAMES, axes):
        files = sorted((s.OUT / name).glob("trial_*.npz"))
        d = [np.load(f) for f in files]
        arms, n0 = d[0]["arms"].tolist(), int(d[0]["initial"])
        y = np.array([v["scaled"][v["recommended"]] for v in d])               # 0 = failing, 1 = best
        assert d[0]["scaled"].min() == 0
        passing = d[0]["scaled"][d[0]["scaled"] > 0]
        within = np.where(y > 0, (y - passing.min()) / (1 - passing.min()), 0)
        hit = np.array([(v["seen"] == v["scaled"].argmax()).any(1) for v in d])
        first = np.array([[np.argmax(p) + 1 if p.any() else p.size + 1 for p in v["scaled"][v["seen"]] > 0] for v in d])
        area = lambda c: np.trapezoid(c, axis=2) / (c.shape[2] - 1)  # noqa: E731
        a, w, at = area(y), area(within), {m: i for i, m in enumerate(arms)}
        out += ["", f"## {name} ({len(d)} trials)", "", "| difference | nAUC (primary) | nAUC among passing designs |", "|---|---|---|"]
        out += [f"| {k} | {s.pm(a[:, at[p]] - a[:, at[q]])} | {s.pm(w[:, at[p]] - w[:, at[q]])} |" for k, (p, q) in PAIRS.items()]
        out += ["", "| method | nAUC | nAUC among passing | found the best | mean experiments to first pass |", "|---|---|---|---|---|"]
        out += [f"| {m} | {a[:, i].mean():.3f} | {w[:, i].mean():.3f} | {hit[:, i].mean():.0%} | {first[:, i].mean():.1f} |"
                for m, i in at.items()]
        t = n0 + np.arange(y.shape[2])
        for m, i in at.items():
            mean, se = y[:, i].mean(0), y[:, i].std(0, ddof=1) / np.sqrt(len(y))
            ax.plot(t, mean, color=s.COLORS[m], ls="--" if "fixed" in m or m == "BlackBox-Induced" else "-", label=m)
            ax.fill_between(t, mean - se, mean + se, color=s.COLORS[m], alpha=0.12, lw=0)
        ax.set(title=name, xlabel="experiments", ylabel="best score so far (0 = failing, 1 = best)")
    axes[1].legend(fontsize=8)
    fig.tight_layout()
    fig.savefig(s.OUT / "gated_curves.png", dpi=170)
    text = "\n".join(out) + "\n"
    (s.OUT / "gated.md").write_text(text)
    print(text)


if __name__ == "__main__":
    main()
