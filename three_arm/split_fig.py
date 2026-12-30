"""Figure "gain_split" of the paper: knowing g against seeing h on the simulators.

    python three_arm/split_fig.py

Draws the numbers printed in the tables tab:bench, tab:sci and tab:bind of paper/main.tex,
so the figure and the tables cannot disagree. No experiments are run.
"""
import re
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

from paper_result_figs import AQUA, BLUE, GRID, INK2

PAPER = Path(__file__).resolve().parent.parent / "paper"
TEX = (PAPER / "main.tex").read_text()
NUM = re.compile(r"\$([+-][\d.]+)\\pm([\d.]+)\$")


def rows(label):
    """(first cells, list of (value, error)) for each row of the table with this label."""
    body = TEX[TEX.index(f"\\label{{{label}}}"):]
    body = body[body.index("\\midrule"):body.index("\\bottomrule")]
    out = []
    for line in re.sub(r"\\midrule", "", body).split(r"\\"):
        cells = [c.strip() for c in line.split("&")]
        if len(cells) > 2:
            out.append((cells, [(float(a), float(b)) for a, b in NUM.findall(line)]))
    return out


# 95% intervals: t quantiles 2.05 (30 trials) and 2.36 (8 function draws)
def main():
    bench = {c[0]: v[-2:] for c, v in rows("tab:bench") if c[0] != "Dryer energy"}
    names = list(bench)
    sci = {c[0]: v[-2:] for c, v in rows("tab:sci")}
    groups = [("checks bind", names[:6], bench), ("checks do not bind", names[6:], bench),
              ("no pass/fail rule", list(sci), sci)]
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.75, 2.75), gridspec_kw={"width_ratios": [1.75, 1]})
    y, ticks, labels = 0, [], []
    for title, keys, src in groups:
        a.text(0.297, y - 0.1, title, fontsize=6, color=INK2, ha="right", va="center", style="italic")
        for k in keys:
            (g, ge), (h, he) = src[k]
            print(f"{title:20s} {k:22s} g {g:+.3f}+-{ge:.3f}  h {h:+.3f}+-{he:.3f}")
            a.errorbar(g, y - 0.16, xerr=2.05 * ge, fmt="s", color=AQUA, ms=3.6, lw=0.9)
            a.errorbar(h, y + 0.16, xerr=2.05 * he, fmt="o", color=BLUE, ms=3.8, lw=0.9)
            ticks.append(y)
            labels.append(k)
            y += 1
        y += 0.6
    a.set_yticks(ticks, labels)
    a.tick_params(axis="y", length=0)
    a.set(ylim=(y - 0.8, -0.7), xlim=(-0.13, 0.3), xlabel="gain in nAUC", title="A")
    a.axvline(0, color=INK2, lw=0.6)
    a.grid(axis="x", color=GRID, lw=0.6)
    a.set_axisbelow(True)
    a.errorbar([], [], xerr=[], fmt="s", color=AQUA, ms=3.6, lw=0.9, label="knowing $g$")
    a.errorbar([], [], xerr=[], fmt="o", color=BLUE, ms=3.8, lw=0.9, label="seeing $h$")
    a.legend(frameon=False, loc="lower right", handletextpad=0.3, borderaxespad=0.2)

    where = {"outside": 0, "inside, near boundary": 1, "inside, most slack": 2}
    for rate, color, marker, dx in (("20", BLUE, "o", -0.08), ("50", "#6a4ce2", "D", 0.08)):
        pts = sorted((where[c[1]], *v[1]) for c, v in rows("tab:bind") if c[0].startswith(rate))
        print(rate, pts)
        b.errorbar([p[0] + dx for p in pts], [p[1] for p in pts], yerr=[2.36 * p[2] for p in pts], fmt=marker,
                   color=color, ms=4, lw=0.9, label=f"{rate}% of designs pass")
    b.axhline(0, color=INK2, lw=0.6)
    b.grid(axis="y", color=GRID, lw=0.6)
    b.set_axisbelow(True)
    b.set_xticks([0, 1, 2], ["constraint\nbinds", "near the\nboundary", "slack"])
    b.set(xlim=(-0.4, 2.4), ylim=(-0.03, 0.2), ylabel="value of seeing $h$ (nAUC)", title="B")
    b.legend(frameon=False, loc="upper right", handletextpad=0.3, borderaxespad=0.2)
    fig.tight_layout(pad=0.4, w_pad=1.5)
    fig.savefig(PAPER / "figs" / "gain_split.pdf")


if __name__ == "__main__":
    main()
