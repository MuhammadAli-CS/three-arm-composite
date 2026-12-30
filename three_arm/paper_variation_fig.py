"""Figure "high_variation" and the tables of the high-variation appendix, from stored runs (no BO is run here).

    python three_arm/paper_variation_fig.py [--src high_variation]

Summarizes the raw runs of high_variation/ (results/bo, bo_learned, bo_noisy) into
results/paper_high_variation.json, then draws paper/figs/high_variation.pdf and writes
paper/tables/variation_*.tex. Pass --src if the noisy runs are on another branch. Without
the noisy runs, the stored summary is used.
"""
import argparse
import json
from pathlib import Path

import matplotlib
import numpy as np
from scipy import stats

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "results/paper_high_variation.json"
RULES = {"0": "Target", "2": "Ripples, rate 2", "4": "Ripples, rate 4", "8": "Ripples, rate 8", "gate": "Pass/fail"}
SCALES, NOISE = ["0", "0.05", "0.1", "0.2", "0.4", "0.8", "1.6"], ["0.05", "0.1", "0.2", "0.4"]
ARMS = ["Composite", "BlackBox-Induced", "BlackBox-GP", "Random"]
COLOR = {"Composite": ("#0072B2", "-"), "BlackBox-Induced": ("#D55E00", "--"), "BlackBox-GP": ("#666666", "-"),
         "Random": ("#AAAAAA", ":")}
LINE = {"8": ("#009E73", "o", "ripples"), "gate": ("#CC79A7", "s", "pass/fail"), "0": ("#666666", "^", "target")}


def summary(a):
    """a: runs x methods x evaluations. Mean regrets and paired differences (mean, SE, p)."""
    out = {}
    for name, v in (("average", a[..., 1:].mean(-1)), ("end", a[..., -1])):
        row = {"mean": v.mean(0).tolist()}
        for part, d in (("seeing_h", v[:, 1] - v[:, 0]), ("knowing_g", v[:, 2] - v[:, 1])):
            row[part] = [d.mean(), d.std(ddof=1) / len(d) ** 0.5, float(stats.ttest_1samp(d, 0).pvalue)]
        out[name] = row
    return out


def holm(cells):
    """Holm-adjusted p of the primary outcome over all cells of one experiment."""
    order, top = sorted(cells, key=lambda k: cells[k]["average"]["seeing_h"][2]), 0
    for i, k in enumerate(order):
        top = max(top, min(1, cells[k]["average"]["seeing_h"][2] * (len(order) - i)))
        cells[k]["holm"] = top


def summarize(src):
    load = lambda *p: np.load(src.joinpath("results", *p)).astype(float)  # noqa: E731
    given = {f"{r}_{s}": load("bo", f"{r}_{s}.npy") for r in RULES for s in SCALES}
    learned = {f.stem: np.concatenate([load("bo_learned", f.name), given[f.stem][:, 2:]], 1)
               for f in sorted((src / "results/bo_learned").glob("*.npy"))}
    noisy = {f"{r}_{s}_{t}": load("bo_noisy", f"{r}_{s}_{t}.npy") for r in LINE for s in ("0.2", "0.4") for t in NOISE}
    data = {}
    for name, runs in (("given", given), ("learned", learned), ("noisy", noisy)):
        data[name] = {k: summary(a) for k, a in runs.items()}
        holm(data[name])
        print(name, len(runs), {a.shape for a in runs.values()})
    OUT.write_text(json.dumps(data))


def figure(d):
    plt.rcParams.update({"font.size": 7, "pdf.fonttype": 42, "font.family": "DejaVu Sans", "axes.spines.top": False,
                         "axes.spines.right": False, "axes.linewidth": 0.6, "axes.titlesize": 7, "legend.frameon": False})
    fig, ax = plt.subplots(1, 4, figsize=(6.75, 1.8))
    pos = np.arange(len(SCALES))
    for a, rule, title in ((ax[0], "8", "A  ripples"), (ax[1], "gate", "B  pass/fail")):
        for j, arm in enumerate(ARMS):
            col, ls = COLOR[arm]
            a.plot(pos, [d["given"][f"{rule}_{s}"]["average"]["mean"][j] for s in SCALES], color=col, ls=ls, lw=1.4, label=arm)
        a.set(title=title, ylim=(0, 0.45))
    ax[0].set_ylabel("average regret")
    for j, (rule, (col, mark, label)) in enumerate(LINE.items()):
        for a, cells in ((ax[2], [d["given"][f"{rule}_{s}"] for s in SCALES]),
                         (ax[3], [d["learned"][f"{rule}_0.4"]] + [d["noisy"][f"{rule}_0.4_{t}"] for t in NOISE])):
            m, se, _ = np.array([c["average"]["seeing_h"] for c in cells]).T
            a.errorbar(np.arange(len(m)) + 0.1 * (j - 1), m, 1.98 * se, color=col, marker=mark, ms=2.8, lw=1, label=label)
    ax[2].set(title="C  value of seeing $h$", ylabel="regret saved")
    ax[3].set(title="D  value with noise", xlabel="noise s.d. on $h$")
    ax[3].set_xticks(range(5), ["0"] + NOISE)
    for a in ax[2:]:
        a.axhline(0, color="#666666", lw=0.6)
    ax[3].legend(loc="upper left", fontsize=6, handletextpad=0.3, borderaxespad=0)
    for a in ax[:3]:
        a.set_xticks(pos, ["none"] + [s.lstrip("0") for s in SCALES[1:]], fontsize=5.5)
        a.set_xlabel("lengthscale of $h$")
    fig.legend(*ax[0].get_legend_handles_labels(), loc="lower left", ncol=4, fontsize=6.5, bbox_to_anchor=(0.02, -0.03),
               columnspacing=1, handlelength=1.6)
    fig.tight_layout(pad=0.4, w_pad=0.8, rect=(0, 0.08, 1, 1))
    fig.savefig(ROOT / "paper/figs/high_variation.pdf")


def pm(x):
    return f"${x[0]:+.3f}\\pm{x[1]:.3f}$"


def tables(d):
    def rows(cells, first):
        out = []
        for k, c in cells:
            star = "^*" if c["holm"] < 0.05 else ""
            means = " & ".join(f"{m:.3f}" for m in c["average"]["mean"])
            out.append(f"{first(k)} & {means} & {pm(c['average']['knowing_g'])} & "
                       f"{pm(c['average']['seeing_h'])[:-1]}{star}$ & {pm(c['end']['seeing_h'])} \\\\")
        return out

    folder = ROOT / "paper/tables"
    folder.mkdir(exist_ok=True)
    given, noisy = [], []
    for i, (r, name) in enumerate(RULES.items()):
        cells = [(s, d["given"][f"{r}_{s}"]) for s in SCALES]
        body = rows(cells, lambda s: f"{name if s == '0' else ''} & {'none' if s == '0' else s}")
        given += (["\\midrule"] if i else []) + body
    for i, r in enumerate(LINE):
        cells = [((s, t), d["noisy"][f"{r}_{s}_{t}"] if t != "0" else d["learned"][f"{r}_{s}"])
                 for s in ("0.2", "0.4") for t in ["0"] + NOISE]
        body = rows(cells, lambda k: f"{RULES[r] if k == ('0.2', '0') else ''} & {k[0] if k[1] == '0' else ''} & {k[1]}")
        noisy += (["\\midrule"] if i else []) + body
    (folder / "variation_given.tex").write_text("\n".join(given) + "\n")
    (folder / "variation_noisy.tex").write_text("\n".join(noisy) + "\n")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", type=Path, default=ROOT / "high_variation")
    src = ap.parse_args().src
    if (src / "results/bo_noisy").exists():
        summarize(src)
    data = json.loads(OUT.read_text())
    figure(data)
    tables(data)
    for part, cells in data.items():
        for k, c in cells.items():
            print(part, k, np.round(c["average"]["seeing_h"], 4), "holm", f"{c['holm']:.3g}", "end", np.round(c["end"]["seeing_h"][:2], 3),
                  "share", round(c["average"]["seeing_h"][0] / c["average"]["mean"][1], 2))
