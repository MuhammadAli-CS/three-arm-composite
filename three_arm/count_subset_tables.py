"""Tables, regression and figures for the redesigned constraint-count and subset grids.

    python three_arm/count_subset_tables.py            # both grids
    (results/constraints_count, results/constraints_subset; see constraints_count_grid.sh)

Gains are paired over (function draw, initial design), with designs that start
feasible dropped.  T is adaptive evaluations to the first feasible point,
censored at budget + 1.  A positive gain favours the second arm of the pair.

    fitted        BlackBox-GP (direct)     -> Composite, fitted hyperparameters
    knowing g     BlackBox-GP (direct)     -> BlackBox-Induced (latent)
    observing h   BlackBox-Induced (latent) -> Composite, known prior

(a) Count grid.  Gains per (I, p) cell, then a regression of the per-pair gain
    on I and log10 of that draw's joint feasible fraction, with standard errors
    clustered by (problem, draw).  The I coefficient is the effect of adding a
    constraint at a fixed joint rarity; the rarity coefficient is the effect of
    rarity at a fixed I.
(b) Subset grid.  Gains for sub / rot / full at matched per-constraint pass rate,
    and the differences sub - rot (axis-aligned own block vs same-size overlapping
    subspace) and rot - full (low- vs full-dimensional constraints).
"""

from __future__ import annotations

import json
import math
import re
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
COUNT, SUBSET = ROOT / "results/constraints_count", ROOT / "results/constraints_subset"
MATERN = ROOT / "results/constraints_subset_matern"
FIG = ROOT / "figures"
ARMS = ["random", "direct", "gpc", "latent", "composite", "composite_mle", "composite_mle_crn"]
# "fitted" uses composite_mle_crn: the same Monte Carlo normals at every candidate,
# as BlackBox-GP does (PR 6 fix).  The old composite_mle sampler is kept for reference.
PAIRS = [("fitted", "direct", "composite_mle_crn"), ("fitted, old", "direct", "composite_mle"), ("knowing g", "direct", "latent"),
         ("observing h", "latent", "composite"), ("known prior", "direct", "composite")]
NAME = re.compile(r"^feas_I(\d+)_p([0-9.]+)_(full|sub|rot)$")


def load(dirs):
    """problem -> list of per-pair dicts {arm: T, ..., 'rho': rho_ref, 'draw': d}."""
    out = {}
    for d in dirs:
        for path in sorted(Path(d).glob("feas_*.json")):
            blob = json.loads(path.read_text())
            B = blob["config"]["budget"]
            res = blob["results"]
            for i in range(len(res["direct"])):
                if res["direct"][i]["feasible_at_start"]:
                    continue
                row = {a: (res[a][i]["t_first"] if res[a][i]["t_first"] is not None else B + 1)
                       for a in ARMS if a in res}
                row.update(rho=blob["rho_ref"], draw=blob["draw"], B=B)
                out.setdefault(blob["map"], []).append(row)
    return out


def mse(x):
    x = np.asarray(x, float)
    return x.mean(), (x.std(ddof=1) / math.sqrt(len(x)) if len(x) > 1 else math.nan)


def cell(rows):
    s = {"n": len(rows), "rho": float(np.mean([r["rho"] for r in rows]))}
    for a in ARMS:
        if a in rows[0]:
            T = np.array([r[a] for r in rows])
            s[f"T_{a}"], s[f"hit_{a}"] = T.mean(), (T <= rows[0]["B"]).mean()
    for lab, a, b in PAIRS:
        if a in rows[0] and b in rows[0]:
            s[lab] = mse([r[a] - r[b] for r in rows])
    return s


def fmt(m):
    return f"{m[0]:+6.1f}±{m[1]:4.1f}"


def cluster_ols(y, X, groups):
    """OLS with cluster-robust (CR1) standard errors."""
    y, X = np.asarray(y, float), np.asarray(X, float)
    XtX_inv = np.linalg.inv(X.T @ X)
    beta = XtX_inv @ X.T @ y
    e = y - X @ beta
    G = sorted(set(groups))
    meat = np.zeros((X.shape[1], X.shape[1]))
    for g in G:
        idx = [i for i, h in enumerate(groups) if h == g]
        s = X[idx].T @ e[idx]
        meat += np.outer(s, s)
    n, k, m = len(y), X.shape[1], len(G)
    V = XtX_inv @ meat @ XtX_inv * (m / (m - 1)) * ((n - 1) / (n - k))
    cluster_ols.V = V
    return beta, np.sqrt(np.diag(V))


# --------------------------------------------------------------------------
def count_grid(data, lines):
    probs = sorted((p for p in data if NAME.match(p) and NAME.match(p).group(3) == "full"),
                   key=lambda p: (int(NAME.match(p).group(1)), -float(NAME.match(p).group(2))))
    if not probs:
        return None
    lines.append("(a) Number of constraints I x per-constraint pass rate p (every h_i on all of x)")
    lines.append(f"{'problem':20s} {'n':>3s} {'rho':>7s} " + " ".join(f"{'T ' + a[:6]:>9s}" for a in ARMS)
                 + "   " + "  ".join(f"{lab:>13s}" for lab, *_ in PAIRS))
    cells = {}
    for p in probs:
        c = cell(data[p])
        cells[p] = c
        lines.append(f"{p:20s} {c['n']:3d} {c['rho']:7.4f} "
                     + " ".join(f"{c.get('T_' + a, math.nan):9.1f}" for a in ARMS)
                     + "   " + "  ".join(f"{fmt(c[lab]):>13s}" for lab, *_ in PAIRS if lab in c))
    lines.append("T = mean adaptive evaluations to first feasible point (61 = never); gains = paired dT, >0 favours the 2nd arm")
    lines.append("")
    # regression: per-pair gain ~ 1 + I + log10(rho of the draw)
    lines.append("Regression of the per-pair gain on I and log10(joint feasible fraction), SE clustered by (problem, draw)")
    lines.append("Cells where both arms almost always start feasible or never finish carry little signal; all cells are used.")
    reg = {}
    for lab, a, b in PAIRS:
        y, X, grp = [], [], []
        for p in probs:
            I = int(NAME.match(p).group(1))
            for r in data[p]:
                y.append(r[a] - r[b])
                X.append([1.0, I, math.log10(r["rho"])])
                grp.append((p, r["draw"]))
        beta, se = cluster_ols(y, X, grp)
        reg[lab] = (beta, se)
        lines.append(f"  {lab:12s}  per extra constraint {beta[1]:+6.2f}±{se[1]:4.2f}   "
                     f"per decade rarer {-beta[2]:+6.2f}±{se[2]:4.2f}   (n={len(y)}, clusters={len(set(grp))})")
    # also: gain vs I alone at fixed p, the naive reading
    for lab, a in (("T direct (neg)", "direct"), ("T composite_mle_crn (neg)", "composite_mle_crn"),
                   ("T random (neg)", "random")):
        y, X, grp = [], [], []
        for p in probs:
            I = int(NAME.match(p).group(1))
            for r in data[p]:
                y.append(-r[a]); X.append([1.0, I, math.log10(r["rho"])]); grp.append((p, r["draw"]))
        beta, se = cluster_ols(y, X, grp)
        lines.append(f"  {lab:26s}  per extra constraint {beta[1]:+6.2f}±{se[1]:4.2f}   per decade rarer {-beta[2]:+6.2f}±{se[2]:4.2f}")
    lines.append("Naive slope on I alone (fixed p, so rarity grows with I):")
    for lab, a, b in PAIRS[:1]:
        y, X, grp = [], [], []
        for p in probs:
            I = int(NAME.match(p).group(1))
            for r in data[p]:
                y.append(r[a] - r[b]); X.append([1.0, I]); grp.append((p, r["draw"]))
        beta, se = cluster_ols(y, X, grp)
        lines.append(f"  {lab:12s}  per extra constraint {beta[1]:+6.2f}±{se[1]:4.2f}")
    lines.append("")
    return cells, reg


def subset_grid(data, lines):
    keys = {}
    for p in data:
        m = NAME.match(p)
        if m:
            keys.setdefault((int(m.group(1)), float(m.group(2))), {})[m.group(3)] = p
    keys = {k: v for k, v in keys.items() if {"sub", "rot"} <= set(v)}
    if not keys:
        return None
    lines.append("(b) Sub vs full with per-constraint difficulty matched (same p, sub and rot both b = d/I dims)")
    lines.append(f"{'I':>2s} {'p':>5s} {'dep':4s} {'n':>3s} {'rho':>7s} "
                 + " ".join(f"{'T ' + a[:6]:>9s}" for a in ARMS) + "   "
                 + "  ".join(f"{lab:>13s}" for lab, *_ in PAIRS))
    out = {}
    for (I, pp) in sorted(keys):
        for dep in ("sub", "rot", "full"):
            if dep not in keys[(I, pp)]:
                continue
            c = cell(data[keys[(I, pp)][dep]])
            out[(I, pp, dep)] = c
            lines.append(f"{I:2d} {pp:5g} {dep:4s} {c['n']:3d} {c['rho']:7.4f} "
                         + " ".join(f"{c.get('T_' + a, math.nan):9.1f}" for a in ARMS) + "   "
                         + "  ".join(f"{fmt(c[lab]):>13s}" for lab, *_ in PAIRS if lab in c))
    lines.append("")
    lines.append("Differences in gain (independent problems, SEs added in quadrature); >0 means the first structure helps composite more")
    for (I, pp) in sorted(keys):
        for x, y in (("sub", "rot"), ("rot", "full"), ("sub", "full")):
            if (I, pp, x) in out and (I, pp, y) in out:
                parts = []
                for lab, *_ in PAIRS:
                    m1, s1 = out[(I, pp, x)][lab]
                    m2, s2 = out[(I, pp, y)][lab]
                    parts.append(f"{lab} {m1 - m2:+6.1f}±{math.hypot(s1, s2):4.1f}")
                dT = out[(I, pp, x)]["T_direct"] - out[(I, pp, y)]["T_direct"]
                lines.append(f"  I={I} p={pp:g} {x}-{y}:  " + "   ".join(parts)
                             + f"   (direct's own T changes by {dT:+.1f})")
    # pooled over cells
    lines.append("Pooled over the four (I, p) cells:")
    for x, y in (("sub", "rot"), ("rot", "full"), ("sub", "full")):
        parts = []
        for lab, *_ in PAIRS:
            diffs = [(out[(I, pp, x)][lab], out[(I, pp, y)][lab]) for (I, pp) in keys
                     if (I, pp, x) in out and (I, pp, y) in out]
            if not diffs:
                continue
            m = np.mean([a[0] - b[0] for a, b in diffs])
            s = math.sqrt(sum(a[1] ** 2 + b[1] ** 2 for a, b in diffs)) / len(diffs)
            parts.append(f"{lab} {m:+6.1f}±{s:4.1f}")
        if parts:
            lines.append(f"  {x}-{y}:  " + "   ".join(parts))
    # The per-constraint pass rate is matched, but the joint rate is not: in "rot"
    # the overlapping low-dimensional constraints are strongly dependent, so the
    # joint feasible fraction swings over orders of magnitude between draws.
    # Rarity drives the gain (grid a), so compare structures at fixed rarity.
    lines.append("Regression on all (b) cells: per-pair outcome ~ 1 + I + log10(joint rate) + [sub] + [rot]"
                 " (full is the baseline), SE clustered by (problem, draw)")
    probs = [p for I_pp in keys.values() for p in I_pp.values()]
    metrics = [(lab, (lambda r, a=a, b=b: r[a] - r[b])) for lab, a, b in PAIRS] + \
              [(f"T {a} (neg)", (lambda r, a=a: -r[a])) for a in ("direct", "composite_mle_crn", "random")]
    reg = {}
    for lab, fn in metrics:
        y, X, grp = [], [], []
        for p in probs:
            m = NAME.match(p)
            for r in data[p]:
                y.append(fn(r))
                X.append([1.0, int(m.group(1)), math.log10(r["rho"]),
                          float(m.group(3) == "sub"), float(m.group(3) == "rot")])
                grp.append((p, r["draw"]))
        beta, se = cluster_ols(y, X, grp)
        V = cluster_ols.V
        sr = math.sqrt(V[3, 3] + V[4, 4] - 2 * V[3, 4])
        reg[lab] = (beta, se)
        lines.append(f"  {lab:20s} sub-full {beta[3]:+6.2f}±{se[3]:4.2f}   rot-full {beta[4]:+6.2f}±{se[4]:4.2f}   "
                     f"sub-rot {beta[3] - beta[4]:+6.2f}±{sr:4.2f}   per decade rarer {-beta[2]:+6.2f}±{se[2]:4.2f}   (n={len(y)})")
    lines.append("")
    out["_reg"] = reg
    return out


def matern_check(lines):
    """Kernel check: matched sub vs full with Matern draws (random, direct, composite_mle only)."""
    data = load([MATERN])
    keys = {}
    for p in data:
        m = NAME.match(p)
        keys.setdefault((int(m.group(1)), float(m.group(2))), {})[m.group(3)] = p
    if not keys:
        return
    lines.append("(c) Kernel check: matched sub vs full with Matern-5/2 draws")
    lines.append(f"{'I':>2s} {'p':>5s} {'dep':4s} {'n':>3s} {'rho':>7s} {'T random':>9s} {'T direct':>9s} {'T cmp_crn':>9s}   {'fitted':>13s}")
    for (I, pp) in sorted(keys):
        for dep in ("sub", "full"):
            if dep in keys[(I, pp)]:
                c = cell(data[keys[(I, pp)][dep]])
                lines.append(f"{I:2d} {pp:5g} {dep:4s} {c['n']:3d} {c['rho']:7.4f} {c['T_random']:9.1f} "
                             f"{c['T_direct']:9.1f} {c['T_composite_mle_crn']:9.1f}   {fmt(c['fitted']):>13s}")
    for lab, fn in (("fitted", lambda r: r["direct"] - r["composite_mle_crn"]),
                    ("fitted, old", lambda r: r["direct"] - r["composite_mle"]),
                    ("T direct (neg)", lambda r: -r["direct"]),
                    ("T composite_mle_crn (neg)", lambda r: -r["composite_mle_crn"])):
        y, X, grp = [], [], []
        for p, rows in data.items():
            m = NAME.match(p)
            for r in rows:
                y.append(fn(r))
                X.append([1.0, int(m.group(1)), math.log10(r["rho"]), float(m.group(3) == "sub")])
                grp.append((p, r["draw"]))
        beta, se = cluster_ols(y, X, grp)
        lines.append(f"  {lab:22s} sub-full {beta[3]:+6.2f}±{se[3]:4.2f}   (n={len(y)})")
    lines.append("")


def figures(cells, reg, sub):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    FIG.mkdir(exist_ok=True)
    fig, axes = plt.subplots(1, 3, figsize=(13, 3.8))
    colors = {1: "#4C72B0", 2: "#55A868", 3: "#C44E52", 4: "#8172B2"}
    if cells:
        ax = axes[0]
        for pp, mk in ((40, "o"), (20, "s"), (10, "^")):
            xs, ys, es = [], [], []
            for p, c in cells.items():
                m = NAME.match(p)
                if float(m.group(2)) == pp:
                    xs.append(int(m.group(1))); ys.append(c["fitted"][0]); es.append(c["fitted"][1])
            o = np.argsort(xs)
            ax.errorbar(np.array(xs)[o], np.array(ys)[o], np.array(es)[o], marker=mk, capsize=3,
                        label=f"p = {pp/100:.1f} per constraint")
        ax.set_xlabel("number of constraints I"); ax.set_ylabel("gain in T (BlackBox-GP − Composite)")
        ax.set_title("(a) fixed per-constraint pass rate"); ax.legend(fontsize=8); ax.set_xticks([1, 2, 3, 4])
        ax = axes[1]
        for p, c in cells.items():
            I = int(NAME.match(p).group(1))
            ax.errorbar(c["rho"], c["fitted"][0], c["fitted"][1], marker="o", color=colors[I], capsize=3,
                        label=f"I = {I}")
        h, l = ax.get_legend_handles_labels()
        uniq = dict(zip(l, h))
        ax.legend([uniq[k] for k in sorted(uniq)], sorted(uniq), fontsize=8)
        ax.set_xscale("log"); ax.set_xlabel("joint feasible fraction"); ax.set_title("(a) same cells against rarity")
        b, s = reg["fitted"]
        ax.text(0.03, 0.04, f"per extra constraint at fixed rarity: {b[1]:+.1f}±{s[1]:.1f}\n"
                f"per decade rarer at fixed I: {-b[2]:+.1f}±{s[2]:.1f}", transform=ax.transAxes, fontsize=8)
    if sub:
        ax = axes[2]
        cellkeys = sorted({k[:2] for k in sub if k != "_reg"})
        w = 0.27
        for j, (dep, col) in enumerate((("sub", "#4C72B0"), ("rot", "#DD8452"), ("full", "#937860"))):
            xs = [i + (j - 1) * w for i, k in enumerate(cellkeys) if (*k, dep) in sub]
            ys = [sub[(*k, dep)]["fitted"][0] for k in cellkeys if (*k, dep) in sub]
            es = [sub[(*k, dep)]["fitted"][1] for k in cellkeys if (*k, dep) in sub]
            ax.bar(xs, ys, w, yerr=es, color=col, capsize=2, label=dep)
        ax.set_xticks(range(len(cellkeys)), [f"I={I}\np={pp/100:g}" for I, pp in cellkeys])
        ax.set_title("(b) matched per-constraint difficulty"); ax.legend(fontsize=8)
    fig.tight_layout()
    fig.savefig(FIG / "constraint_count_subset.png", dpi=200)


def main():
    lines = []
    count = load([COUNT])
    both = load([COUNT, SUBSET])
    res = count_grid(count, lines)
    sub = subset_grid(both, lines)
    matern_check(lines)
    text = "\n".join(lines)
    print(text)
    (ROOT / "results/constraints_subset").mkdir(parents=True, exist_ok=True)
    if res:
        (COUNT / "SUMMARY.txt").write_text(text)
    if sub:
        (SUBSET / "SUMMARY.txt").write_text(text)
    if "--no-fig" not in sys.argv:
        figures(res[0] if res else None, res[1] if res else None, sub)


if __name__ == "__main__":
    main()
