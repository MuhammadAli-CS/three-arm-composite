"""Curves behind Figure 2 (bottom row) and the real-data figure of the paper.

    python three_arm/paper_bo_curves.py [--squares DIR] [--real DIR]

Summarizes stored runs into results/paper_bo_curves.json. No BO is run here. The raw runs are
results/squares_split (run_squares.py), results/real_data (real_data/pool_bo.py) and, next to it,
results/real_data_passvalue (real_data/passvalue.py, pass/fail problems only). Pass their
folders if they are on another branch.
"""
import argparse
import collections
import json
from pathlib import Path

import numpy as np
from scipy import stats

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "results/paper_bo_curves.json"
SQUARES = ["shiftsq_c0", "shiftsq_c0.5", "shiftsq_c1", "shiftsq_c2", "shiftsq_c3"]
ARMS = {"direct": "direct", "induced_mle": "induced", "composite_mle_crn": "composite"}
REAL = ["agnp", "perovskite", "propeller", "propeller_peak", "agnw", "concrete"]


def squares_runs(folder):
    """{arm: {(map, draw, seed): log10 regret after 0..40 evaluations}}, regret floored at 1e-14."""
    runs = collections.defaultdict(dict)

    def add(arm, key, best, f_min):
        if arm in ARMS:
            runs[ARMS[arm]][key] = np.log10(np.maximum(np.array(best) - f_min, 1e-14))

    for f in (ROOT / "three_arm/results_matern2").glob("*.json"):
        b = json.loads(f.read_text())
        for s, r in enumerate(b["results"].get("direct", [])):
            add("direct", (b["map"], b["config"]["draw_seed"], s), r["best"], b["f_min"])
    for f in Path(folder).glob("*/*.json"):
        b = json.loads(f.read_text())
        add(b["arm"], (b["map"], b["draw"], b["seed"]), b["best"], b["f_min"])
    keep = set.intersection(*[set(r) for r in runs.values()])
    return {a: {k: r[k] for k in keep} for a, r in runs.items()}


def band(v):
    return np.quantile(v, [0.25, 0.5, 0.75], axis=0).round(4).tolist()


def part(runs, a, b):
    """Mean gain a - b over the squares, with a 95% t interval over function draws."""
    by = collections.defaultdict(list)
    for k in runs[a]:
        if k[0] in SQUARES:
            by[k[1]].append(runs[a][k] - runs[b][k])
    m = np.array([np.mean(v, 0) for v in by.values()])
    half = stats.t.ppf(0.975, len(m) - 1) * m.std(0, ddof=1) / len(m) ** 0.5
    return [(m.mean(0) - half).round(4).tolist(), m.mean(0).round(4).tolist(), (m.mean(0) + half).round(4).tolist()]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--squares", default=ROOT / "results/squares_split")
    ap.add_argument("--real", default=ROOT / "results/real_data")
    a = ap.parse_args()
    runs = squares_runs(a.squares)
    maps = sorted({k[0] for k in runs["direct"]})
    out = {"bands": {m: {arm: band([v for k, v in r.items() if k[0] == m]) for arm, r in runs.items()} for m in maps},
           "runs": {m: sum(k[0] == m for k in runs["direct"]) for m in maps},
           "knowing_g": part(runs, "direct", "induced"), "seeing_h": part(runs, "induced", "composite"), "real": {}}
    for name in REAL:
        curves = []
        for f in sorted((Path(a.real) / name).glob("trial_*.npz")):
            d = np.load(f)
            curves.append(np.clip(d["scaled"][d["recommended"]], 0, 1))
        c, arms = np.array(curves), d["arms"].tolist()
        extra = Path(a.real).parent / "real_data_passvalue" / f"{name}.npz"
        if extra.exists():
            best = np.maximum.accumulate(d["scaled"][np.load(extra)["seen"]], 1)[:, int(d["initial"]) - 1:]
            c, arms = np.concatenate([c, best[:, None]], 1), arms + ["PassValue"]
        out["real"][name] = {"arms": arms, "initial": int(d["initial"]), "trials": len(c),
                             "mean": c.mean(0).round(4).tolist(),
                             "se": (c.std(0, ddof=1) / len(c) ** 0.5).round(4).tolist()}
    OUT.write_text(json.dumps(out))
    print(out["runs"], "knowing g", out["knowing_g"][1][-1], "seeing h", out["seeing_h"][1][-1])


if __name__ == "__main__":
    main()
