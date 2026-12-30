"""Tables for run_squares.py: Composite's gain on squares, split in two.

    python three_arm/squares_tables.py                 # draws 0-15
    python three_arm/squares_tables.py --draws 0-3     # the paper's draws

direct for draws 0-3 comes from results_matern2, which these runs reproduce.
Errors and two-sided p-values are clustered by function draw.
"""
from __future__ import annotations

import argparse
import collections
import json
import math
import statistics as st
import sys
from pathlib import Path

from scipy import stats

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from three_arm.run import log_regret                                    # noqa: E402
from three_arm.run_squares import INJECTIVE, OUT, SQUARES, span          # noqa: E402

STORED = Path(__file__).resolve().parent / "results_matern2"
FITTED = ("direct", "induced_mle", "composite_mle_crn")
TRUE = ("direct", "induced_true", "composite_true")


def load(out, draws):
    """{arm: {(map, draw, seed): log10 regret after 0..40 evaluations}}"""
    runs = collections.defaultdict(dict)
    for f in STORED.glob("*.json"):
        b = json.loads(f.read_text())
        d = b["config"]["draw_seed"]
        if d in draws and b["map"] in SQUARES + INJECTIVE:
            for arm, rs in b["results"].items():
                for s, r in enumerate(rs):
                    runs[arm][b["map"], d, s] = [log_regret(v, b["f_min"]) for v in r["best"]]
    for f in Path(out).glob("*/*.json"):
        b = json.loads(f.read_text())
        if b["draw"] in draws:
            runs[b["arm"]][b["map"], b["draw"], b["seed"]] = [log_regret(v, b["f_min"]) for v in b["best"]]
    return runs


def evals_to(curve, level=-4.0):
    return next((t for t, v in enumerate(curve) if v <= level), len(curve))


OUTCOMES = {"final log10 regret": lambda c: c[-1],
            "log10 regret averaged over the run": lambda c: st.mean(c[1:]),
            "evaluations to regret 1e-4 (41 if never)": evals_to}


def clustered(diff):
    """diff: {(map, draw, seed): value}.  Mean and error over draw means."""
    by = collections.defaultdict(list)
    for (_, d, _), v in diff.items():
        by[d].append(v)
    m = [st.mean(v) for v in by.values()]
    mean = st.mean(m)
    if len(m) < 2:
        return mean, float("nan"), float("nan"), len(m), len(diff)
    se = st.stdev(m) / math.sqrt(len(m))
    p = 2 * stats.t.sf(abs(mean / se), len(m) - 1) if se else float("nan")
    return mean, se, p, len(m), len(diff)


def split(runs, maps, arms, score):
    a, b, c = (runs[x] for x in arms)
    keys = [k for k in a if k in b and k in c and k[0] in maps]
    v = {k: [score(r[k]) for r in (a, b, c)] for k in keys}
    return ({k: x[0] - x[1] for k, x in v.items()}, {k: x[1] - x[2] for k, x in v.items()},
            {k: x[0] - x[2] for k, x in v.items()}, [st.mean(x[i] for x in v.values()) for i in range(3)] if v else None)


def fmt(d):
    m, se, p, _, _ = clustered(d)
    return f"{m:+7.2f} ± {se:4.2f} (p={p:.3f})"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", default=str(OUT))
    ap.add_argument("--draws", type=span, default=span("0-15"))
    a = ap.parse_args()
    runs = load(a.out, a.draws)
    for label, arms in (("Fitted hyperparameters", FITTED), ("Induced and Composite given the true prior", TRUE)):
        for title, score in OUTCOMES.items():
            print(f"\n## {label}: {title}\n")
            print("| g | draws, runs | BB-GP | Induced | Composite | knowing g | seeing h | total |")
            print("|---|---|---|---|---|---|---|---|")
            for name, maps in [(m, [m]) for m in SQUARES] + [("all squares", SQUARES)] + \
                    [(m, [m]) for m in INJECTIVE] + [("all injective", INJECTIVE)]:
                g, h, tot, lev = split(runs, maps, arms, score)
                if not h:
                    continue
                _, _, _, nd, n = clustered(h)
                print(f"| {name} | {nd}, {n} | " + " | ".join(f"{x:.2f}" for x in lev)
                      + f" | {fmt(g)} | {fmt(h)} | {fmt(tot)} |")


if __name__ == "__main__":
    main()
