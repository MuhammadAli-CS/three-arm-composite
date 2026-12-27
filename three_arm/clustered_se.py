"""Standard errors clustered by function draw for the paper's S5-S9 tables.

S5-S9 repeat several initial designs on each function draw, so runs that share a
draw are not independent. Here every paired difference is averaged within a draw,
and the standard error and two-sided t-test are taken over the draw means.
The point estimate is the mean over all pairs.

    python three_arm/clustered_se.py

Reads stored results only. nAUC is one minus the mean normalised gap
(best - f_min) / (M - f_min) over the adaptive evaluations, with M = max h_0.
"""
import collections
import json
import math
import statistics
from pathlib import Path

from scipy import stats

R = Path(__file__).resolve().parent.parent / "results"
REGRET_FLOOR = 1e-14  # as in run.py
PAIRS = {"total": ("composite_mle_crn", "direct"), "information": ("composite", "latent"),
         "information (heavy)": ("composite", "latent_heavy"), "heavy - default": ("latent_heavy", "latent"),
         "prior": ("latent", "direct")}


def load(*folders):
    return [json.loads(p.read_text()) for f in folders for p in sorted((R / f).glob("*@d*.json"))]


def worst_scores(blobs):
    """{draw: M}. An infeasible design scores M, so a run that starts infeasible reveals it."""
    M = {}
    for b in blobs:
        for runs in b["results"].values():
            for r in runs:
                if not r["feasible_at_start"]:
                    M.setdefault(b["draw"], r["best"][0])
    return M


def nauc_table(blobs, M):
    """{problem: {arm: {(draw, design): nAUC}}}"""
    out = collections.defaultdict(lambda: collections.defaultdict(dict))
    for b in blobs:
        lo, hi = b["f_min"], M[b["draw"]]
        for arm, runs in b["results"].items():
            for i, r in enumerate(runs):
                gaps = [(v - lo) / (hi - lo) for v in r["best"][1:]]
                out[b["map"]][arm][b["draw"], i] = 1 - sum(gaps) / len(gaps)
    return out


def first_pass_table(blobs):
    """{problem: {arm: {(draw, design): evaluations to the first pass}}}, starts that pass dropped."""
    out = collections.defaultdict(lambda: collections.defaultdict(dict))
    for b in blobs:
        for arm, runs in b["results"].items():
            for i, r in enumerate(runs):
                if not r["feasible_at_start"]:
                    miss = b["config"]["budget"] + 1
                    out[b["map"]][arm][b["draw"], i] = miss if r["t_first"] is None else r["t_first"]
    return out


def log_regret_table(blobs):
    """{problem: {arm: {(draw, design): final log10 regret}}}, floored as in run.log_regret."""
    out = collections.defaultdict(lambda: collections.defaultdict(dict))
    for b in blobs:
        for arm, runs in b["results"].items():
            for i, r in enumerate(runs):
                out[b["map"]][arm][b["draw"], i] = math.log10(max(r["best"][-1] - b["f_min"], REGRET_FLOOR))
    return out


def minus(a, b):
    return {k: a[k] - b[k] for k in a if k in b}


def clustered(d):
    """Mean over pairs, clustered SE, p-value, number of draws, number of pairs."""
    groups = collections.defaultdict(list)
    for (draw, _), v in d.items():
        groups[draw].append(v)
    means = [statistics.mean(v) for v in groups.values()]
    se = statistics.stdev(means) / math.sqrt(len(means))
    t = statistics.mean(means) / se if se else float("inf")
    return statistics.mean(d.values()), se, 2 * stats.t.sf(abs(t), len(means) - 1), len(means), len(d)


def show(label, d, digits=3):
    m, se, p, k, n = clustered(d)
    print(f"  {label:44s} {m:+.{digits}f} +/- {se:.{digits}f}  p={p:.3f}  draws={k} pairs={n}")


def report(title, table, baseline=None):
    print(f"\n{title}")
    diffs = {}
    for name in sorted(table):
        for label, (a, b) in PAIRS.items():
            if a in table[name] and b in table[name]:
                diffs[name, label] = minus(table[name][a], table[name][b])
                show(f"{name} {label}", diffs[name, label])
    for (name, label), d in diffs.items():
        base = baseline(name) if baseline else None
        if base and base != name:
            show(f"{name} - {base.split('_')[-1]}, {label}", minus(d, diffs[base, label]))


def main():
    bind = load("constraints_bind", "constraints_bind_crn", "constraints_bind_heavy")
    report("S9, binding at a fixed pass rate (nAUC)", nauc_table(bind, worst_scores(bind)),
           lambda n: n.rsplit("_", 1)[0] + "_slack")
    one, twenty = load("constraints_obj", "constraints_obj_crn"), load("constraints_obj20", "constraints_obj20_crn")
    M = worst_scores(one)          # h_0 depends on the draw only
    for title, blobs in (("S7, 1% feasible (nAUC)", one), ("S8, 20% feasible (nAUC)", twenty)):
        report(title, nauc_table(blobs, M), lambda n: n.rsplit("_c", 1)[0] + "_c0")

    print("\nEvaluations to the first pass, BlackBox-GP minus Composite (S5, S7)")
    for blobs in (load("constraints", "constraints_crn"), one):
        for name, arms in sorted(first_pass_table(blobs).items()):
            if "composite_mle_crn" in arms:
                show(name, minus(arms["direct"], arms["composite_mle_crn"]), 1)
    print("\nEvaluations to the first pass, split by channel (S6)")
    split = load("constraints_induced")
    regret = log_regret_table(split)
    for name, arms in sorted(first_pass_table(split).items()):
        show(f"{name} knowing g", minus(arms["direct"], arms["latent"]), 1)
        show(f"{name} observing h", minus(arms["latent"], arms["composite"]), 1)
        d = minus(regret[name]["latent"], regret[name]["composite"])
        show(f"{name} observing h, log10 regret", {k: v for k, v in d.items() if k in arms["latent"]}, 2)


if __name__ == "__main__":
    main()
