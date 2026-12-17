"""Spearman check that performance and acceptance compete, plus per-response input use (M5).

For each gated configuration, on a Sobol scan of the design box:
    rho(perf, pass)   Spearman correlation between the performance a design would
                      earn if it passed and whether it passes.  Negative means the
                      designs that would score best are the ones more likely to be
                      rejected: the objective and the checks compete.
    top1% pass        the binding test: share of the best 1% of scanned designs,
                      ranked by performance if passed, that pass every check.
                      High means the checks are inactive at the optimum.
    rho(perf, slack)  the same against each check's signed slack (positive = passing
                      side), for the checks named below.
Input use: the inputs that move each response (finite-difference share of the
response's total sensitivity >= 5%), against the inputs that move the score.

    python diagnostics.py > ../results/applications/diagnostics.txt
"""
import importlib

import numpy as np
from scipy.stats import spearmanr

from single_objective_bo import sobol_points
from extended_bo import CONFIGS, factory


def perf_and_slacks(name, h):
    """Performance if passed, and named signed slacks (>= 0 passes)."""
    c = lambda *a: dict(a)
    if name.startswith("shampoo"):
        caps = importlib.import_module("benchmark_shampoo").RELEASE[CONFIGS[name][1]]
        q, i, l, v = h.T
        return q, c(("anionic", caps[0] - i), ("fragrance", caps[1] - l),
                    ("viscosity", np.minimum(v - caps[2], caps[3] - v)))
    if name.startswith("injection_molding"):
        r, t, fl, fo, b = h.T
        return r, c(("eject temp", 95 - t), ("fill", fl - 0.99), ("force", 440 - fo), ("bow", 0.55 - b))
    if name == "barrier_coating":
        r, d, m, w = h.T
        return r, c(("thickness", np.minimum(d - 12, 30 - d)), ("low flow", m - 1.08), ("residual", 0.12 - w))
    if name == "heat_treatment":
        hv, k, ro, e = h.T
        return -e, c(("impact", k - 40), ("runout", 0.14 - ro))
    if name == "wastewater":
        return h[:, 0], c(("NH4 worst", 5.2 - h[:, 1::3].max(1)), ("P worst", 1.2 - h[:, 2::3].max(1)),
                          ("TSS worst", 24 - h[:, 3::3].max(1)))
    if name == "electronics_cooling":
        q, t1, t2, t3, p = h.T
        return q, c(("hottest", 82 - np.maximum.reduce([t1, t2, t3])), ("fan", 5.2 - p))
    if name.startswith("warehouse_dispatch"):
        wh = importlib.import_module("benchmark_warehouse_dispatch")
        lim = 15.0 if name.endswith("staffing") else 28.0
        d = h[:, 1:21]
        stress = np.partition(d, wh.PERCENTILE_INDEX, axis=-1)[:, wh.PERCENTILE_INDEX]
        perf = 6 * h[:, 0] - h[:, -1] if name.endswith("staffing") else h[:, 0]
        return perf, c(("stress delay", lim - stress))
    if name == "microgrid_dispatch":
        q, us, ul, r = h.T
        return q, c(("short outage", 30 - us), ("long outage", 70 - ul), ("reserve", r - 160))
    if name.startswith("irrigation"):
        perf = h[:, 0] - 0.012 * h[:, -1] if name.endswith("water-cost") else h[:, 0]
        lo = 0.21 if name.endswith("water-cost") else 0.188
        return perf, c(("shallow min", h[:, 1] - lo), ("runoff", (2 if lo > 0.2 else 6) - h[:, 5]))
    return None, {}


def input_use(problem, x, eps=1e-3):
    h = problem.responses(x)
    sd = h.std(0) + 1e-12
    use = []
    for j in range(x.shape[1]):
        xp = x.copy()
        xp[:, j] = np.clip(xp[:, j] + eps, -1, 1)
        use.append(np.abs(problem.responses(xp) - h).mean(0) / sd)
    use = np.array(use)                       # (d, m)
    share = use / (use.sum(0, keepdims=True) + 1e-300)
    return (share >= 0.05).sum(0)


def main():
    print(f"{'configuration':36s} {'pass':>6s} {'rho(perf,pass)':>15s} {'top1%':>6s}  slacks (rho with perf)            inputs per response (d)")
    for name in CONFIGS:
        if name.endswith("-start"):
            continue
        make, variant, _ = factory(name)
        problem = make(variant, 0)
        n = 512 if name.startswith("warehouse") else 4096
        x = 2 * sobol_points(n, problem.dimension, 321) - 1
        h, s = problem.evaluate(x)
        uses = input_use(problem, x[:256])
        perf, slacks = perf_and_slacks(name, h)
        line = f"{name:36s} "
        if problem.gated and perf is not None:
            passed = (s > 0).astype(float)
            rho = spearmanr(perf, passed).statistic
            sl = ", ".join(f"{k} {spearmanr(perf, v).statistic:+.2f}" for k, v in slacks.items())
            top = np.argsort(-perf)[:max(1, len(perf) // 100)]
            line += f"{passed.mean():6.3f} {rho:+15.2f} {passed[top].mean():6.3f}  {sl:34s}"
        else:
            line += f"{'-':>6s} {'-':>15s} {'-':>6s}  {'':34s}"
        print(line + f" {list(map(int, uses))} ({problem.dimension})")


if __name__ == "__main__":
    main()
