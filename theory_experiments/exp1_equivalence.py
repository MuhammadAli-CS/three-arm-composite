"""Experiment 1. Posterior of f(x) under Composite and BlackBox-Induced, overlaid.

    python theory_experiments/exp1_equivalence.py

Theory: with one response and two or more observations the posteriors agree exactly when g is
injective (or constant). So they should lie on top of each other for 2z+1 and z^3, not for z^2.
BlackBox-Induced is computed by scan(), which is given F and g and never inverts g, so the
agreement is a result and not built in.
"""
import json

import numpy as np

import common as c

X = np.array([0.6, 1.7, 3.1])                 # measured points
M = 0.0                                       # prior mean of h
SEED = 9                                      # draw shown: its z^2 distance (0.12) is near the average (0.13)
QUERY = 2.4                                   # point of the bottom row
GRID = np.linspace(0, 4, 161)                 # points of the top row
TAU = 1e-8                                    # tolerance of the scan on F
RULES = [c.Affine(), c.Cubic(), c.Square()]
REPS = 200                                    # random data sets for the average distance


def both(rule, H, X, tau=TAU):
    """(histories, weights) of Composite and of BlackBox-Induced."""
    return (H[None], np.ones(1)), c.scan(rule, rule.g(H), X, M, tau)


def distance(rule, H, X, x, tau=TAU):
    """Largest gap between the two posterior CDFs of f(x) (Kolmogorov distance)."""
    w, v = c.condition(X, x)
    (Hc, pc), (Hi, pi) = both(rule, H, X, tau)
    (mc, pc), (mi, pi) = c.project(Hc, pc, w[:, 0], M), c.project(Hi, pi, w[:, 0], M)
    t = c.quantiles(rule, np.linspace(0.01, 0.99, 60), mc, v[0], pc)
    return float(np.abs(c.cdf(rule, t, mc, v[0], pc) - c.cdf(rule, t, mi, v[0], pi)).max())


def main():
    rng = np.random.default_rng(SEED)
    H = M + np.linalg.cholesky(c.se(X, X)) @ rng.standard_normal(len(X))
    w, v = c.condition(X, GRID)
    w0, v0 = c.condition(X, QUERY)
    out = {"H": H.tolist(), "rules": {}}
    c.style()
    fig, ax = c.plt.subplots(2, 3, figsize=(6.75, 3.5), gridspec_kw={"height_ratios": [1.25, 1]})
    for j, rule in enumerate(RULES):
        models = both(rule, H, X)
        bands = []
        for Hs, p in models:
            q = []
            for i in range(len(GRID)):
                mu, pm = c.project(Hs, p, w[:, i], M)
                q.append(c.quantiles(rule, [0.05, 0.5, 0.95], mu, v[i], pm) if v[i] > 1e-10
                         else np.full(3, pm @ rule.g(mu)))      # at a measured point f is known
            bands.append(np.array(q))
        lo, hi = c.quantiles(rule, [0.003, 0.985], M + (H[None] - M) @ w0[:, 0], v0[0], np.ones(1))
        t = np.linspace(lo - 0.12 * (hi - lo), hi + 0.12 * (hi - lo), 400)
        curves = []
        for Hs, p in models:
            mu, pm = c.project(Hs, p, w0[:, 0], M)
            curves.append(c.cdf(rule, t, mu, v0[0], pm))
        a = ax[0, j]
        (l, md, h), (l2, md2, h2) = bands[0].T, bands[1].T
        a.fill_between(GRID, l, h, color=c.COMPOSITE, alpha=0.18, lw=0, label="Composite, 90% band")
        a.plot(GRID, md, color=c.COMPOSITE, lw=2.4, alpha=0.75, label="Composite, median")
        a.plot(GRID, md2, color=c.INDUCED, ls="--", lw=1.1, label="BlackBox-Induced, median")
        a.plot(GRID, l2, color=c.INDUCED, ls=":", lw=1.1, label="BlackBox-Induced, 90% band")
        a.plot(GRID, h2, color=c.INDUCED, ls=":", lw=1.1)
        a.plot(X, rule.g(H), "ko", ms=3.5, label="observations", zorder=5)
        a.axvline(QUERY, color=c.GREY, lw=0.6)
        a.set(title=rule.tex + (" (injective)" if j < 2 else " (not injective)"), xlabel="$x$")
        b = ax[1, j]
        b.plot(t, curves[0], color=c.COMPOSITE, lw=2.4, alpha=0.75)
        b.plot(t, curves[1], color=c.INDUCED, ls="--", lw=1.1)
        b.set(xlabel=f"$t$, a possible value of $f({QUERY})$", ylim=(-0.03, 1.03))
        out["rules"][rule.name] = {
            "max_band_difference": float(np.abs(bands[0] - bands[1]).max()),
            "distance_at_query": distance(rule, H, X, QUERY),
            "distance_at_query_by_tolerance": {str(t): distance(rule, H, X, QUERY, t) for t in (1e-3, 1e-4, 1e-5, 1e-6, 1e-8)}}
    ax[0, 0].set_ylabel("posterior of $f(x)$")
    ax[1, 0].set_ylabel(rf"$P(f({QUERY})\leq t\mid\mathrm{{data}})$")
    handles, labels = ax[0, 0].get_legend_handles_labels()
    fig.tight_layout(pad=0.4, w_pad=1.2, h_pad=0.8, rect=(0, 0.06, 1, 1))
    fig.legend(handles, labels, loc="lower center", ncol=5, columnspacing=1.4)
    c.save(fig, "exp1_equivalence")

    # The same distance averaged over random designs and data sets, for n = 1, 2, 3.
    for rule in RULES:
        rows = {}
        for n in (1, 2, 3):
            rng, d = np.random.default_rng(100 + n), []
            while len(d) < REPS:
                Xr, x = rng.uniform(0, 4, n), rng.uniform(0, 4)
                if n > 1 and np.diff(np.sort(Xr)).min() < 0.3 or np.abs(Xr - x).min() < 0.1:
                    continue
                d.append(distance(rule, M + np.linalg.cholesky(c.se(Xr, Xr)) @ rng.standard_normal(n), Xr, x))
            rows[n] = {"mean": float(np.mean(d)), "se": float(np.std(d, ddof=1) / REPS**0.5), "max": float(np.max(d))}
        out["rules"][rule.name]["random_data_sets"] = rows
    (c.HERE / "results/exp1.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
