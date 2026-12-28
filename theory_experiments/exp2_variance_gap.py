"""Experiment 2. The variance gap D(H) = Var(f(x) | F) - Var(f(x) | H) and its bounds.

    python theory_experiments/exp2_variance_gap.py

Theory: if a_M(F) <= M(H) <= b_M(F) and a_V(F) <= V(H) <= b_V(F), where M and V are the mean
and variance of f(x) under Composite, then for every data set
    -(b_V - a_V)  <=  D(H)  <=  (b_M - a_M)^2 / 4 + (b_V - a_V).
Two bounded rules, so E f(x)^2 < infinity:
  cos z          the four bounds are closed formulas in v = Var(h(x) | H) (Cosine.ranges)
  exp(-z^2/2)    finitely many histories explain F, so the four bounds are the exact smallest
                 and largest value of M and V over them
BlackBox-Induced is exact here (candidates), no sampling; only the data sets are random.
"""
import json

import numpy as np

import common as c

SEED = 0
# A: cos z, three measured points, many data sets from the prior, query x varies
XA, MA, SETS_A = np.array([0.6, 1.7, 3.1]), 0.5, 2000
GRID, SHOWN = np.linspace(0, 4, 161), 60
# B: bump, one measured point at 0
XB, MB, QUERY_B = np.array([0.0]), 0.7, 0.8
Y = np.linspace(0.02, 0.995, 300)
# C: bump, three measured points, one query
MC, QUERY_C, SETS_C, SHOWN_C = 0.7, 2.4, 2000, 80


def limits(aM, bM, aV, bV):
    return -(bV - aV), (bM - aM) ** 2 / 4 + (bV - aV)


def gap(rule, H, X, m, x):
    """D(H) and its bounds at each x, with M and V ranged over the histories that explain F."""
    w, v = c.condition(X, x)
    Hs, p = c.candidates(rule, rule.g(H), X, m)
    M, V = rule.moments(m + (Hs - m) @ w, v)
    M0, V0 = rule.moments(m + (H - m) @ w, v)
    mean = p @ M
    D = p @ (V + (M - mean) ** 2) - V0
    return D, limits(M.min(0), M.max(0), V.min(0), V.max(0))


def draws(X, m, n, rng):
    return m + rng.standard_normal((n, len(X))) @ np.linalg.cholesky(c.se(X, X)).T


def summary(D, lo, hi):
    """Averages over data sets (first axis)."""
    n = len(D)
    return {"inside": bool(np.all((D >= lo - 1e-9) & (D <= hi + 1e-9))),
            "share_negative": float(np.mean(D < -1e-9)), "mean_D": float(D.mean()),
            "se_mean_D": float(D.std(ddof=1) / n**0.5), "min_D": float(D.min()), "max_D": float(D.max()),
            "largest_D_over_upper": float((D / hi).max()), "largest_minusD_over_minuslower": float((D / lo).max()),
            "median_D_over_upper_when_positive": float(np.median((D / np.broadcast_to(hi, D.shape))[D > 1e-9]))}


def main():
    rng = np.random.default_rng(SEED)
    cos, bump, out = c.Cosine(), c.Bump(), {}
    c.style()
    fig, (a, b, d) = c.plt.subplots(1, 3, figsize=(6.75, 2.25))

    v = c.condition(XA, GRID)[1]
    lo, hi = limits(*cos.ranges(v))
    D = np.array([gap(cos, H, XA, MA, GRID)[0] for H in draws(XA, MA, SETS_A, rng)])
    away = v > 1e-6                                       # at a measured point D = 0
    out["A_cos"] = {"inside_at_every_x": bool(np.all((D >= lo - 1e-9) & (D <= hi + 1e-9))),
                    "at_x_2.4": summary(D[:, 96], lo[96], hi[96]),
                    "largest_D_over_upper_any_x": float((D[:, away] / hi[away]).max()),
                    "largest_minusD_over_minuslower_any_x": float((D[:, away] / lo[away]).max())}
    a.fill_between(GRID, lo, hi, color=c.GREY, alpha=0.15, lw=0)
    a.plot(GRID, lo, color="k", lw=1, label="theory bounds")
    a.plot(GRID, hi, color="k", lw=1)
    a.plot(GRID, D[:SHOWN].T, color=c.COMPOSITE, lw=0.5, alpha=0.45)
    a.plot([], [], color=c.COMPOSITE, lw=0.8, label="$D(H)$, one data set each")
    a.plot(GRID, D.mean(0), color=c.INDUCED, lw=1.6, label="average of $D(H)$")
    a.plot(XA, np.zeros(3), "ko", ms=3, zorder=5)
    a.set(xlabel="query $x$", ylabel="variance gap $D(H)$", title=cos.tex + ", $n=3$", ylim=(-0.32, 1.75))
    a.legend(loc="upper center")

    D, L, U = [], [], []
    for y in Y:
        u = bump.preimages(y)
        r = [gap(bump, np.array([z]), XB, MB, [QUERY_B]) for z in u]
        D.append([q[0][0] for q in r])
        L.append(r[0][1][0][0])
        U.append(r[0][1][1][0])
    D, L, U = np.array(D), np.array(L), np.array(U)
    out["B_bump_n1"] = {"inside": bool(np.all((D >= L[:, None] - 1e-9) & (D <= U[:, None] + 1e-9))),
                        "min_D": float(D.min()), "max_D": float(D.max()),
                        "largest_D_over_upper": float((D / U[:, None]).max()),
                        "largest_minusD_over_minuslower": float((D / L[:, None]).max())}
    b.fill_between(Y, L, U, color=c.GREY, alpha=0.15, lw=0)
    b.plot(Y, L, color="k", lw=1, label="theory bounds")
    b.plot(Y, U, color="k", lw=1)
    b.plot(Y, D[:, 1], color=c.COMPOSITE, label="$D(H)$, $h(x_1)>0$")
    b.plot(Y, D[:, 0], color=c.THIRD, ls="--", label="$D(H)$, $h(x_1)<0$")
    b.axhline(0, color=c.GREY, lw=0.5)
    b.set(xlabel="observed objective $f(x_1)$", title=bump.tex + ", $n=1$", ylim=(-0.028, 0.053))
    b.legend(loc="upper right")

    R = [gap(bump, H, XA, MC, [QUERY_C]) for H in draws(XA, MC, SETS_C, rng)]
    D, L, U = np.array([(q[0][0], q[1][0][0], q[1][1][0]) for q in R]).T
    out["C_bump_n3"] = summary(D, L, U)
    i = np.arange(SHOWN_C)[np.argsort(D[:SHOWN_C])]
    k = np.arange(SHOWN_C)
    d.vlines(k, L[i], U[i], color=c.GREY, alpha=0.45, lw=1.6, label="theory bounds")
    d.plot(k, D[i], "o", color=c.COMPOSITE, ms=2.2, label="$D(H)$")
    d.axhline(0, color=c.GREY, lw=0.5)
    d.set(xlabel=f"{SHOWN_C} random data sets, sorted by $D(H)$", title=bump.tex + ", $n=3$", ylim=(-0.035, 0.34))
    d.legend(loc="upper left")
    for q, t in zip((a, b, d), "ABC"):
        q.set_title(t, loc="left", fontweight="bold", fontsize=8)
    fig.tight_layout(pad=0.4, w_pad=1.2)
    c.save(fig, "exp2_variance_gap")
    (c.HERE / "results/exp2.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
