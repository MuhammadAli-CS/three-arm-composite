"""Experiment 4. Tighter bounds on the variance gap D(H) = Var(f(x) | F) - Var(f(x) | H).

    python theory_experiments/exp4_tighter_bounds.py

The histories H_1, ..., H_r that explain F have probabilities p_i, and Composite's mean and variance
under them are M_i and V_i. Three pairs of bounds, each valid for every data set:
  ranges    -(max V - min V)  and  (max M - min M)^2 / 4 + max V - min V       (experiment 2)
  paired    same lower bound; upper bound  max over p of [Var_p(M) + E_p V]  -  min V
            uses which M_i goes with which V_i, not the probabilities. Both ends are the best
            possible without the probabilities.
  sharp     Var(f(x) | F) - max V  and  Var(f(x) | F) - min V
            uses the probabilities. Both ends are attained, so no bound that depends on F alone
            can be tighter.
For cos z, M and V satisfy V = (1 - q^2)/2 - (1 - q) M^2, so the paired bounds are closed:
    -q (1 - q)  <=  D(H)  <=  q,        q = exp(-Var(h(x) | H)),       instead of q (2 - q).
"""
import json

import numpy as np

import common as c
import exp1_equivalence as e1
import exp2_variance_gap as e2

SEED = 0
SETS, SHOWN = 2000, 80
MEANS, REPS = (0.0, 0.25, 0.5, 1.0), 200       # one-observation check for z^2


def paired_upper(M, V):
    """max over probability vectors p of Var_p(M) + E_p V, minus min V. The maximum of
    E(V + M^2) - (E M)^2 lies on an edge of a convex hull, so two histories are enough."""
    d2, dV = np.subtract.outer(M, M) ** 2, np.subtract.outer(V, V)
    with np.errstate(divide="ignore", invalid="ignore"):
        p = np.where(d2 > 0, np.clip(0.5 + dV / (2 * d2), 0, 1), (dV > 0) * 1.0)
    return (p * V[:, None] + (1 - p) * V + p * (1 - p) * d2).max() - V.min()


def bounds(rule, H, X, m, x):
    """D(H), the three pairs of bounds, and the smallest and largest D over the histories."""
    w, v = c.condition(X, [x])
    Hs, p = c.candidates(rule, rule.g(H), X, m)
    M, V = (a[:, 0] for a in rule.moments(m + (Hs - m) @ w, v))
    V0 = rule.moments(m + (H - m) @ w, v)[1][0]
    total = p @ (V + (M - p @ M) ** 2)
    lo, hi = e2.limits(M.min(), M.max(), V.min(), V.max())
    return total - V0, (lo, hi), (lo, paired_upper(M, V)), (total - V.max(), total - V.min())


def main():
    rng = np.random.default_rng(SEED)
    bump, out = c.Bump(), {}
    c.style()
    fig, (a, b, d) = c.plt.subplots(1, 3, figsize=(6.75, 2.3))

    # A: one observation, the setting of experiment 2 B
    R = [[bounds(bump, np.array([z]), e2.XB, e2.MB, e2.QUERY_B) for z in bump.preimages(y)] for y in e2.Y]
    D = np.array([[q[0] for q in r] for r in R])
    B = np.array([r[0][1:] for r in R])                        # y, kind, (lower, upper)
    a.fill_between(e2.Y, B[:, 0, 0], B[:, 0, 1], color=c.GREY, alpha=0.15, lw=0)
    a.plot(e2.Y, B[:, 0], color="k", lw=1)
    a.plot([], [], color="k", lw=1, label="ranges")
    a.plot(e2.Y, B[:, 1, 1], color=c.THIRD, ls="--", label="paired (upper)")
    a.plot(e2.Y, B[:, 2], color=c.INDUCED, lw=1.6)
    a.plot([], [], color=c.INDUCED, lw=1.6, label="sharp")
    a.plot(np.repeat(e2.Y[::15], 2), D[::15].ravel(), "o", color=c.COMPOSITE, ms=2.4, label="$D(H)$", zorder=5)
    a.axhline(0, color=c.GREY, lw=0.5)
    a.set(xlabel="observed objective $f(x_1)$", ylabel="variance gap $D(H)$", title=bump.tex + ", $n=1$",
          ylim=(-0.028, 0.06))
    a.legend(loc="upper right")

    # B, C: three observations, the setting of experiment 2 C
    R = [bounds(bump, H, e2.XA, e2.MC, e2.QUERY_C) for H in e2.draws(e2.XA, e2.MC, SETS, rng)]
    D, B = np.array([r[0] for r in R]), np.array([r[1:] for r in R])
    width = B[:, :, 1] - B[:, :, 0]
    i, k = np.arange(SHOWN)[np.argsort(D[:SHOWN])], np.arange(SHOWN)
    b.vlines(k, B[i, 0, 0], B[i, 0, 1], color=c.GREY, alpha=0.4, lw=1.6, label="ranges")
    b.vlines(k, B[i, 2, 0], B[i, 2, 1], color=c.INDUCED, lw=1.6, label="sharp")
    b.plot(k, D[i], "o", color=c.COMPOSITE, ms=1.8, label="$D(H)$")
    b.axhline(0, color=c.GREY, lw=0.5)
    b.set(xlabel=f"{SHOWN} random data sets, sorted by $D(H)$", title=bump.tex + ", $n=3$", ylim=(-0.035, 0.4))
    b.legend(loc="upper left")
    for j, (name, col, ls) in enumerate((("ranges", "k", "-"), ("paired", c.THIRD, "--"), ("sharp", c.INDUCED, "-"))):
        d.plot(np.sort(width[:, j]), np.arange(1, SETS + 1) / SETS, color=col, ls=ls, label=name)
        lo, hi = B[:, j].T
        out[name] = {"inside": bool(np.all((D >= lo - 1e-9) & (D <= hi + 1e-9))),
                     "median_width": float(np.median(width[:, j])), "mean_width": float(width[:, j].mean()),
                     "share_of_sets_where_D>0_is_certain": float(np.mean(lo > 1e-12))}
    d.set(xlabel="distance between the two bounds", ylabel="share of data sets", title=bump.tex + ", $n=3$",
          ylim=(0, 1.02), xlim=(0, None))
    d.legend(loc="lower right")
    for q, t in zip((a, b, d), "ABC"):
        q.set_title(t, loc="left", fontweight="bold", fontsize=8)
    fig.tight_layout(pad=0.4, w_pad=1.2)
    c.save(fig, "exp4_tighter_bounds")
    out["share_of_sets_with_D>0"] = float(np.mean(D > 0))

    # cos z: the closed paired bound, checked on the data sets of experiment 2 A
    cos, v = c.Cosine(), c.condition(e2.XA, e2.GRID)[1]
    q = np.exp(-v)
    D = np.array([e2.gap(cos, H, e2.XA, e2.MA, e2.GRID)[0] for H in e2.draws(e2.XA, e2.MA, SETS, rng)])
    out["cos_closed"] = {"inside": bool(np.all((D >= -q * (1 - q) - 1e-9) & (D <= q + 1e-9))),
                         "upper_at_x_2.4": {"ranges": float(q[96] * (2 - q[96])), "paired": float(q[96])}}

    # z^2 with one observation: the gap is zero only when the prior mean is at the center
    out["z2_one_observation"] = {}
    for m in MEANS:
        rng, r, old = np.random.default_rng(101), [], e1.M
        e1.M = m
        while len(r) < REPS:
            X, x = rng.uniform(0, 4, 1), rng.uniform(0, 4)
            if abs(X[0] - x) > 0.1:
                r.append(e1.distance(c.Square(), m + rng.standard_normal(1), X, x))
        e1.M = old
        out["z2_one_observation"][m] = {"mean": float(np.mean(r)), "se": float(np.std(r, ddof=1) / REPS**0.5)}
    (c.HERE / "results/exp4.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
