"""Numerical checks of the paper's theory for one intermediate, and Figure 1.

    python three_arm/theory_checks.py            # writes paper/figs/theory_checks.pdf, prints the numbers

No sampler and no BO loop. For a polynomial g every score has finitely many
preimages, so the BlackBox-Induced posterior is a finite mixture over the
possible histories, and conditional means of g(h(x)) are Gaussian moments.

A  distance between the Composite and BlackBox-Induced posteriors of f(x)
   against the number of observations
B  variance gap Var(f | F) - Var(f | H) for one data set, with its bounds
C  gain Delta(x) against the distance to the measured point, with the limits
   from the local expansion
D  leading coefficient of the gain for (z - c)^2 against |m - c|
"""
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np
from numpy.polynomial import Polynomial as P
from scipy.stats import norm

ROOT = Path(__file__).resolve().parent.parent
RULES = {"z^3": P([0, 0, 0, 1]), "z^2": P([0, 0, 1]), "(z-1/2)^2": P([0.25, -1, 1]),
         "z^3-3z": P([0, -3, 0, 1]), "z^3-z": P([0, -1, 0, 1])}


def se(a, b):
    return np.exp(-np.subtract.outer(np.asarray(a, float), np.asarray(b, float)) ** 2 / 2)


def preimages(g, y):
    r = (g - y).roots()
    return np.unique(np.round(r[np.abs(r.imag) < 1e-7].real, 10))


def histories(g, h, K, m=0.0):
    """Every history with the scores of h, and its probability given the scores."""
    sets = []
    for v in h:
        r = preimages(g, g(v))
        sets.append(np.append(r[np.abs(r - v) > 1e-6], v))
    H = np.array(list(itertools.product(*sets)))
    dg = g.deriv()
    logw = -0.5 * np.einsum("ij,jk,ik->i", H - m, np.linalg.inv(K), H - m) - np.log(np.abs(dg(H))).sum(1)
    w = np.exp(logw - logw.max())
    return H, w / w.sum()                  # the true history is the last row


def cdf(g, t, mean, sd):
    """P(g(mean + sd Z) <= t) from the real roots of g = t."""
    r = preimages(g, t)
    edges = np.concatenate([[-np.inf], r, [np.inf]])
    mid = np.concatenate([[r[0] - 1], (r[1:] + r[:-1]) / 2, [r[-1] + 1]]) if len(r) else np.zeros(1)
    inside = g(mid) <= t
    F = norm.cdf((edges[None, :] - np.atleast_1d(mean)[:, None]) / sd)
    return (np.diff(F, axis=1) * inside).sum(1)


def equivalence(g, n, rng, reps=300, m=0.0):
    """Mean Kolmogorov distance between the two posteriors of f(x) over random designs."""
    out = []
    while len(out) < reps:
        X, x = rng.uniform(0, 3, n), rng.uniform(0, 3)
        if n > 1 and np.diff(np.sort(X)).min() < 0.3 or np.abs(X - x).min() < 0.1:
            continue
        K, k = se(X, X), se(X, [x])[:, 0]
        w = np.linalg.solve(K, k)
        sd = math.sqrt(1 - k @ w)
        h = m + np.linalg.cholesky(K) @ rng.standard_normal(n)
        H, p = histories(g, h, K, m)
        means = m + (H - m) @ w
        ts = g(means[-1] + sd * norm.ppf(np.linspace(0.02, 0.98, 25)))
        C = np.array([cdf(g, t, means, sd) for t in ts])
        out.append(np.abs(C[:, -1] - C @ p).max())
    return float(np.mean(out)), float(np.std(out, ddof=1) / math.sqrt(reps))


Z, W = np.polynomial.hermite_e.hermegauss(40)
W = W / W.sum()


def mean_after(g, s, sd):
    """E g(s + sd Z), exact for polynomials."""
    return (g(np.asarray(s)[..., None] + sd * Z) * W).sum(-1)


def gain(g, eps, second=None, m=0.0, nodes=1000, nodes2=120):
    """Delta at distance eps from x1 = 0; `second` places another observation there."""
    X = np.array([0.0] if second is None else [0.0, second])
    K, k = se(X, X), se(X, [eps])[:, 0]
    w = np.linalg.solve(K, k)
    sd = math.sqrt(max(1 - k @ w, 0))
    u = np.linspace(-7, 7, nodes)
    if second is None:
        H = (m + u)[:, None]
        q = norm.pdf(u)
    else:
        u = np.linspace(-6, 6, nodes2)
        A = np.linalg.cholesky(K)
        G = np.stack(np.meshgrid(u, u, indexing="ij"), -1).reshape(-1, 2)
        H, q = m + G @ A.T, norm.pdf(G).prod(1)
    q = q / q.sum()
    total = 0.0
    for h, qi in zip(H, q):
        if qi < 1e-12:
            continue
        B, p = histories(g, h, K, m)
        f = mean_after(g, m + (B - m) @ w, sd)
        total += qi * (p @ f**2 - (p @ f) ** 2)
    return total


def coefficient(g, m=0.0, nodes=4000):
    """E Var(g''(H) - (H - m) g'(H) | g(H)) for a unit-variance prior."""
    D = g.deriv(2) - P([-m, 1]) * g.deriv()
    u = np.linspace(-8, 8, nodes)
    q = norm.pdf(u) / norm.pdf(u).sum()
    total = 0.0
    for h, qi in zip(m + u, q):
        B, p = histories(g, [h], np.eye(1), m)
        d = D(B[:, 0])
        total += qi * (p @ d**2 - (p @ d) ** 2)
    return total


def square_coefficient(d, nodes=20000):
    """E[4 y d^2 / cosh^2(sqrt(y) d)] for g = (z - c)^2, d = m - c, unit variance."""
    z = np.linspace(-9, 9, nodes) + d       # h - c
    q = norm.pdf(z - d) / norm.pdf(z - d).sum()
    return float((q * 4 * z**2 * d**2 / np.cosh(z * d) ** 2).sum())


def variance_gap(m=0.7, x=0.8, nodes=300):
    """g(z) = exp(-z^2/2), one observation at 0: the gap for h(x1) > 0 and < 0, and the bounds."""
    y = np.linspace(0.02, 0.995, nodes)
    u = np.sqrt(-2 * np.log(y))
    h = np.stack([u, -u])
    p = norm.pdf(h - m)
    p = p / p.sum(0)
    rho = math.exp(-x * x / 2)
    v = 1 - rho**2
    mu = m + rho * (h - m)
    M = np.exp(-mu**2 / (2 * (1 + v))) / math.sqrt(1 + v)
    V = np.exp(-mu**2 / (1 + 2 * v)) / math.sqrt(1 + 2 * v) - M**2
    without = (p * (V + M**2)).sum(0) - (p * M).sum(0) ** 2
    w2 = np.ptp(V, axis=0)
    D = without - V
    return {"y": y.tolist(), "positive": D[0].tolist(), "negative": D[1].tolist(), "average": (p * D).sum(0).tolist(),
            "lower": (-w2).tolist(), "upper": (np.ptp(M, axis=0) ** 2 / 4 + w2).tolist()}


def main():
    rng = np.random.default_rng(0)
    out = {"equivalence": {}, "rate": {}, "symmetry": {}, "variance_gap": variance_gap()}
    for name in ("z^3", "z^2", "(z-1/2)^2", "z^3-3z"):
        out["equivalence"][name] = [equivalence(RULES[name], n, rng) for n in (1, 2, 3, 4)]
    eps = np.geomspace(0.02, 1, 9)
    for name in ("(z-1/2)^2", "z^3-z", "z^3-3z"):
        g = RULES[name]
        out["rate"][name] = {"gain": [gain(g, e) for e in eps], "coefficient": coefficient(g)}
    out["rate"]["(z-1/2)^2, two"] = {"gain": [gain(RULES["(z-1/2)^2"], e, 1.0) for e in eps]}
    d = np.linspace(0, 3, 25)
    out["symmetry"] = {"d": d.tolist(), "coefficient": [square_coefficient(v) for v in d]}
    for e in (0.1, 0.5):
        out["symmetry"][str(e)] = [gain(P([v * v, -2 * v, 1]), e) / (1 - math.exp(-e * e / 2)) ** 2 for v in d]
    out["eps"] = eps.tolist()
    (ROOT / "results/theory_checks.json").write_text(json.dumps(out, indent=1))
    return out


def figure(out):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 7, "pdf.fonttype": 42, "font.family": "DejaVu Sans", "axes.spines.top": False,
                         "axes.spines.right": False, "axes.linewidth": 0.6, "lines.linewidth": 1.4,
                         "legend.frameon": False, "legend.fontsize": 6.3})
    blue, orange, green, grey = "#0072B2", "#D55E00", "#009E73", "#666666"
    fig, ax = plt.subplots(1, 4, figsize=(6.75, 1.75))
    a = ax[0]
    for name, c, mk, lab in (("(z-1/2)^2", orange, "s", "$(z-\\frac{1}{2})^2$"), ("z^3-3z", green, "^", "$z^3-3z$"),
                             ("z^2", blue, "o", "$z^2$"), ("z^3", grey, "D", "$z^3$")):
        v = np.array(out["equivalence"][name])
        a.errorbar([1, 2, 3, 4], v[:, 0], v[:, 1], color=c, marker=mk, ms=3.5, label=lab)
    a.set(xticks=[1, 2, 3, 4], xlabel="observations $n$", ylabel="distance between posteriors", ylim=(-0.015, 0.45))
    a.legend(loc="upper left", bbox_to_anchor=(-0.02, 1.04), handlelength=1.3, labelspacing=0.25)
    a = ax[1]
    q = out["variance_gap"]
    a.fill_between(q["y"], q["lower"], q["upper"], color=grey, alpha=0.18, lw=0, label="bounds")
    a.plot(q["y"], q["positive"], color=blue, label="$h(x_1)>0$")
    a.plot(q["y"], q["negative"], color=orange, ls="--", label="$h(x_1)<0$")
    a.axhline(0, color=grey, lw=0.5)
    a.set(xlabel="observed objective", ylabel="variance gap", ylim=(-0.028, 0.055))
    a.legend(loc="upper right", bbox_to_anchor=(1.04, 1.04), handlelength=1.6, labelspacing=0.25)
    a = ax[2]
    e = np.array(out["eps"])
    for name, c, mk, lab in (("(z-1/2)^2, two", orange, "s", "$(z-\\frac{1}{2})^2$, $n=2$"),
                             ("z^3-z", green, "^", "$z^3-z$, $n=1$"), ("(z-1/2)^2", blue, "o", "$(z-\\frac{1}{2})^2$, $n=1$")):
        r = out["rate"][name]
        a.loglog(e, r["gain"], color=c, marker=mk, ms=3.5, lw=0, label=lab)
        lead = r["coefficient"] * e**4 / 4 if "coefficient" in r else r["gain"][0] * (e / e[0]) ** 2
        a.loglog(e, lead, color=c, lw=1, ls="-" if "coefficient" in r else "--")
    a.set(xlabel="distance $\\varepsilon$", ylabel="gain $\\Delta(x)$")
    a.set_ylim(1e-9, None)
    a.legend(loc="lower right", bbox_to_anchor=(1.05, -0.03), handlelength=0.8, labelspacing=0.2, fontsize=5.6)
    a = ax[3]
    s = out["symmetry"]
    a.plot(s["d"], s["coefficient"], color=blue, label="limit")
    a.plot(s["d"][::2], s["0.1"][::2], color=orange, marker="o", ms=3.5, lw=0, label="$\\varepsilon=0.1$")
    a.plot(s["d"][::2], s["0.5"][::2], color=green, marker="^", ms=3.5, lw=0, label="$\\varepsilon=0.5$")
    a.set(xlabel="$|m-c|$ (prior st. dev.)", ylabel="$\\Delta(x)/(1-\\rho)^2$")
    a.legend(loc="upper right", bbox_to_anchor=(1.06, 1.04), handlelength=1.2)
    for a, t in zip(ax, "ABCD"):
        a.set_title(t, loc="left", fontsize=8, fontweight="bold", pad=3)
    fig.tight_layout(pad=0.4, w_pad=0.7)
    fig.savefig(ROOT / "paper/figs/theory_checks.pdf")


if __name__ == "__main__":
    data = main() if "--figure" not in sys.argv else json.loads((ROOT / "results/theory_checks.json").read_text())
    figure(data)
    for name, v in data["equivalence"].items():
        print(name, [f"{m:.4f}+/-{s:.4f}" for m, s in v])
    for name, r in data["rate"].items():
        print(name, "coefficient", r.get("coefficient"), "slope at 0:", math.log(max(r["gain"][1], 1e-300) / max(r["gain"][0], 1e-300)) / math.log(data["eps"][1] / data["eps"][0]) if r["gain"][0] > 1e-14 else 0,
              "ratio to limit", [round(4 * v / e**4 / r["coefficient"], 3) for v, e in zip(r["gain"], data["eps"])] if r.get("coefficient", 0) > 1e-9 else r["gain"][:3])
    s = data["symmetry"]
    i = int(np.argmax(s["coefficient"]))
    print("symmetry peak", s["d"][i], s["coefficient"][i], [round(x, 3) for x in s["coefficient"][::4]], [round(x, 3) for x in s["0.1"][::4]], [round(x, 3) for x in s["0.5"][::4]])
