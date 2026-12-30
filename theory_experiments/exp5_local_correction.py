"""Experiment 5. Correction terms that extend the local formula.

    python theory_experiments/exp5_local_correction.py        (needs sympy)

With one observation, Composite's mean is M = E g(m + rho (z - m) + sqrt(1 - rho^2) N), and
eta = 1 - rho. Let L u = u'' - (z - m) u' (prior variance 1), so that A = L g. Then
    M(z) = g(z) + eta A_1(z) + eta^2 A_2(z) + ... ,   A_1 = L g,   A_{k+1} = (L + k) A_k / (k + 1).
Keeping K terms and using g(H) = y,
    Delta_eps(y) = Var(eta A_1(H) + ... + eta^K A_K(H) | F = y) + higher order,
where K = 1 is the formula of experiment 3 and the relative error is of order eta^K whenever
Var(A_1(H) | F = y) > 0. For a polynomial g of degree d, K = d is exact at every distance.
"""
import json

import numpy as np
import sympy as sp

import common as c
import exp3_local as e3

ORDERS = (1, 2, 3, 5)
EPS = np.geomspace(0.02, 1.5, 150)
TOL = 0.1                                      # accuracy that defines the reach
z = sp.symbols("z")
# rule, prior mean, formula, observed values, and the y shown in panels A and B
CASES = [(c.Bump(), 0.7, sp.exp(-z**2 / 2), np.linspace(0.05, 0.95, 19), 0.6),
         (c.Wave(), 0.0, z * sp.exp(-z**2 / 2), np.linspace(0.05, 0.6, 19), 0.4)]
LOOK = {1: ("k", "-"), 2: (c.COMPOSITE, "--"), 3: (c.INDUCED, "-."), 5: (c.THIRD, "-")}


def terms(g, m, K):
    """A_1, ..., A_K as functions of z."""
    out, m = [], sp.nsimplify(m)
    for k in range(K):
        g = sp.expand(sp.diff(g, z, 2) - (z - m) * sp.diff(g, z) + k * g) / (k + 1)
        out.append(sp.lambdify(z, g))
    return out


def formula(A, x, p, eta, K):
    """The K-term formula at each eta, for preimages x with probabilities p."""
    V = np.array([np.broadcast_to(a(x), x.shape) for a in A[:K]])
    M = sum(eta[:, None] ** (k + 1) * V[k] for k in range(K))
    return (M - (M @ p)[:, None]) ** 2 @ p


def polynomial_check():
    """z^3 + z^2 at prior mean 0.4: three terms against the exact mean, at every distance."""
    g, m, y = np.polynomial.Polynomial([0, 0, 1, 1]), 0.4, 0.1
    x = np.sort((g - y).roots().real)
    p = np.exp(-(x - m) ** 2 / 2) / np.abs(g.deriv()(x))
    p /= p.sum()
    N, W = np.polynomial.hermite_e.hermegauss(20)
    W = W / W.sum()
    eps = np.array([0.1, 0.5, 1, 2, 3])
    rho = np.exp(-eps**2 / 2)
    M = np.array([[g(m + r * (u - m) + np.sqrt(1 - r * r) * N) @ W for u in x] for r in rho])
    exact = (M - (M @ p)[:, None]) ** 2 @ p
    return float(np.abs(formula(terms(z**3 + z**2, m, 3), x, p, e3.eta(eps), 3) / exact - 1).max())


def main():
    out, eta = {"polynomial_largest_relative_error": polynomial_check()}, e3.eta(EPS)
    c.style()
    fig, ax = c.plt.subplots(1, 3, figsize=(6.75, 2.5))
    for j, (rule, m, g, Y, shown) in enumerate(CASES):
        A = terms(g, m, max(ORDERS))
        ratio = {K: [] for K in ORDERS}
        for y in Y:
            x, p = e3.posterior(rule, y, m)
            exact = np.array([e3.delta(rule, y, m, e)[1] for e in EPS])
            for K in ORDERS:
                ratio[K].append(formula(A, x, p, eta, K) / exact)
        x, p = e3.posterior(rule, shown, m)
        exact = np.array([e3.delta(rule, shown, m, e)[1] for e in EPS])
        ax[j].plot(EPS[::6], exact[::6], "o", color=c.GREY, ms=2.6, label="exact")
        out[rule.name] = {}
        for K in ORDERS:
            col, ls = LOOK[K]
            ax[j].plot(EPS, formula(A, x, p, eta, K), color=col, ls=ls, lw=1.2, label=f"{K} term" + "s" * (K > 1))
            R = np.abs(np.array(ratio[K]) - 1)
            reach = [float(EPS[np.argmax(r > TOL)]) if (r > TOL).any() else float(EPS[-1]) for r in R]
            at = {str(e): float(np.median(R[:, np.argmin(np.abs(EPS - e))])) for e in (0.2, 0.5, 0.7, 1.0)}
            out[rule.name][K] = {"reach_median": float(np.median(reach)), "reach_smallest": min(reach),
                                 "median_relative_error_at": at}
        ax[j].set(title=f"{rule.tex}, $y={shown}$", xlabel=r"distance $\varepsilon$ (lengthscales)",
                  ylim=(0, 2.1 * exact.max()), xlim=(0, 1.5))
        k = np.arange(len(ORDERS)) + (j - 0.5) * 0.36
        ax[2].bar(k, [out[rule.name][K]["reach_median"] for K in ORDERS], 0.33,
                  color=(c.COMPOSITE, c.INDUCED)[j], label=rule.tex)
    ax[0].set_ylabel(r"$\Delta_\varepsilon(y)$")
    ax[2].set(xticks=range(len(ORDERS)), xticklabels=ORDERS, xlabel="terms in the formula", ylim=(0, 1.15),
              ylabel=f"reach (lengthscales, {TOL:.0%} error)")
    ax[2].legend(loc="upper left")
    for q, t in zip(ax, "ABC"):
        q.set_title(t, loc="left", fontweight="bold", fontsize=8)
    fig.tight_layout(pad=0.4, w_pad=1.2, rect=(0, 0.09, 1, 1))
    fig.legend(*ax[0].get_legend_handles_labels(), loc="lower left", bbox_to_anchor=(0.06, 0), ncol=5)
    c.save(fig, "exp5_local_correction")
    (c.HERE / "results/exp5.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
