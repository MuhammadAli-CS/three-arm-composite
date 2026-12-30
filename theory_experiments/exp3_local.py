"""Experiment 3. Expected variance reduction close to the measured point.

    python theory_experiments/exp3_local.py

Observe F = g(h(x1)) = y and predict at distance eps. With eta = 1 - Corr(h(x1), h(x1 + eps)),
    Delta_eps(y) = Var(Y | F = y) - E[Var(Y | H) | F = y]
                 = eta^2 Var(A(H) | F = y) + o(eta^2),     A(z) = g''(z) - (z - m) g'(z).
Both rules are bounded, have all derivatives bounded, and have two preimages with nonzero slope
for almost every y, so the proposition applies. Left side: closed-form Gaussian moments, no
approximation. Right side: the leading term only.
"""
import json

import numpy as np

import common as c

EPS = np.geomspace(0.01, 2, 24)               # distance in lengthscales
SHOWN = (0.1, 0.5, 1.0)                       # distances in the right panel
# rule, prior mean of h, observed value y for the left and middle panels
CASES = [(c.Bump(), 0.7, 0.6), (c.Wave(), 0.0, 0.4)]
COLORS = {0.1: (c.COMPOSITE, "o"), 0.5: (c.INDUCED, "s"), 1.0: (c.THIRD, "^")}


def posterior(rule, y, m):
    H, p = c.candidates(rule, [y], np.zeros(1), m)
    return H[:, 0], p


def eta(eps):
    return -np.expm1(-np.asarray(eps) ** 2 / 2)


def delta(rule, y, m, eps):
    """Definition of Delta_eps(y), and the equal form Var(M(H) | F = y)."""
    z, p = posterior(rule, y, m)
    r = 1 - eta(eps)
    M, V = rule.moments(m + r * (z - m), -np.expm1(-eps**2))
    mean = p @ M
    total = p @ (V + (M - mean) ** 2)         # Var(Y | F = y) of the mixture
    return total - p @ V, p @ (M - mean) ** 2


def coefficient(rule, y, m):
    """Var(A(H) | F = y)."""
    z, p = posterior(rule, y, m)
    A = rule.d2g(z) - (z - m) * rule.dg(z)
    return p @ (A - p @ A) ** 2


def main():
    out = {"eps": EPS.tolist()}
    c.style()
    fig, ax = c.plt.subplots(1, 3, figsize=(6.75, 2.25))
    for (rule, m, y), col, mk in zip(CASES, (c.COMPOSITE, c.INDUCED), "os"):
        D = np.array([delta(rule, y, m, e) for e in EPS])
        C = coefficient(rule, y, m)
        theory = eta(EPS) ** 2 * C
        lab = f"{rule.tex}"
        ax[0].loglog(EPS, theory, color=col, lw=1, label=f"theory, {lab}")
        ax[0].loglog(EPS, D[:, 1], mk, color=col, ms=3.2, label=f"exact, {lab}")
        ax[1].semilogx(EPS, D[:, 1] / theory, color=col, marker=mk, ms=3.2, lw=1, label=lab)
        small = EPS < 0.05
        out[rule.name] = {"m": m, "y": y, "Var_A": float(C), "exact": D[:, 1].tolist(), "theory": theory.tolist(),
                          "ratio": (D[:, 1] / theory).tolist(),
                          "slope_in_eps_below_0.05": float(np.polyfit(np.log(EPS[small]), np.log(D[small, 1]), 1)[0]),
                          "definition_minus_variance_form": float(np.abs(D[:, 0] - D[:, 1]).max()),
                          "ratio_at": {str(e): float(delta(rule, y, m, e)[1] / (eta(e) ** 2 * C)) for e in (0.05, 0.1, 0.2, 0.5, 1.0)}}
    ax[0].set(xlabel=r"distance $\varepsilon$ (lengthscales)", ylabel=r"$\Delta_\varepsilon(y)$", ylim=(1e-10, 1e5))
    ax[0].legend(loc="upper left")
    ax[1].axhline(1, color="k", lw=0.8)
    ax[1].set(xlabel=r"distance $\varepsilon$ (lengthscales)", ylabel="exact / theory", ylim=(0, None))
    ax[1].legend(loc="lower left")
    rule, m, _ = CASES[0]
    Y = np.linspace(0.005, 0.995, 200)
    ax[2].plot(Y, [coefficient(rule, y, m) for y in Y], "k", lw=1.2, label="theory")
    for e in SHOWN:
        col, mk = COLORS[e]
        ax[2].plot(Y[::10], [delta(rule, y, m, e)[1] / eta(e) ** 2 for y in Y[::10]], mk, color=col, ms=3.2,
                   label=rf"exact, $\varepsilon={e}$")
    ax[2].set(xlabel="observed value $y$", ylabel=r"$\Delta_\varepsilon(y)\,/\,\eta_\varepsilon^2$", title=rule.tex, ylim=(-0.006, 0.2))
    ax[2].legend(loc="upper left")
    for q, t in zip(ax, "ABC"):
        q.set_title(t, loc="left", fontweight="bold", fontsize=8)
    fig.tight_layout(pad=0.4, w_pad=1.2)
    c.save(fig, "exp3_local")
    (c.HERE / "results/exp3.json").write_text(json.dumps(out, indent=1))
    print(json.dumps({k: {q: r for q, r in v.items() if q not in ("exact", "theory", "ratio")}
                      for k, v in out.items() if k != "eps"}, indent=1))


if __name__ == "__main__":
    main()
