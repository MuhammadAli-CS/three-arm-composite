"""Figure "Prediction gain with one observation" (paper/figs/prediction_gain.pdf).

Everything is computed from the exact formulas in the paper (gate: Proposition
"Pass/fail gates"; z^2: Example "Even powers"), no simulation. Also prints the ratio of
each gain to its limit in Theorem "Gain close to a measured point".

    python prediction_gain_fig.py
"""
from pathlib import Path

import matplotlib
import numpy as np
from scipy.integrate import quad
from scipy.stats import norm

matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parent.parent / "paper" / "figs" / "prediction_gain.pdf"
MEAN = 0.7  # constant prior mean for the smooth rule; prior variance 1, lengthscale 1


def pass_then_fail(c, r):
    """P(B1 <= c < B2) for standard normals with correlation r."""
    sd_w, sd_d = np.sqrt((1 + r) / 2), np.sqrt((1 - r) / 2)
    f = lambda u: norm.pdf(u) * (norm.cdf((c + sd_d * u) / sd_w) - norm.cdf((c - sd_d * u) / sd_w))
    return quad(f, 0, 10, epsabs=1e-15, epsrel=1e-10)[0]


def gate_variances(p, theta):
    """Variance explained by Composite and by BlackBox-Induced, one gate, one observation."""
    c = norm.ppf(p)
    comp = p - pass_then_fail(c, theta**2) - p**2
    ind = (p - pass_then_fail(c, theta) - p**2) ** 2 / (p * (1 - p))
    return comp, ind


def gate_gain(p, theta):
    comp, ind = gate_variances(p, theta)
    return comp - ind


def square_gain(theta):
    """Gain for f = h^2, averaged over the score."""
    beta = (1 - theta) * MEAN
    f = lambda z: norm.pdf(z, MEAN) * 4 * beta**2 * theta**2 * z**2 / np.cosh(MEAN * z) ** 2
    return quad(f, -12, 12, epsabs=0, epsrel=1e-10, limit=200)[0]


def main():
    plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False})
    fig, ax = plt.subplots(1, 3, figsize=(10.5, 3.1))
    blue, light, orange = "#0b4f8a", "#3c8dc5", "#e07b39"

    th = np.linspace(0.01, 0.998, 90)
    for p, k, ls in zip((0.5, 0.2, 0.05), (blue, light, orange), ("-", "--", "-.")):
        ax[0].plot(th, [gate_gain(p, t) / (p * (1 - p)) for t in th], ls, color=k, label=f"{p:.0%} pass")
    ax[0].set(xlabel=r"correlation $\theta$ of $h(x)$ with $h(x_1)$", ylabel=r"gain $\Delta(x)\,/\,\mathrm{Var}\,f(x)$",
              title="A: gate, far to near")
    ax[0].legend(frameon=False)

    eps = np.logspace(-2, 0, 25)
    theta = np.exp(-eps**2 / 2)
    p = 0.2
    gate = np.array([gate_gain(p, t) for t in theta])
    gate_lim = (np.sqrt(2) - 1) * norm.pdf(norm.ppf(p)) * eps / np.sqrt(np.pi)
    sq = np.array([square_gain(t) for t in theta])
    const = quad(lambda z: norm.pdf(z, MEAN) * 4 * MEAN**2 * z**2 / np.cosh(MEAN * z) ** 2, -12, 12)[0]
    sq_lim = const * eps**4 / 4
    print("gain / limit at eps =", eps[0], " gate:", gate[0] / gate_lim[0], " z^2:", sq[0] / sq_lim[0])
    ax[1].loglog(eps, gate, color=orange, label=r"gate, 20% pass")
    ax[1].loglog(eps, sq, color=blue, label=r"smooth, $g(z)=z^2$")
    ax[1].loglog(eps, gate_lim, "--", color="0.35", lw=0.9, label="limit")
    ax[1].loglog(eps, sq_lim, "--", color="0.35", lw=0.9)
    ax[1].set(xlabel=r"distance $\varepsilon$ to the measured point (lengthscales)", ylabel=r"gain $\Delta(x)$",
              title="B: close to the data")
    ax[1].legend(frameon=False)

    ps = np.logspace(-3, np.log10(0.5), 40)
    for t, k, ls in zip((0.3, 0.5, 0.8), (blue, light, orange), ("-", "--", "-.")):
        ax[2].loglog(ps, [np.divide(*gate_variances(q, t)) for q in ps], ls, color=k, label=rf"$\theta$ = {t}")
    ax[2].set(xlabel="pass rate $p$", ylabel="explained variance,\nComposite / Induced", title="C: rare passes")
    ax[2].set_yticks([1, 2, 4, 8], ["1", "2", "4", "8"])
    ax[2].minorticks_off()
    ax[2].legend(frameon=False)
    fig.tight_layout()
    fig.savefig(OUT)


if __name__ == "__main__":
    main()
