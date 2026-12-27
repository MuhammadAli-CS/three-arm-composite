"""Share of BlackBox-Induced's error that observing h removes close to a measured
point, for the smooth rule g(z) = z^2 and two observations (paper, Section 4).

h is a zero-mean GP with a unit squared-exponential kernel, observed at 0 and at
distance L, and the query tends to 0. Theorem (smooth rule) gives the gain as
E Var(g'(h1) E[h' | H] | F) and the error left with h as E[g'(h1)^2] Var(h' | H),
both times eps^2. Given F = (h1^2, h2^2) only the sign of h1 h2 is unknown.

    python three_arm/smooth_share.py
"""
import numpy as np


def share(L, n=200):
    r = np.exp(-L * L / 2)                       # Corr(h1, h2)
    c = np.array([0.0, L * r])                   # Cov(h'(0), (h1, h2))
    precision = np.linalg.inv([[1, r], [r, 1]])
    w = precision @ c
    x, p = np.polynomial.hermite_e.hermegauss(n)
    p = p / p.sum()
    a, z = np.meshgrid(x, x)
    b, q = r * a + np.sqrt(1 - r * r) * z, np.outer(p, p)
    sign_variance = 1 - np.tanh(precision[0, 1] * a * b) ** 2
    gain = (q * 4 * w[1] ** 2 * a**2 * b**2 * sign_variance).sum()
    return gain / (gain + 4 * (1 - w @ c))


if __name__ == "__main__":
    for L in (1, 1.5, 2, 3):
        print(f"second observation {L} lengthscales away: {share(L):.3f}")
