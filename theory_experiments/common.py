"""Shared code for the three theory experiments: rules g, GP conditioning, and the
exact BlackBox-Induced posterior.

One response h with a GP prior of constant mean m, variance 1 and a squared-exponential
kernel with lengthscale 1. Both models use this same prior.

Composite conditions on H = h(X). Then h(x) is normal.
BlackBox-Induced conditions on F = g(H) only. Its posterior is a weighted mixture of
Composite posteriors, one for each history that explains F. Two ways to get the weights:
  candidates()  solves g(z) = F_i for every preimage (exact)
  scan()        never inverts g: it scans h values and keeps those with g(h) within a tiny
                tolerance of F_i (independent check, and used for Figure 1)
"""
import itertools
from pathlib import Path

import matplotlib
import numpy as np
from scipy.special import ndtr

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

HERE = Path(__file__).resolve().parent
COMPOSITE, INDUCED, THIRD, GREY = "#0072B2", "#D55E00", "#009E73", "#666666"
REACH = 8.0                       # histories further than this many prior sds are ignored


# ---------------------------------------------------------------- GP
def se(a, b):
    return np.exp(-np.subtract.outer(np.asarray(a, float), np.asarray(b, float)) ** 2 / 2)


def condition(X, x):
    """Weights w (n x len(x)) and variance v with h(x) | H ~ N(m + w^T (H - m), v)."""
    K, k = se(X, X), se(X, np.atleast_1d(x))
    w = np.linalg.solve(K, k)
    return w, np.maximum(1 - (k * w).sum(0), 0)


# ---------------------------------------------------------------- rules
class Rule:
    """g with its first two derivatives. Subclasses add preimages(y), moments(mu, v) giving
    the mean and variance of g(N(mu, v)), and below(t) giving {z : g(z) <= t} as intervals."""


class Affine(Rule):
    name, tex = "affine", r"$g(z)=2z+1$"

    def g(self, z): return 2 * z + 1
    def dg(self, z): return np.full_like(z, 2.0)
    def preimages(self, y): return np.array([(y - 1) / 2])
    def below(self, t): return [(np.full_like(t, -np.inf), (t - 1) / 2)]


class Cubic(Rule):
    name, tex = "cubic", r"$g(z)=z^3$"

    def g(self, z): return z**3
    def dg(self, z): return 3 * z**2
    def preimages(self, y): return np.array([np.cbrt(y)])
    def below(self, t): return [(np.full_like(t, -np.inf), np.cbrt(t))]


class Square(Rule):
    name, tex = "square", r"$g(z)=z^2$"

    def g(self, z): return z**2
    def dg(self, z): return 2 * z
    def preimages(self, y): return np.array([-1, 1]) * np.sqrt(y)

    def below(self, t):
        r = np.sqrt(np.maximum(t, 0))
        return [(-r, r)]


class Cosine(Rule):
    """Bounded by 1. Mean and variance have bounds that depend only on v (see ranges)."""
    name, tex = "cosine", r"$g(z)=\cos z$"

    def g(self, z): return np.cos(z)
    def dg(self, z): return -np.sin(z)

    def preimages(self, y):
        a, k = np.arccos(np.clip(y, -1, 1)), 2 * np.pi * np.arange(-3, 4)
        return np.concatenate([a + k, -a + k])

    def moments(self, mu, v):
        q = np.exp(-v)
        return np.sqrt(q) * np.cos(mu), (1 - q) / 2 * (1 - q * np.cos(2 * mu))

    def ranges(self, v):
        """a_M, b_M, a_V, b_V, valid for every data set and any number of observations."""
        q = np.exp(-v)
        return -np.sqrt(q), np.sqrt(q), (1 - q) ** 2 / 2, (1 - q**2) / 2


class Bump(Rule):
    """Bounded in (0, 1], smooth, exactly two preimages +-sqrt(-2 log y) for 0 < y < 1."""
    name, tex = "bump", r"$g(z)=e^{-z^2/2}$"

    def g(self, z): return np.exp(-z**2 / 2)
    def dg(self, z): return -z * self.g(z)
    def d2g(self, z): return (z**2 - 1) * self.g(z)
    def preimages(self, y): return np.array([-1, 1]) * np.sqrt(-2 * np.log(y))

    def moments(self, mu, v):
        M = np.exp(-mu**2 / (2 * (1 + v))) / np.sqrt(1 + v)
        return M, np.exp(-mu**2 / (1 + 2 * v)) / np.sqrt(1 + 2 * v) - M**2


class Wave(Rule):
    """Bounded by e^{-1/2}, smooth, two preimages of the same sign with different slopes."""
    name, tex = "wave", r"$g(z)=z\,e^{-z^2/2}$"

    def g(self, z): return z * np.exp(-z**2 / 2)
    def dg(self, z): return (1 - z**2) * np.exp(-z**2 / 2)
    def d2g(self, z): return (z**3 - 3 * z) * np.exp(-z**2 / 2)

    def preimages(self, y):
        from scipy.special import lambertw     # z^2 = -W(-y^2)
        s = -lambertw(-y**2, [0, -1]).real
        return np.sign(y) * np.sqrt(s)

    def moments(self, mu, v):
        M = mu * (1 + v) ** -1.5 * np.exp(-mu**2 / (2 * (1 + v)))
        E2 = np.exp(-mu**2 / (1 + 2 * v)) / np.sqrt(1 + 2 * v) * (v / (1 + 2 * v) + (mu / (1 + 2 * v)) ** 2)
        return M, E2 - M**2


# ---------------------------------------------------------------- BlackBox-Induced
def _normalize(H, logw):
    w = np.exp(logw - logw.max())
    keep = w > 1e-14
    return H[keep], w[keep] / w[keep].sum()


def candidates(rule, F, X, m):
    """Every history H with g(H) = F, and its probability given F."""
    sets = []
    for y in F:
        z = rule.preimages(y)
        sets.append(z[np.abs(z - m) <= REACH])
    H = np.array(list(itertools.product(*sets)))
    logw = -0.5 * np.einsum("ij,jk,ik->i", H - m, np.linalg.inv(se(X, X)), H - m) \
        - np.log(np.abs(rule.dg(H))).sum(1)
    return _normalize(H, logw)


def _brackets(rule, y, z, tol):
    """Cells of the grid z on which g comes within tol of y, neighbours merged."""
    a = rule.g(z)
    hit = (np.minimum(a[1:], a[:-1]) <= y + tol) & (np.maximum(a[1:], a[:-1]) >= y - tol)
    edge = np.flatnonzero(np.diff(np.concatenate([[0], hit.astype(int), [0]])))
    return [(z[i], z[j]) for i, j in zip(edge[::2], edge[1::2])]


def _refine(rule, y, lo, hi, tol, cells=400):
    """Zoom into [lo, hi] until each piece where g is within tol of y spans many cells."""
    out = []
    for a, b in _brackets(rule, y, np.linspace(lo, hi, cells + 1), tol):
        out += [(a, b)] if (b - a) > 0.1 * (hi - lo) else _refine(rule, y, a, b, tol, cells)
    return out


def scan(rule, F, X, m, tau=1e-8, nodes=41):
    """The same posterior without inverting g, for F observed with noise N(0, tau^2). tau must
    be small against F: for z^3 with h near 0, F itself is tiny and a coarse tau hides it."""
    t, c = np.polynomial.legendre.leggauss(nodes)
    zs, ls = [], []
    for y in F:
        z, l = [], []
        for lo, hi in _brackets(rule, y, m + np.linspace(-REACH, REACH, 16001), 6 * tau):
            for a, b in _refine(rule, y, lo, hi, 6 * tau):
                u = (a + b) / 2 + (b - a) / 2 * t
                z.append(u)
                l.append(np.log(c * (b - a)) - (rule.g(u) - y) ** 2 / (2 * tau**2))
        z, l = np.concatenate(z), np.concatenate(l)
        keep = l > l.max() - 25
        zs.append(z[keep])
        ls.append(l[keep])
    H = np.stack(np.meshgrid(*zs, indexing="ij"), -1).reshape(-1, len(F))
    L = sum(np.meshgrid(*ls, indexing="ij")).ravel()
    return _normalize(H, L - 0.5 * np.einsum("ij,jk,ik->i", H - m, np.linalg.inv(se(X, X)), H - m))


def project(H, p, w, m, width=1e-4):
    """Means m + w^T (H - m) and weights. Means in the same bin of this width are replaced by
    their weighted average, which changes a CDF only at order width^2."""
    mu = m + (H - m) @ w
    _, i = np.unique(np.floor(mu / width).astype(np.int64), return_inverse=True)
    q = np.bincount(i, p)
    return np.bincount(i, p * mu) / q, q


# ---------------------------------------------------------------- posterior of f(x) = g(h(x))
def cdf(rule, t, mu, v, p):
    """P(f(x) <= t) for h(x) distributed as the mixture sum_i p_i N(mu_i, v)."""
    t, s = np.atleast_1d(np.asarray(t, float)), np.sqrt(v)
    return sum((ndtr((hi[:, None] - mu) / s) - ndtr((lo[:, None] - mu) / s)) @ p for lo, hi in rule.below(t))


def quantiles(rule, levels, mu, v, p):
    z = np.linspace(mu.min() - 8 * np.sqrt(v), mu.max() + 8 * np.sqrt(v), 2001)
    levels = np.asarray(levels, float)
    lo, hi = np.full(len(levels), rule.g(z).min()), np.full(len(levels), rule.g(z).max())
    for _ in range(45):
        mid = (lo + hi) / 2
        up = cdf(rule, mid, mu, v, p) < levels
        lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
    return (lo + hi) / 2


# ---------------------------------------------------------------- figures
def style():
    plt.rcParams.update({"font.size": 7, "pdf.fonttype": 42, "font.family": "DejaVu Sans",
                         "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.6,
                         "lines.linewidth": 1.4, "legend.frameon": False, "legend.fontsize": 6.3})


def save(fig, name):
    fig.savefig(HERE / "figs" / f"{name}.pdf")
    fig.savefig(HERE / "figs" / f"{name}.png", dpi=300)
    plt.close(fig)
