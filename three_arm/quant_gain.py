"""Numerical checks for note/quantify.tex: how much does observing h help?

Gain Delta(x) = E Var(f(x)|F) - E Var(f(x)|H), H = h(x_1..n), F = g(H).
Every formula and bound in the note is compared with a simulation that does
not use it. Run: python three_arm/quant_gain.py  (about 20 seconds)
Writes note/quantify_checks.txt and note/quantify_fig.pdf / .png.
"""
from __future__ import annotations

import itertools
import math
from pathlib import Path

import numpy as np
from scipy.special import roots_hermitenorm
from scipy.stats import multivariate_normal, norm

OUT = Path(__file__).resolve().parent.parent / "note"
LINES: list[str] = []


def say(s=""):
    print(s)
    LINES.append(s)


def check(name, ok):
    say(f"  [{'ok' if ok else 'FAIL'}] {name}")
    assert ok, name


def phi2(a, b, r):
    """P(X <= a, Y <= b) for a standard bivariate normal with correlation r."""
    return float(multivariate_normal.cdf([a, b], mean=[0, 0], cov=[[1, r], [r, 1]]))


def rbf(A, B, ell):
    return np.exp(-0.5 * (np.subtract.outer(A, B) / ell) ** 2)


def krige(X, x, ell):
    """Kriging weights, posterior variance, Gram matrix (unit prior variance)."""
    K, k = rbf(X, X, ell), rbf(X, np.array([x]), ell)[:, 0]
    w = np.linalg.solve(K, k)
    return w, 1 - k @ w, K


# --- closed forms -----------------------------------------------------------
def gate_one_point(p, rho, checks=1):
    """n = 1, f = prod 1{h_i <= a_i}, equal checks, overall pass rate p.
    Returns variance explained by Composite and by BlackBox-Induced."""
    z = norm.ppf(p ** (1 / checks))
    comp = phi2(z, z, rho**2) ** checks - p**2
    ind = (phi2(z, z, rho) ** checks - p**2) ** 2 / (p * (1 - p))
    return comp, ind


def rare_ratio(p, rho):
    """Leading-order Composite/Induced explained-variance ratio as p -> 0."""
    b = -norm.ppf(p)
    C = np.sqrt(2 * np.pi) * (1 + rho**2) ** 1.5 * np.sqrt(1 - rho**2) / (1 + rho) ** 4
    return C * b * np.exp(b**2 * (1 - rho) ** 3 / (2 * (1 + rho) * (1 + rho**2)))


def gate_model_error(w, v, wh, vh, K, a):
    """E (M_hat - M)^2 for the gate when Composite assumes weights wh and variance vh."""
    def cross(d1, v1, d2, v2):
        s1, s2, c = d1 @ K @ d1 / v1, d2 @ K @ d2 / v2, d1 @ K @ d2 / np.sqrt(v1 * v2)
        t1, t2 = np.sqrt(1 + s1), np.sqrt(1 + s2)
        return phi2(a / np.sqrt(v1) / t1, a / np.sqrt(v2) / t2, c / (t1 * t2))
    return cross(w, v, w, v) - 2 * cross(w, v, wh, vh) + cross(wh, vh, wh, vh)


def power_example(m, F, mu, mup, rho, s):
    """f = h^m (m even), one observation F; prior means mu at x1, mup at x, common sd s.
    Returns p = P(h(x1) > 0 | F), M(+r), M(-r), V(+r), V(-r)."""
    r, v = F ** (1 / m), s**2 * (1 - rho**2)

    def mom(q, a):
        return sum(math.comb(q, 2 * k) * math.prod(range(1, 2 * k, 2)) * v**k * a ** (q - 2 * k)
                   for k in range(q // 2 + 1))
    a = [mup + rho * (u - mu) for u in (r, -r)]
    M = [mom(m, t) for t in a]
    V = [mom(2 * m, t) - Mi**2 for t, Mi in zip(a, M)]
    return 1 / (1 + math.exp(-2 * mu * r / s**2)), *M, *V


# --- simulations ------------------------------------------------------------
def within_group_var(vals, codes, ngroups):
    n = np.bincount(codes, minlength=ngroups).astype(float)
    s = np.bincount(codes, vals, ngroups)
    mean = np.divide(s, n, out=np.zeros(ngroups), where=n > 0)
    return mean[codes]


def gate_gain_mc(X, x, ell, a, N, rng):
    """Gain for f = 1{h <= a}: p_H is exact, E[.|F] averages over the 2^n patterns."""
    w, v, K = krige(X, x, ell)
    H = rng.standard_normal((N, len(X))) @ np.linalg.cholesky(K).T
    codes = ((H <= a) * (2 ** np.arange(len(X)))).sum(1)
    mu = H @ w
    pH = norm.cdf((a - mu) / np.sqrt(v))
    pF = within_group_var(pH, codes, 2 ** len(X))
    amb = np.mean((mu - within_group_var(mu, codes, 2 ** len(X))) ** 2)
    d2 = (pH - pF) ** 2
    return d2.mean(), d2.std() / np.sqrt(N), amb, H, pH, pF, codes


def square_gain_mc(X, x, ell, m, N, rng):
    """Gain for f = h^2, prior mean m: E[.|F] sums exactly over the 2^n signs."""
    w, v, K = krige(X, x, ell)
    Kinv = np.linalg.inv(K)
    H = m + rng.standard_normal((N, len(X))) @ np.linalg.cholesky(K).T
    S = np.array(list(itertools.product([-1, 1], repeat=len(X))))
    HS = np.abs(H)[:, None, :] * S[None]
    D = HS - m
    lw = -0.5 * np.einsum("nsi,ij,nsj->ns", D, Kinv, D)
    W = np.exp(lw - lw.max(1, keepdims=True))
    W /= W.sum(1, keepdims=True)
    mu = m + D @ w
    M = mu**2 + v
    gain = (W * M**2).sum(1) - (W * M).sum(1) ** 2
    amb = (W * mu**2).sum(1) - (W * mu).sum(1) ** 2
    return gain.mean(), gain.std() / np.sqrt(N), amb.mean(), w, v, K


def main():
    rng = np.random.default_rng(0)

    say("1. Composite's explained variance: Hermite series vs simulation (n=3)")
    X, ell = np.array([-0.8, 0.3, 1.5]), 1.0
    for x in (0.0, 0.8, 2.6):
        w, v, K = krige(X, x, ell)
        R2 = 1 - v
        H = rng.standard_normal((1_000_000, 3)) @ np.linalg.cholesky(K).T
        mu = H @ w
        # f = cos(h + 0.5): posterior mean is exp(-v/2) cos(mu + 0.5)
        M = np.exp(-v / 2) * np.cos(mu + 0.5)
        t, wt = roots_hermitenorm(80)
        wt = wt / wt.sum()
        c, he0, he1 = [], np.ones_like(t), t
        for q in range(0, 20):
            he = he0 if q == 0 else he1
            c.append((wt * np.cos(t + 0.5) * he).sum())
            if q >= 1:
                he0, he1 = he1, (t * he1 - np.sqrt(q) * he0) / np.sqrt(q + 1)
        series = sum(c[q] ** 2 * R2**q for q in range(1, 20))
        say(f"  x={x:4.1f}  R^2={R2:.3f}  series={series:.5f}  simulated={M.var():.5f}")
        check("series = simulation", abs(series - M.var()) < 2e-3)

    say("\n2. Two-sided bound  (|c1| A - R^2 s)_+^2 <= Delta <= (|c1| A + R^2 s)^2")
    worst = 0
    for a in (0.0, -1.0, -2.0):
        c1, p = -norm.pdf(a), norm.cdf(a)
        s = np.sqrt(p * (1 - p) - c1**2)
        for x in (0.8, 2.6, 3.5, 4.2):
            g, se, amb, *_ = gate_gain_mc(X, x, ell, a, 1_000_000, rng)
            R2 = 1 - krige(X, x, ell)[1]
            A = np.sqrt(amb)
            lo = max(abs(c1) * A - R2 * s, 0) ** 2
            hi = min((abs(c1) * A + R2 * s) ** 2, R2 * p * (1 - p))
            say(f"  gate p={p:.3f} x={x:3.1f} R^2={R2:.4f}  {lo:.2e} <= {g:.2e} (se {se:.0e}) <= {hi:.2e}")
            check("inside", lo - 4 * se <= g <= hi + 4 * se)
            worst = max(worst, hi / g)
    for x in (0.8, 2.6, 3.5, 4.2):
        m = 1.0
        g, se, amb, w, v, K = square_gain_mc(X, x, ell, m, 200_000, rng)
        R2, c1, s = 1 - v, 2 * m, np.sqrt(2)
        lo = max(c1 * np.sqrt(amb) - R2 * s, 0) ** 2
        hi = min((c1 * np.sqrt(amb) + R2 * s) ** 2, R2 * (c1**2 + s**2))
        say(f"  h^2, mean 1  x={x:3.1f} R^2={R2:.4f}  {lo:.2e} <= {g:.2e} (se {se:.0e}) <= {hi:.2e}")
        check("inside", lo - 4 * se <= g <= hi + 4 * se)

    say("\n3. Gate, one observation: closed form vs simulation")
    for p, rho, I in [(0.5, 0.6, 1), (0.1, 0.6, 1), (0.01, 0.8, 1), (0.1, 0.6, 3)]:
        comp, ind = gate_one_point(p, rho, I)
        z = norm.ppf(p ** (1 / I))
        h1 = rng.standard_normal((4_000_000, I))
        pH = norm.cdf((z - rho * h1) / np.sqrt(1 - rho**2)).prod(1)
        F = (h1 <= z).all(1).astype(int)
        pF = within_group_var(pH, F, 2)
        d2 = (pH - pF) ** 2
        se = d2.std() / 2000
        say(f"  p={p} rho={rho} checks={I}: formula {comp - ind:.3e}  simulated {d2.mean():.3e} (se {se:.0e})")
        check("match", abs(comp - ind - d2.mean()) < 5 * se + 1e-7)
    r = 0.6
    med = np.arcsin(r**2) / (2 * np.pi) - np.arcsin(r) ** 2 / np.pi**2
    c, i = gate_one_point(0.5, r)
    check("median gate = asin(r^2)/2pi - asin(r)^2/pi^2", abs(med - (c - i)) < 1e-6)

    say("\n4. Rare gates: explained variance, Composite / Induced (n=1)")
    say("     p      rho=0+   rho=0.3  rho=0.5  rho=0.8")
    for p in (0.5, 0.2, 0.05, 0.01, 0.002):
        row = [p * (1 - p) / norm.pdf(norm.ppf(p)) ** 2]
        for rho in (0.3, 0.5, 0.8):
            c, i = gate_one_point(p, rho)
            row.append(c / i)
        say(f"  {p:6.3f} " + " ".join(f"{q:8.2f}" for q in row))
    say("  leading-order formula / exact ratio (should tend to 1):")
    for rho in (0.5, 0.8):
        out = []
        for b in (3.0, 5.0, 8.0):  # quadrature in log space for deep tails
            t = np.linspace(0, 14, 1401)
            U, V = np.meshgrid(t, t)
            def tail(r):
                e = (U + V) / (1 + r) + (U**2 - 2 * r * U * V + V**2) / (2 * b**2 * (1 - r**2))
                I2 = np.trapezoid(np.trapezoid(np.exp(-e), t), t)
                return np.log(I2 / (2 * np.pi * np.sqrt(1 - r**2) * b**2)) - b**2 / (1 + r)
            p = norm.sf(b)
            comp = np.exp(tail(rho**2)) - p**2
            ind = (np.exp(tail(rho)) - p**2) ** 2 / (p * (1 - p))
            out.append(rare_ratio(p, rho) / (comp / ind))
        say(f"    rho={rho}: b=3,5,8 -> " + ", ".join(f"{o:.3f}" for o in out))

    say("\n5. Sum of independent GPs: (w1-w2)'(K1^-1+K2^-1)^-1(w1-w2)")
    for l1, l2, x in [(1.0, 0.5, 0.8), (1.0, 0.3, 0.0), (1.0, 1.0, 0.8)]:
        w1, v1, K1 = krige(X, x, l1)
        w2, v2, K2 = krige(X, x, l2)
        d = w1 - w2
        formula = d @ np.linalg.solve(np.linalg.inv(K1) + np.linalg.inv(K2), d)
        ks = K1 @ w1 + K2 @ w2
        direct = (2 - ks @ np.linalg.solve(K1 + K2, ks)) - (v1 + v2)
        say(f"  l=({l1},{l2}) x={x}: formula {formula:.6f}  conditioning {direct:.6f}")
        check("match", abs(formula - direct) < 1e-10)

    say("\n6. Wrong model of h: Composite with an assumed lengthscale (gate p=0.2, n=3, x=0.8, true l=1)")
    a, x = norm.ppf(0.2), 0.8
    g, se, amb, H, pH, pF, codes = gate_gain_mc(X, x, ell, a, 1_000_000, rng)
    w, v, K = krige(X, x, ell)
    say(f"  information gain Delta = {g:.4f}")
    ells = np.array([0.2, 0.3, 0.5, 0.7, 0.85, 1.0, 1.2, 1.5, 2.0, 3.0])
    err, exact, err_ind = [], [], []
    for lh in ells:
        wh, vh, Kh = krige(X, x, lh)
        ph = norm.cdf((a - H @ wh) / np.sqrt(vh))
        err.append(np.mean((ph - pH) ** 2))
        exact.append(gate_model_error(w, v, wh, vh, K, a))
        # Induced using the same wrong model
        Hh = rng.standard_normal((1_000_000, 3)) @ np.linalg.cholesky(Kh + 1e-12 * np.eye(3)).T
        ch = ((Hh <= a) * (2 ** np.arange(3))).sum(1)
        qh = norm.cdf((a - Hh @ wh) / np.sqrt(vh))
        cnt = np.bincount(ch, minlength=8)
        pat = np.divide(np.bincount(ch, qh, 8), cnt, out=np.full(8, 0.2), where=cnt > 0)
        err_ind.append(np.mean((pat[codes] - pF) ** 2))
        say(f"  assumed l={lh:4.2f}: model error {err[-1]:.4f} (formula {exact[-1]:.4f});"
            f" net vs correct Induced {g - err[-1]:+.4f}; vs Induced with same wrong l {g + err_ind[-1] - err[-1]:+.4f}")
        check("formula = simulation", abs(err[-1] - exact[-1]) < 1e-3)

    say("\n6b. A clean loss: f = h1 + h2, one observation, true correlations rho, rho; assumed rho+d, rho-d")
    rho, d = 0.6, 0.2
    h = rng.standard_normal((2, 2_000_000))
    y = rho * h + np.sqrt(1 - rho**2) * rng.standard_normal(h.shape)
    f = y.sum(0)
    lc = np.mean((f - (rho + d) * h[0] - (rho - d) * h[1]) ** 2)
    li = np.mean((f - rho * h.sum(0)) ** 2)
    say(f"  Composite loss - Induced loss = {lc - li:.4f}; formula 2 d^2 = {2 * d**2:.4f}")
    check("match", abs(lc - li - 2 * d**2) < 3e-3)

    say("\n7. One decision: recommend the best of 4 candidates (gate p=0.2)")
    C = np.array([-0.2, 0.8, 2.2, 2.8])
    wK = np.linalg.solve(K, rbf(X, C, ell))
    MH = np.stack([norm.cdf((a - H @ wK[:, j]) / np.sqrt(1 - rbf(X, C, ell)[:, j] @ wK[:, j])) for j in range(4)], 1)
    MF = np.stack([within_group_var(MH[:, j], codes, 8) for j in range(4)], 1)
    voi = MH.max(1).mean() - MF.max(1).mean()
    ub = np.sqrt(((MH - MF) ** 2).mean(0).sum())
    say(f"  pass rate of recommendation: Composite {MH.max(1).mean():.4f}, Induced {MF.max(1).mean():.4f};"
        f" difference {voi:.4f} <= bound {ub:.4f}")
    check("0 <= difference <= bound", -1e-9 <= voi <= ub)

    say("\n8. f = h^m, one observation: Var(f|F) - E[V|F] against direct sampling of f given F")
    for m, F, mu, mup, rho, sd in [(2, 1.5, 0.7, 0.7, 0.6, 1.0), (2, 1.5, 0.0, 0.8, 0.6, 1.0),
                                   (4, 2.0, 0.7, 0.7, 0.6, 1.3), (2, 1.5, 0.0, 0.0, 0.6, 1.0)]:
        p, M1, M2, V1, V2 = power_example(m, F, mu, mup, rho, sd)
        gap = p * (1 - p) * (M1 - M2) ** 2
        r, n = F ** (1 / m), 8_000_000
        # sign of h(x1) from its prior density at +-r, then f(x) = h(x)^m from the conditional
        dens = norm.pdf([r, -r], mu, sd)
        u = np.where(rng.random(n) < dens[0] / dens.sum(), r, -r)
        f = (mup + rho * (u - mu) + sd * np.sqrt(1 - rho**2) * rng.standard_normal(n)) ** m
        ev = np.mean(u > 0) * f[u > 0].var() + np.mean(u < 0) * f[u < 0].var()
        sim = f.var() - ev
        say(f"  m={m} F={F} means ({mu},{mup}): formula {gap:.4f}  simulated {sim:.4f}; R_M^2/4 = {(M1 - M2) ** 2 / 4:.4f}")
        check("match", abs(sim - gap) < 0.01 * max(1, gap))
        if m == 2:
            b = mup - rho * mu
            closed = 4 * b**2 * rho**2 * F / np.cosh(mu * np.sqrt(F) / sd**2) ** 2
            v = sd**2 * (1 - rho**2)
            check("m = 2 closed form, R_V = 4 v R_M", abs(closed - gap) < 1e-9
                  and abs(abs(V1 - V2) - 4 * v * abs(M1 - M2)) < 1e-9)
            if mu > 0:
                D = gap + (p * V1 + (1 - p) * V2) - V1
                say(f"    this data set with h(x1) > 0: realised gap {D:.4f}")
                check("negative for one data set", D < 0 and abs(D - (1 - p) * (M1 - M2) * (p * (M1 - M2) - 4 * v)) < 1e-9)

    say("\n9. Close to the data: gain / limit as rho -> 1 (one observation, constant mean mu)")
    mu, sd = 0.4, 1.0

    def gauss_mean(fn, a, v):
        t, wt = roots_hermitenorm(40)
        return (wt / wt.sum() * fn(a + np.sqrt(v) * t)).sum()
    cubic = lambda z: z**3 - z
    cases = [("h^2, F=1.5", lambda z: z**2, lambda z: 2 * z, lambda z: 2 + 0 * z, [1, 0, -1.5]),
             ("h^4, F=2", lambda z: z**4, lambda z: 4 * z**3, lambda z: 12 * z**2, [1, 0, 0, 0, -2]),
             ("h^3-h, F=0.1", cubic, lambda z: 3 * z**2 - 1, lambda z: 6 * z, [1, 0, -1, -0.1])]
    for lab, gg, g1, g2, poly in cases:
        z = np.roots(poly)
        z = z[np.abs(z.imag) < 1e-9].real
        wt = norm.pdf(z, mu, sd) / np.abs(g1(z))          # law of h(x1) given F, by change of variables
        wt = wt / wt.sum()
        var = lambda q: (wt * q**2).sum() - (wt * q).sum() ** 2
        lim = var(sd**2 * g2(z) + (mu - z) * g1(z))
        nodrift = var(sd**2 * g2(z))
        ratios = []
        for eps in (0.4, 0.2, 0.1, 0.05):
            rho = np.exp(-eps**2 / 2)
            M = np.array([gauss_mean(gg, mu + rho * (q - mu), sd**2 * (1 - rho**2)) for q in z])
            ratios.append(var(M) / (1 - rho) ** 2 / lim)
        say(f"  {lab}: eps=0.4,0.2,0.1,0.05 -> " + ", ".join(f"{q:.4f}" for q in ratios)
            + f"   (limit {lim:.4f}; without the mean of delta it would be {nodrift:.4f})")
        check("tends to 1", abs(ratios[-1] - 1) < 0.02)
    for p in (0.5, 0.1):
        out = []
        for eps in (0.2, 0.05, 0.01):
            c, i = gate_one_point(p, np.exp(-eps**2 / 2))
            out.append((c - i) / (norm.pdf(norm.ppf(p)) * (np.sqrt(2) - 1) / np.sqrt(np.pi) * eps))
        say(f"  gate p={p}: gain / linear formula at eps=0.2,0.05,0.01 -> " + ", ".join(f"{q:.4f}" for q in out))
        check("tends to 1", abs(out[-1] - 1) < 0.03)

    figure(ells, g, np.array(err), np.array(err_ind))
    (OUT / "quantify_checks.txt").write_text("\n".join(LINES) + "\n")


def figure(ells, g, err, err_ind):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False})
    fig, ax = plt.subplots(1, 3, figsize=(10.5, 3.1))
    col = ["#0b4f8a", "#3c8dc5", "#e07b39"]
    r = np.linspace(0.01, 0.995, 80)
    for p, k in zip((0.5, 0.2, 0.05), col):
        ax[0].plot(r, [np.subtract(*gate_one_point(p, q)) / (p * (1 - p)) for q in r], color=k, label=f"{p:.0%} pass")
    ax[0].set(xlabel=r"correlation $\rho$ between $h(x)$ and $h(x_1)$", ylabel=r"gain / $\mathrm{Var}\,f(x)$",
              title="Gain peaks between far and near")
    ax[0].legend(frameon=False)
    P = np.logspace(-3, np.log10(0.5), 40)
    for rho, k in zip((0.3, 0.5, 0.8), col):
        ax[1].loglog(P, [np.divide(*gate_one_point(p, rho)) for p in P], color=k, label=rf"$\rho$ = {rho}")
    ax[1].set(xlabel="pass rate p", ylabel="explained variance,\nComposite / Induced", title="Rarer passes, larger ratio")
    ax[1].set_yticks([1, 2, 4, 8], ["1", "2", "4", "8"])
    ax[1].minorticks_off()
    ax[1].legend(frameon=False)
    ax[2].axhline(0, color="0.6", lw=0.8)
    ax[2].semilogx(ells, g - err, "o-", ms=3, color=col[0], label="vs Induced, correct model")
    ax[2].semilogx(ells, g + err_ind - err, "s--", ms=3, color=col[2], label="vs Induced, same wrong model")
    ax[2].set(xlabel="assumed lengthscale (truth = 1)", ylabel="net gain", title="A wrong model of h can erase it")
    ax[2].set_xticks([0.2, 0.5, 1, 2, 3], ["0.2", "0.5", "1", "2", "3"])
    ax[2].minorticks_off()
    ax[2].legend(frameon=False, fontsize=8)
    fig.tight_layout()
    fig.savefig(OUT / "quantify_fig.pdf")
    fig.savefig(OUT / "quantify_fig.png", dpi=200)


if __name__ == "__main__":
    main()
