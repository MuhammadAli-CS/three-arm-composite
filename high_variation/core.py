"""Exact-prior BO on a finite pool: Composite, BlackBox-Induced, BlackBox-GP, random.

BlackBox-Induced is a weighted set of histories H with g(H) = F. Each new score splits every
history into the preimages of that score; above KMAX histories, the light ones are thinned by the
unbiased scheme of Fearnhead and Clifford (2003). For pass/fail the histories are continuous and
are drawn by Gibbs sampling from the truncated Gaussian."""
import numpy as np
from scipy.linalg import cholesky, solve_triangular
from scipy.special import ndtr, ndtri
from scipy.stats import norm, qmc

N_POOL, N_INIT, N_BO, TARGET, PASS = 400, 5, 25, 1.5, 0.3
Z = np.linspace(-5, 5, 81)
PZ = np.exp(-Z**2 / 2); PZ /= PZ.sum()
POOL = qmc.Sobol(2, scramble=True, seed=0).random(512)[:N_POOL]
_D = np.sqrt(((POOL[:, None] - POOL[None]) ** 2).sum(-1))


def kernel(L):
    if L == 0:
        return np.eye(N_POOL)
    r = np.sqrt(5) * _D / L
    return (1 + r + r**2 / 3) * np.exp(-r)


class Ripple:
    def __init__(self, w):
        self.w = w
        z = np.linspace(-8, 8, 16001)
        d = self.dg(z)
        i = np.flatnonzero(np.sign(d[1:]) != np.sign(d[:-1]))
        lo, hi = z[i], z[i + 1]
        for _ in range(60):
            mid = (lo + hi) / 2
            same = np.sign(self.dg(mid)) == np.sign(self.dg(lo))
            lo, hi = np.where(same, mid, lo), np.where(same, hi, mid)
        self.knots = np.concatenate([[-8], (lo + hi) / 2, [8]])   # g is monotone between knots

    def g(self, z):
        u = z - TARGET
        return np.exp(-u**2 / 2) * np.cos(self.w * u)

    def dg(self, z):
        u = z - TARGET
        return -np.exp(-u**2 / 2) * (u * np.cos(self.w * u) + self.w * np.sin(self.w * u))

    def d2g(self, z):
        u, w = z - TARGET, self.w
        return np.exp(-u**2 / 2) * ((u**2 - 1 - w**2) * np.cos(w * u) + 2 * w * u * np.sin(w * u))

    def roots(self, y):
        lo, hi = self.knots[:-1], self.knots[1:]
        a, b = self.g(lo) - y, self.g(hi) - y
        k = (a * b <= 0)
        lo, hi, a = lo[k], hi[k], a[k]
        for _ in range(50):
            mid = (lo + hi) / 2
            fm = self.g(mid) - y
            left = (fm * a > 0)
            lo, hi = np.where(left, mid, lo), np.where(left, hi, mid)
        return (lo + hi) / 2


def gp(K, idx):
    """W with E[h(pool) | H] = H @ W, and the shared posterior variance."""
    C = cholesky(K[np.ix_(idx, idx)] + 1e-10 * np.eye(len(idx)), lower=True)
    A = solve_triangular(C, K[idx], lower=True)
    return solve_triangular(C.T, A, lower=False), np.maximum(1 - (A**2).sum(0), 1e-12)


def smooth(fun, mu, s):
    """E[fun(mu + s Z)] elementwise."""
    return fun(mu[..., None] + s[..., None] * Z) @ PZ


MU = np.linspace(-6, 6, 601)


def mixture(fun, mus, p, s):
    """Average over histories of E[fun(mu_i(x) + s(x) Z)], by binning mu on a fine grid."""
    if len(p) <= 40:
        return p @ smooth(fun, mus, np.broadcast_to(s, mus.shape))
    dm = MU[1] - MU[0]
    t = np.clip((mus - MU[0]) / dm, 0, len(MU) - 1.001)
    i = t.astype(int); f = t - i
    n = mus.shape[1]
    off = np.arange(n) * len(MU)
    W = np.bincount((i + off).ravel(), (p[:, None] * (1 - f)).ravel(), n * len(MU)) \
        + np.bincount((i + 1 + off).ravel(), (p[:, None] * f).ravel(), n * len(MU))
    j = np.flatnonzero(W)
    x, m = np.divmod(j, len(MU))
    return np.bincount(x, W[j] * smooth(fun, MU[m], s[x]), n)


def thin(w, k, rng):
    """Fearnhead-Clifford: keep heavy histories, resample light ones to a common weight, unbiased."""
    o = np.sort(w)[::-1]
    tail = o.sum() - np.cumsum(o) + o
    r = np.arange(len(o))
    m = np.flatnonzero((r < k) & (o * (k - r) <= tail))[0]
    c = tail[m] / (k - m)
    q = np.minimum(w / c, 1)
    light = np.flatnonzero(q < 1)
    u = rng.random() + np.arange(int(np.ceil(q[light].sum())) + 1)
    pick = np.unique(np.searchsorted(np.cumsum(q[light]), u[u < q[light].sum()]))
    keep = np.concatenate([np.flatnonzero(q >= 1), light[np.minimum(pick, len(light) - 1)]]).astype(int)
    v = np.maximum(w[keep], c)
    return keep, v / v.sum()


class Histories:
    """BlackBox-Induced for Ripple."""
    def __init__(self, K, rule, rng, kmax=1000):
        self.K, self.rule, self.rng, self.kmax = K, rule, rng, kmax
        self.idx, self.H, self.p = [], np.zeros((1, 0)), np.ones(1)

    def add(self, j, y):
        r = self.rule.roots(y)
        if self.idx:
            W, v = gp(self.K, self.idx)
            mu, var = self.H @ W[:, j], v[j]
        else:
            mu, var = np.zeros(1), 1.0
        lw = np.log(self.p)[:, None] - (r - mu[:, None]) ** 2 / (2 * var) \
            - np.log(np.abs(self.rule.dg(r)) + 1e-300)
        w = np.exp(lw - lw.max()).ravel(); w /= w.sum()
        keep = np.flatnonzero(w > 1e-10)
        w = w[keep] / w[keep].sum()
        if len(keep) > self.kmax:
            k, w = thin(w, self.kmax, self.rng)
            keep = keep[k]
        i, c = np.divmod(keep, len(r))
        self.H, self.p = np.column_stack([self.H[i], r[c]]), w
        self.idx.append(j)

    def expect(self, fun):
        W, v = gp(self.K, self.idx)
        return mixture(fun, self.H @ W, self.p, np.sqrt(v))


class Signs:
    """Truncated Gaussian for a response seen only as pass (h <= c) or fail."""
    def __init__(self, K, c, rng, n=400, sweeps=30):
        self.K, self.c, self.rng, self.n, self.sweeps = K, c, rng, n, sweeps
        self.idx, self.ok, self.H = [], [], np.zeros((n, 0))

    def _draw(self, mu, s, ok):
        a = ndtr((self.c - mu) / s)
        u = self.rng.random(np.shape(mu))
        if ok:
            z = ndtri(np.maximum(u * a, 1e-300))
        else:
            z = -ndtri(np.maximum(u * ndtr((mu - self.c) / s), 1e-300))
        h = mu + s * z
        return np.minimum(h, self.c) if ok else np.maximum(h, self.c)

    def add(self, j, ok):
        if self.idx:
            W, v = gp(self.K, self.idx)
            mu, s = self.H @ W[:, j], np.sqrt(v[j])
            a = ndtr((self.c - mu) / s) if ok else ndtr((mu - self.c) / s)
            if a.sum() > 0:
                k = np.searchsorted(np.cumsum(a / a.sum()), (self.rng.random() + np.arange(self.n)) / self.n)
                k = np.minimum(k, self.n - 1)
                self.H, mu = self.H[k], mu[k]
        else:
            mu, s = np.zeros(self.n), 1.0
        self.H = np.column_stack([self.H, self._draw(mu, s, ok)])
        self.idx.append(j); self.ok.append(ok)
        P = np.linalg.inv(self.K[np.ix_(self.idx, self.idx)] + 1e-10 * np.eye(len(self.idx)))
        for _ in range(self.sweeps):
            for i in range(len(self.idx)):
                mu = self.H[:, i] - self.H @ P[:, i] / P[i, i]
                self.H[:, i] = self._draw(mu, 1 / np.sqrt(P[i, i]), self.ok[i])

    def p_pass(self):
        W, v = gp(self.K, self.idx)
        return ndtr((self.c - self.H @ W) / np.sqrt(v)).mean(0)


GP_L = np.geomspace(0.03, 3, 15)
GP_K = [kernel(L) for L in GP_L]


def gp_fit(idx, y):
    """BlackBox-GP: constant mean and variance in closed form, lengthscale by maximum likelihood."""
    n, best = len(idx), None
    if np.ptp(y) < 1e-12:
        return np.full(N_POOL, y[0]), np.full(N_POOL, 1e-6)
    for K in GP_K:
        C = cholesky(K[np.ix_(idx, idx)] + 1e-8 * np.eye(n), lower=True)
        a, b = solve_triangular(C, y, lower=True), solve_triangular(C, np.ones(n), lower=True)
        m = a @ b / (b @ b)
        s2 = ((a - m * b) ** 2).mean()
        ll = -n / 2 * np.log(s2) - np.log(np.diag(C)).sum()
        if best is None or ll > best[0]:
            best = ll, K, C, a - m * b, m, s2
    _, K, C, r, m, s2 = best
    A = solve_triangular(C, K[idx], lower=True)
    return m + r @ A, np.sqrt(s2 * np.maximum(1 - (A**2).sum(0), 1e-12))


def gp_ei(idx, y):
    mu, s = gp_fit(idx, y)
    d = (mu - y.max()) / s
    return s * (d * ndtr(d) + norm.pdf(d))


def yield_ei(K, idx, h1, best):
    """E[(Phi(h1) - best)+] at every design from h1 seen at idx."""
    if len(idx) == 0:
        mu, s = np.zeros(N_POOL), np.ones(N_POOL)
    else:
        W, v = gp(K, idx)
        mu, s = h1[idx] @ W, np.sqrt(v)
    return smooth(lambda z: np.maximum(ndtr(z) - best, 0), mu, s)


def draw(L, rng):
    K = kernel(L)
    return K, cholesky(K + 1e-10 * np.eye(N_POOL), lower=True)


def run(problem, L, seed, method, kmax=1000):
    """Best-so-far regret after the starts and after each further evaluation."""
    rng = np.random.default_rng([seed, int(L * 1000)])
    K, C = draw(L, rng)
    if problem == "gate":
        c = ndtri(PASS)
        while True:
            h1, h2 = C @ rng.standard_normal(N_POOL), C @ rng.standard_normal(N_POOL)
            if (h2 <= c).mean() >= 0.01:
                break
        f = ndtr(h1) * (h2 <= c)
    else:
        rule = Ripple(problem)
        h = C @ rng.standard_normal(N_POOL)
        f = rule.g(h)
    idx = list(rng.permutation(N_POOL)[:N_INIT])
    mrng = np.random.default_rng([seed, int(L * 1000), 7])
    state = None
    if method == "induced":
        state = Signs(K, c, mrng) if problem == "gate" else Histories(K, rule, mrng, kmax)
        for j in idx:
            state.add(j, bool(h2[j] <= c) if problem == "gate" else f[j])
    trace = [f[idx].max()]
    for _ in range(N_BO):
        best = f[idx].max()
        if method == "random":
            a = mrng.random(N_POOL)
        elif method == "gp":
            a = gp_ei(idx, f[idx])
        elif problem == "gate":
            ok = [j for j in idx if h2[j] <= c]
            if method == "composite":
                W, v = gp(K, idx)
                a = yield_ei(K, idx, h1, best) * ndtr((c - h2[idx] @ W) / np.sqrt(v))
            else:
                a = yield_ei(K, ok, h1, best) * state.p_pass()
        else:
            imp = lambda z: np.maximum(rule.g(z) - best, 0)
            if method == "composite":
                W, v = gp(K, idx)
                a = smooth(imp, h[idx] @ W, np.sqrt(v))
            else:
                a = state.expect(imp)
        a = a + 1e-13 * mrng.random(N_POOL)      # break ties at random
        a[idx] = -np.inf
        j = int(np.argmax(a))
        idx.append(j)
        if state is not None:
            state.add(j, bool(h2[j] <= c) if problem == "gate" else f[j])
        trace.append(f[idx].max())
    return (f.max() - np.array(trace)) / (f.max() - f.mean())
