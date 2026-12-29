"""Composite and BlackBox-Induced averaging over a shared list of candidate priors (mean, sd, L)."""
import numpy as np
from scipy.linalg import cholesky, solve_triangular
from scipy.special import ndtr, ndtri
from core import N_BO, N_INIT, N_POOL, PASS, PZ, Z, Ripple, draw, gp, kernel, thin

LS = 0.035 * 2.0 ** np.arange(7)
MS = [(m, s) for m in (-1, -0.25, 0.5) for s in (0.6, 1.2, 2.4)]
M, S = np.array(MS).T
KS = [kernel(L) for L in LS]
CUT = 1e-3                      # priors below this posterior weight are skipped in averages
MU, SD = np.linspace(-9, 9, 901), np.geomspace(1e-3, 3, 60)


def weights(le):
    w = np.exp(le - le.max())
    w[w < CUT * w.sum()] = 0
    return w / w.sum()


class Table:
    """E[fun(mu + sd Z)] on a grid, read off by bilinear interpolation."""
    def __init__(self, fun):
        self.T = (fun(MU[:, None, None] + SD[:, None] * Z) @ PZ)

    def __call__(self, mu, sd):
        a = np.clip((mu - MU[0]) / (MU[1] - MU[0]), 0, len(MU) - 1.001); i = a.astype(int); a = a - i
        b = np.clip(np.log(sd / SD[0]) / np.log(SD[1] / SD[0]), 0, len(SD) - 1.001); j = b.astype(int); b = b - j
        T = self.T
        return (1 - a) * ((1 - b) * T[i, j] + b * T[i, j + 1]) + a * ((1 - b) * T[i + 1, j] + b * T[i + 1, j + 1])


class Seen:
    """h observed exactly at idx."""
    def __init__(self, idx, h):
        self.fits, le = [], np.zeros((7, 9))
        for l, K in enumerate(KS):
            if len(idx) == 0:
                self.fits.append((np.zeros((9, N_POOL)), np.ones(N_POOL))); continue
            C = cholesky(K[np.ix_(idx, idx)] + 1e-10 * np.eye(len(idx)), lower=True)
            u = (h[idx][:, None] - M) / S
            e = solve_triangular(C, u, lower=True)
            le[l] = -0.5 * (e**2).sum(0) - np.log(np.diag(C)).sum() - len(idx) * np.log(S)
            W, v = gp(K, idx)
            self.fits.append((u.T @ W, v))
        self.w = weights(le)

    def expect(self, table):
        return sum(self.w[l, k] * table(M[k] + S[k] * mu[k], S[k] * np.sqrt(v))
                   for l, (mu, v) in enumerate(self.fits) for k in range(9) if self.w[l, k] > 0)

    def p_pass(self, c):
        return sum(self.w[l, k] * ndtr(((c - M[k]) / S[k] - mu[k]) / np.sqrt(v))
                   for l, (mu, v) in enumerate(self.fits) for k in range(9) if self.w[l, k] > 0)


class HiddenRipple:
    """Only f = g(h) seen. One weighted set of standardized histories per candidate prior."""
    def __init__(self, rule, rng, kmax=300):
        self.rule, self.rng, self.kmax, self.idx = rule, rng, kmax, []
        self.H = [[np.zeros((1, 0)) for _ in MS] for _ in LS]
        self.p = [[np.ones(1) for _ in MS] for _ in LS]
        self.le = np.zeros((7, 9))

    def add(self, j, y):
        r = self.rule.roots(y)
        ld = np.log(np.abs(self.rule.dg(r)) + 1e-300)
        for l, K in enumerate(KS):
            W, v = gp(K, self.idx) if self.idx else (None, np.ones(N_POOL))
            for k, (m, s) in enumerate(MS):
                H, p = self.H[l][k], self.p[l][k]
                if self.le[l, k] < self.le.max() - 40:      # hopeless prior: drop for good
                    self.le[l, k] = -np.inf; continue
                mu = H @ W[:, j] if self.idx else np.zeros(1)
                t = (r - m) / s
                lw = np.log(p)[:, None] - (t - mu[:, None]) ** 2 / (2 * v[j]) - ld
                top = lw.max(); w = np.exp(lw - top).ravel(); tot = w.sum()
                self.le[l, k] += top + np.log(tot) - 0.5 * np.log(v[j]) - np.log(s)
                keep = np.flatnonzero(w > 1e-10 * tot); w = w[keep] / w[keep].sum()
                if len(keep) > self.kmax:
                    q, w = thin(w, self.kmax, self.rng); keep = keep[q]
                i, c = np.divmod(keep, len(r))
                self.H[l][k], self.p[l][k] = np.column_stack([H[i], t[c]]), w
        self.idx.append(j)

    def expect(self, table):
        w, out = weights(self.le), 0
        for l, K in enumerate(KS):
            if w[l].any():
                W, v = gp(K, self.idx)
                for k, (m, s) in enumerate(MS):
                    if w[l, k] > 0:
                        out = out + w[l, k] * (self.p[l][k] @ table(m + s * (self.H[l][k] @ W), s * np.sqrt(v)))
        return out


class HiddenSigns:
    """Only pass (h <= c) or fail seen: per lengthscale, all nine thresholds (c - m)/s together."""
    def __init__(self, c, rng, n=200, sweeps=5):
        self.t, self.rng, self.n, self.sweeps = ((c - M) / S)[:, None], rng, n, sweeps
        self.idx, self.ok, self.le = [], [], np.zeros((7, 9))
        self.H = [np.zeros((9, n, 0)) for _ in LS]

    def _draw(self, mu, s, ok):
        g = 1 if ok else -1                      # by symmetry, sample z below g (t - mu)/s
        z = g * ndtri(np.maximum(self.rng.random(mu.shape) * ndtr(g * (self.t - mu) / s), 1e-300))
        return np.minimum(mu + s * z, self.t) if ok else np.maximum(mu + s * z, self.t)

    def add(self, j, ok):
        g = 1 if ok else -1
        new = self.idx + [j]
        for l, K in enumerate(KS):
            H = self.H[l]
            if self.idx:
                W, v = gp(K, self.idx); mu, s = H @ W[:, j], np.sqrt(v[j])
            else:
                mu, s = np.zeros((9, self.n)), 1.0
            a = np.maximum(ndtr(g * (self.t - mu) / s), 1e-300)
            self.le[l] += np.log(a.mean(1))
            for k in range(9):
                q = np.searchsorted(np.cumsum(a[k] / a[k].sum()), (self.rng.random() + np.arange(self.n)) / self.n)
                q = np.minimum(q, self.n - 1); H[k], mu[k] = H[k][q], mu[k][q]
            H = np.concatenate([H, self._draw(mu, s, ok)[..., None]], -1)
            P = np.linalg.inv(K[np.ix_(new, new)] + 1e-10 * np.eye(len(new)))
            for _ in range(self.sweeps):
                for i, o in enumerate(self.ok + [ok]):
                    H[..., i] = self._draw(H[..., i] - H @ P[:, i] / P[i, i], P[i, i] ** -0.5, o)
            self.H[l] = H
        self.idx, self.ok = new, self.ok + [ok]

    def p_pass(self):
        w, out = weights(self.le), 0
        for l, K in enumerate(KS):
            if w[l].any():
                W, v = gp(K, self.idx)
                k = w[l] > 0
                out = out + w[l][k] @ ndtr((self.t[k][..., None] - self.H[l][k] @ W) / np.sqrt(v)).mean(1)
        return out


def run(problem, L, seed, method, kmax=300, n=200, sweeps=5):
    """As core.run (same functions and starts), for composite or induced with a learned prior."""
    rng = np.random.default_rng([seed, int(L * 1000)])
    _, C = draw(L, rng)
    gate = problem == "gate"
    if gate:
        c = ndtri(PASS)
        while True:
            h1, h2 = C @ rng.standard_normal(N_POOL), C @ rng.standard_normal(N_POOL)
            if (h2 <= c).mean() >= 0.01:
                break
        ok = h2 <= c
        f = ndtr(h1) * ok
    else:
        rule = Ripple(problem); h = C @ rng.standard_normal(N_POOL); f = rule.g(h)
    idx = list(rng.permutation(N_POOL)[:N_INIT])
    mrng = np.random.default_rng([seed, int(L * 1000), 13])
    state = None
    if method == "induced":
        state = HiddenSigns(c, mrng, n, sweeps) if gate else HiddenRipple(rule, mrng, kmax)
        for j in idx: state.add(j, bool(ok[j]) if gate else f[j])
    trace = [f[idx].max()]
    for _ in range(N_BO):
        best = f[idx].max()
        if gate:
            T = Table(lambda z: np.maximum(ndtr(z) - best, 0))
            if state is None:
                a = Seen(idx, h1).expect(T) * Seen(idx, h2).p_pass(c)
            else:
                a = Seen([j for j in idx if ok[j]], h1).expect(T) * state.p_pass()
        else:
            T = Table(lambda z: np.maximum(rule.g(z) - best, 0))
            a = (state or Seen(idx, h)).expect(T)
        a = a + 1e-13 * mrng.random(N_POOL); a[idx] = -np.inf
        j = int(np.argmax(a)); idx.append(j)
        if state is not None: state.add(j, bool(ok[j]) if gate else f[j])
        trace.append(f[idx].max())
    return (f.max() - np.array(trace)) / (f.max() - f.mean())
