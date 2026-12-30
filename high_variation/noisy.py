"""BO when h is measured with noise: z = h + tau e, recorded score g(z). See PROTOCOL_NOISE.md."""
import numpy as np
from scipy.linalg import cholesky, solve_triangular
from scipy.special import ndtr, ndtri
from core import GP_K, N_BO, N_INIT, N_POOL, PASS, Ripple, draw, thin
from core import norm
from learned import KS, LS, M, MS, S, weights
from core import PZ, Z

SS = S[:3]                                   # MS runs over m, then s: k = 3 * (m index) + (s index)


class Grid:
    """E[fun(mu + sd Z)] on a grid, linear in sd^2 and cubic in mu."""
    def __init__(self, fun, mu, sd):
        self.mu, self.sd = mu, sd
        self.T = T = fun(mu[:, None, None] + sd[:, None] * Z) @ PZ
        d = np.zeros_like(T); d[1:-1] = T[2:] - 2 * T[1:-1] + T[:-2]
        self.D = d.copy(); self.D[:-1] += d[1:]

    def __call__(self, mu, sd):
        g, s = self.mu, self.sd
        a = np.clip((mu - g[0]) / (g[1] - g[0]), 0, len(g) - 1.001); i = a.astype(int); a = a - i
        j = np.clip(np.searchsorted(s, sd) - 1, 0, len(s) - 2)
        b = np.clip((sd**2 - s[j] ** 2) / (s[j + 1] ** 2 - s[j] ** 2), 0, 1)
        T, D, q = self.T, self.D, a * (1 - a) / 4
        lo = (1 - a) * T[i, j] + a * T[i + 1, j] - q * D[i, j]
        return lo + b * ((1 - a) * T[i, j + 1] + a * T[i + 1, j + 1] - q * D[i, j + 1] - lo)


class Table:
    """E[fun(mu + sd Z)] for mu (..., designs) and sd (designs). Measured designs stay in play here and have
    small sd, where a coarse grid blurs the kink of the improvement and makes them look worth repeating.
    So sd < 0.1 gets a finer grid and sd < 0.005 is computed directly."""
    CUTS = 0.005, 0.1
    def __init__(self, fun):
        lo, hi = self.CUTS
        self.fun = fun
        self.fine = Grid(fun, np.linspace(-6, 6, 2401), np.geomspace(lo, hi, 22))
        self.coarse = Grid(fun, np.linspace(-9, 9, 901), np.geomspace(hi, 3, 26))

    def __call__(self, mu, sd):
        sd = np.broadcast_to(sd, mu.shape[-1:])
        lo, hi = self.CUTS
        out = np.empty(mu.shape)
        k = sd < lo
        if k.any(): out[..., k] = self.fun(mu[..., k, None] + sd[k][:, None] * Z) @ PZ
        k = (sd >= lo) & (sd < hi)
        if k.any(): out[..., k] = self.fine(mu[..., k], sd[k])
        k = sd >= hi
        if k.any(): out[..., k] = self.coarse(mu[..., k], sd[k])
        return out


def gp(K, idx, nu):
    """W with E[h(pool) | z] = z @ W, and Var h(pool), for noise variance nu (prior variance 1)."""
    C = cholesky(K[np.ix_(idx, idx)] + (nu + 1e-10) * np.eye(len(idx)), lower=True)
    A = solve_triangular(C, K[idx], lower=True)
    return solve_triangular(C.T, A, lower=False), np.maximum(1 - (A**2).sum(0), 1e-12), C


class Seen:
    """z seen exactly."""
    def __init__(self, idx, z, tau):
        self.fits, le = {}, np.zeros((7, 9))
        for l, K in enumerate(KS):
            for a, s in enumerate(SS):
                if len(idx):
                    W, v, C = gp(K, idx, (tau / s) ** 2)
                for k in (a, a + 3, a + 6):
                    if not len(idx):
                        self.fits[l, k] = np.zeros(N_POOL), np.ones(N_POOL); continue
                    u = (z - M[k]) / s
                    e = solve_triangular(C, u, lower=True)
                    le[l, k] = -0.5 * e @ e - np.log(np.diag(C)).sum() - len(idx) * np.log(s)
                    self.fits[l, k] = u @ W, v
        self.w = weights(le)

    def mix(self, fun):
        return sum(self.w[a] * fun(a[1], mu, v) for a, (mu, v) in self.fits.items() if self.w[a] > 0)

    def expect(self, table, cols=slice(None)):
        return self.mix(lambda k, mu, v: table(M[k] + S[k] * mu[cols], S[k] * np.sqrt(v[cols])))

    def p_pass(self, c):
        return self.mix(lambda k, mu, v: ndtr(((c - M[k]) / S[k] - mu) / np.sqrt(v)))


class HiddenRipple:
    """Only g(z) seen."""
    def __init__(self, rule, rng, tau, kmax=300):
        self.rule, self.rng, self.tau, self.kmax, self.idx = rule, rng, tau, kmax, []
        self.H = {(l, k): np.zeros((1, 0)) for l in range(7) for k in range(9)}
        self.p = {a: np.ones(1) for a in self.H}
        self.le = np.zeros((7, 9))
        self.W = {}

    def add(self, j, y):
        r = self.rule.roots(y)
        ld = np.log(np.abs(self.rule.dg(r)) + 1e-300)
        for (l, k), H in self.H.items():
            if self.le[l, k] < self.le.max() - 40:
                self.le[l, k] = -np.inf; continue
            (m, s), p, nu = MS[k], self.p[l, k], (self.tau / MS[k][1]) ** 2
            mu, var = np.zeros(1), 1 + nu
            if self.idx:
                W, v = self.W[l, k % 3]; mu, var = H @ W[:, j], v[j] + nu
            t = (r - m) / s
            lw = np.log(p)[:, None] - (t - mu[:, None]) ** 2 / (2 * var) - ld
            top = lw.max(); w = np.exp(lw - top).ravel(); tot = w.sum()
            self.le[l, k] += top + np.log(tot) - 0.5 * np.log(var) - np.log(s)
            keep = np.flatnonzero(w > 1e-10 * tot); w = w[keep] / w[keep].sum()
            if len(keep) > self.kmax:
                q, w = thin(w, self.kmax, self.rng); keep = keep[q]
            i, c = np.divmod(keep, len(r))
            self.H[l, k], self.p[l, k] = np.column_stack([H[i], t[c]]), w
        self.idx.append(j)
        self.W = {(l, a): gp(K, self.idx, (self.tau / s) ** 2)[:2] for l, K in enumerate(KS) for a, s in enumerate(SS)}

    def expect(self, table, cols=slice(None)):
        w, out = weights(self.le), 0
        for (l, k), H in self.H.items():
            if w[l, k] > 0:
                (m, s), (W, v) = MS[k], self.W[l, k % 3]
                out = out + w[l, k] * (self.p[l, k] @ table(m + s * (H @ W[:, cols]), s * np.sqrt(v[cols])))
        return out


class HiddenSigns:
    """Only z <= c or not seen. Arrays run over (s index, m index, particle, observation)."""
    def __init__(self, c, rng, tau, n=200, sweeps=5):
        self.t = ((c - M) / S).reshape(3, 3).T[..., None]
        self.rng, self.n, self.sweeps = rng, n, sweeps
        self.nu = (tau / SS) ** 2
        self.idx, self.ok, self.le = [], [], np.zeros((7, 3, 3))
        self.H = [np.zeros((3, 3, n, 0)) for _ in LS]
        self.fit = None

    def _draw(self, mu, s, ok):
        g = 1 if ok else -1
        z = g * ndtri(np.maximum(self.rng.random(mu.shape) * ndtr(g * (self.t - mu) / s), 1e-300))
        return np.minimum(mu + s * z, self.t) if ok else np.maximum(mu + s * z, self.t)

    def add(self, j, ok):
        g, new, fit = (1 if ok else -1), self.idx + [j], []
        for l, K in enumerate(KS):
            H = self.H[l]
            if self.idx:
                W, v = self.fit[l]
                mu, s = np.einsum("amni,ai->amn", H, W[:, :, j]), np.sqrt(v[:, j] + self.nu)[:, None, None]
            else:
                mu, s = np.zeros((3, 3, self.n)), np.sqrt(1 + self.nu)[:, None, None]
            a = np.maximum(ndtr(g * (self.t - mu) / s), 1e-300)
            self.le[l] += np.log(a.mean(-1))
            cum = np.cumsum(a / a.sum(-1, keepdims=True), -1)
            u = (self.rng.random() + np.arange(self.n)) / self.n
            for x in range(3):
                for y in range(3):
                    q = np.minimum(np.searchsorted(cum[x, y], u), self.n - 1)
                    H[x, y], mu[x, y] = H[x, y][q], mu[x, y][q]
            H = np.concatenate([H, self._draw(mu, s, ok)[..., None]], -1)
            P = np.linalg.inv(K[np.ix_(new, new)] + (self.nu[:, None, None] + 1e-10) * np.eye(len(new)))
            for _ in range(self.sweeps):
                for i, o in enumerate(self.ok + [ok]):
                    d = P[:, i, i][:, None, None]
                    H[..., i] = self._draw(H[..., i] - (H.reshape(3, -1, len(new)) @ P[:, :, i, None]).reshape(3, 3, -1) / d, d ** -0.5, o)
            self.H[l] = H
            f = [gp(K, new, nu) for nu in self.nu]
            fit.append((np.array([x[0] for x in f]), np.array([x[1] for x in f])))
        self.idx, self.ok, self.fit = new, self.ok + [ok], fit

    def p_pass(self, c=None):
        w, out = weights(self.le), 0
        for l in range(7):
            for x, y in zip(*np.nonzero(w[l])):
                W, v = self.fit[l]
                out = out + w[l, x, y] * ndtr((self.t[x, y] - self.H[l][x, y] @ W[x]) / np.sqrt(v[x])).mean(0)
        return out


def gp_fit(idx, y):
    """BlackBox-GP with its noise level also fitted: posterior mean and noiseless sd."""
    n, best = len(idx), None
    if np.ptp(y) < 1e-12:
        return np.full(N_POOL, y[0]), np.full(N_POOL, 1e-3)
    for K in GP_K:
        Kn = K[np.ix_(idx, idx)]
        for nu in (1e-6, 0.01, 0.03, 0.1, 0.3, 1, 3):
            C = cholesky(Kn + (nu + 1e-8) * np.eye(n), lower=True)
            a, b = solve_triangular(C, np.column_stack([y, np.ones(n)]), lower=True).T
            m = a @ b / (b @ b); s2 = ((a - m * b) ** 2).mean()
            ll = -n / 2 * np.log(s2) - np.log(np.diag(C)).sum()
            if best is None or ll > best[0]: best = ll, K, C, a - m * b, m, s2
    _, K, C, r, m, s2 = best
    A = solve_triangular(C, K[idx], lower=True)
    return m + r @ A, np.sqrt(s2 * np.maximum(1 - (A**2).sum(0), 1e-12))


def run(problem, L, tau, seed, method, kmax=300, n=200, sweeps=5):
    """True regret of the named design after the starts and after each further evaluation."""
    rng = np.random.default_rng([seed, int(L * 1000)])
    _, C = draw(L, rng)
    gate = problem == "gate"
    if gate:
        c = ndtri(PASS)
        while True:
            h = C @ rng.standard_normal(N_POOL), C @ rng.standard_normal(N_POOL)
            if (h[1] <= c).mean() >= 0.01: break
        score = lambda a, b: ndtr(a) * (b <= c)
        g1 = ndtr
    else:
        rule = Ripple(problem); h = (C @ rng.standard_normal(N_POOL), np.zeros(N_POOL))
        score = lambda a, b: rule.g(a)
        g1 = rule.g
    f = score(*h)
    first = list(rng.permutation(N_POOL)[:N_INIT])
    eps = np.random.default_rng([seed, int(L * 1000), 17]).standard_normal((2, N_POOL, N_INIT + N_BO))
    mrng = np.random.default_rng([seed, int(L * 1000), 19])
    state = None
    if method == "induced":
        state = HiddenSigns(c, mrng, tau, n, sweeps) if gate else HiddenRipple(rule, mrng, tau, kmax)
    mean_table = Table(g1)
    idx, z, y = [], [], []

    def measure(j):
        r = idx.count(j)
        a, b = h[0][j] + tau * eps[0, j, r], h[1][j] + tau * eps[1, j, r]
        idx.append(j); z.append((a, b)); y.append(score(a, b))
        if state is not None: state.add(j, bool(b <= c) if gate else y[-1])

    for j in first: measure(j)
    trace = []
    for step in range(N_BO + 1):
        Y, Zs = np.array(y), np.array(z)
        ev = np.unique(idx)
        if method == "random":
            trace.append(f[idx[int(np.argmax(Y))]])
            a = mrng.random(N_POOL); a[ev] = -1
        elif method == "gp":
            mu, s = gp_fit(idx, Y); T = mu[ev].max(); trace.append(f[ev[np.argmax(mu[ev])]])
            d = (mu - T) / s; a = s * (d * ndtr(d) + norm.pdf(d))
        else:
            if gate:
                if state is None:
                    q1, pp = Seen(idx, Zs[:, 0], tau), Seen(idx, Zs[:, 1], tau).p_pass(c)
                else:
                    k = Zs[:, 1] <= c
                    q1, pp = Seen(list(np.array(idx)[k]), Zs[k, 0], tau), state.p_pass()
            else:
                q1, pp = state or Seen(idx, Zs[:, 0], tau), np.ones(N_POOL)
            post = q1.expect(mean_table, ev) * pp[ev]
            T = post.max(); trace.append(f[ev[np.argmax(post)]])
            if step < N_BO:
                a = q1.expect(Table(lambda x: np.maximum(g1(x) - T, 0))) * pp
        if step < N_BO:
            measure(int(np.argmax(a + 1e-13 * mrng.random(N_POOL))))
    return (f.max() - np.array(trace)) / (f.max() - f.mean())
