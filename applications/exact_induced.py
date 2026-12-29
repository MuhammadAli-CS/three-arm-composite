"""BlackBox-Induced with the score observed exactly.

induced_bo.InducedSampler gives the score a Gaussian noise of 1e-2 of its standard
deviation and explores h(X) by MCMC.  Here y = g(h) holds exactly.  For each rule g, a
row of h can be drawn from its Gaussian conditional given the other rows AND its own
score, together with the probability of that score.  Adding one design point at a time
then gives a particle sampler of p(h(X) | y), refreshed by MCMC (ExactSampler).

Row rules, with m, s the conditional mean and sd of the row in units of h:
    Box      score = c * h[value] inside a box of checks, 0 outside
    Coating  two nested grades with different prices
    Heat     two disjoint grades, score affine in the energy
    Warehouse at most one of twenty delays above the limit
    Target   negative squared distance to a target in two outputs (a circle)
    Max      negative maximum
    Affine   negative sum, or its exponential
    Yield    rate times logistic pass probabilities (importance sampled)
"""
from __future__ import annotations

import math

import numpy as np
from scipy.linalg import cho_solve, solve_triangular
from scipy.special import expit, log_expit, log_ndtr, logsumexp, ndtri_exp

INF = np.inf
LOG2PI = math.log(2 * math.pi)


def lognorm(x, m, s):
    return -0.5 * ((x - m) / s) ** 2 - np.log(s) - 0.5 * LOG2PI


def _log1mexp(x):
    """log(1 - exp(x)) for x <= 0."""
    x = np.minimum(x, 0.0)
    with np.errstate(divide="ignore"):
        return np.where(x > -0.693, np.log(-np.expm1(x)), np.log1p(-np.exp(x)))


def _flip(a, b):
    f = a > 0                                   # work in the left tail
    return f, np.where(f, -b, a), np.where(f, -a, b)


def logp_interval(m, s, lo, hi):
    """log P(lo < N(m, s^2) < hi), accurate in the tails."""
    _, a, b = _flip((lo - m) / s, (hi - m) / s)
    lb = log_ndtr(b)
    with np.errstate(invalid="ignore"):
        d = np.where(np.isneginf(lb), -INF, log_ndtr(a) - lb)
    return lb + _log1mexp(d)


def draw_interval(m, s, lo, hi, rng):
    """N(m, s^2) truncated to (lo, hi)."""
    a0, b0 = (lo - m) / s, (hi - m) / s
    f, a, b = _flip(a0, b0)
    la, lb = log_ndtr(a), log_ndtr(b)
    u = rng.random(np.shape(a))
    with np.errstate(divide="ignore", invalid="ignore"):
        lc = np.logaddexp(la + np.log1p(-u), lb + np.log(u))
        z = ndtri_exp(np.minimum(lc, 0.0))
    z = np.clip(np.where(np.isfinite(z), z, 0.5 * (np.maximum(a, -40) + np.minimum(b, 40))), a, b)
    return np.clip(m + s * np.where(f, -z, z), lo, hi)


def pick(logw, rng):
    """One column per row, with probability proportional to exp(logw)."""
    g = logw + rng.gumbel(size=logw.shape)
    return g.argmax(1)


class Row:
    """draw(y, m, s, rng, cur) -> (h, logw): m, s are (P, k); logw = log density of y."""
    exact = True


# ---------------------------------------------------------------- boxes
def _in_box(m, s, lo, hi, rng):
    return draw_interval(m, s, lo, hi, rng), logp_interval(m, s, lo, hi).sum(1)


def _box_minus(m, s, blo, bhi, alo, ahi, rng):
    """N(m, s^2) restricted to box B but not box A, with A inside B, split by the first
    coordinate that leaves A."""
    P, k = m.shape
    pa, pb = logp_interval(m, s, alo, ahi), logp_interval(m, s, blo, bhi)
    left, right = logp_interval(m, s, blo, np.broadcast_to(alo, m.shape)), logp_interval(m, s, np.broadcast_to(ahi, m.shape), bhi)
    left = np.where(alo > blo, left, -INF)
    right = np.where(bhi > ahi, right, -INF)
    cum_a = np.concatenate([np.zeros((P, 1)), np.cumsum(pa, 1)[:, :-1]], 1)
    cum_b = np.concatenate([np.cumsum(pb[:, ::-1], 1)[:, ::-1][:, 1:], np.zeros((P, 1))], 1)
    lw = np.concatenate([cum_a + left + cum_b, cum_a + right + cum_b], 1)
    c = pick(lw, rng)
    j, side = c % k, c // k
    lo, hi = np.broadcast_to(blo, m.shape).copy(), np.broadcast_to(bhi, m.shape).copy()
    cols = np.arange(k)[None]
    before = cols < j[:, None]
    lo, hi = np.where(before, alo, lo), np.where(before, ahi, hi)
    r = np.arange(P)
    al, ah = np.broadcast_to(alo, m.shape)[r, j], np.broadcast_to(ahi, m.shape)[r, j]
    hi[r, j] = np.where(side == 0, al, hi[r, j])
    lo[r, j] = np.where(side == 1, ah, lo[r, j])
    return draw_interval(m, s, lo, hi, rng), logsumexp(lw, axis=1)


class Box(Row):
    def __init__(self, k, checks, value=0):
        self.v, self.c = value, sorted(checks)
        self.lo = np.array([checks[j][0] for j in self.c], float)
        self.hi = np.array([checks[j][1] for j in self.c], float)

    def draw(self, y, m, s, rng, cur=None):
        h = m + s * rng.standard_normal(m.shape)
        mc, sc = m[:, self.c], s[:, self.c]
        if y != 0:
            h[:, self.c], lw = _in_box(mc, sc, self.lo, self.hi, rng)
            h[:, self.v] = y
            return h, lw + lognorm(y, m[:, self.v], s[:, self.v])
        full = np.full(len(self.c), INF)
        h[:, self.c], lw = _box_minus(mc, sc, -full, full, self.lo, self.hi, rng)
        return h, lw


class Coating(Row):
    c = [1, 2, 3]
    PLO, PHI = np.array([18, 1.25, -INF]), np.array([22, INF, 0.045])
    SLO, SHI = np.array([12, 1.08, -INF]), np.array([30, INF, 0.12])

    def draw(self, y, m, s, rng, cur=None):
        h = m + s * rng.standard_normal(m.shape)
        mc, sc = m[:, self.c], s[:, self.c]
        if y == 0:
            full = np.full(3, INF)
            h[:, self.c], lw = _box_minus(mc, sc, -full, full, self.SLO, self.SHI, rng)
            return h, lw
        hp, wp = _in_box(mc, sc, self.PLO, self.PHI, rng)
        hs, ws = _box_minus(mc, sc, self.SLO, self.SHI, self.PLO, self.PHI, rng)
        lw = np.column_stack([w + lognorm(y / a, m[:, 0], s[:, 0]) - math.log(a) for w, a in ((wp, 0.72), (ws, 0.55))])
        c = pick(lw, rng)
        h[:, self.c] = np.where(c[:, None] == 0, hp, hs)
        h[:, 0] = np.where(c == 0, y / 0.72, y / 0.55)
        return h, logsumexp(lw, axis=1)


class Heat(Row):
    #        hardness, impact, runout;   score = top - 0.13 * energy
    GRADES = ((348, 357.5, 47, 0.14, 1.35), (363, 378, 40, 0.13, 1.65))

    def draw(self, y, m, s, rng, cur=None):
        h = m + s * rng.standard_normal(m.shape)
        mc, sc = m[:, :3], s[:, :3]
        opts, lws, en = [], [], []
        for a, b, imp, run, top in self.GRADES:
            lo, hi = np.array([a, imp, -INF]), np.array([b, INF, run])
            if y != 0:
                o, w = _in_box(mc, sc, lo, hi, rng)
                e = (top - y) / 0.13
                opts.append(o), en.append(e)
                lws.append(w + lognorm(e, m[:, 3], s[:, 3]) - math.log(0.13))
            else:                       # hardness of this grade, another check failed
                o, w = _box_minus(mc[:, 1:], sc[:, 1:], np.full(2, -INF), np.full(2, INF), lo[1:], hi[1:], rng)
                hd = draw_interval(mc[:, 0], sc[:, 0], a, b, rng)
                opts.append(np.column_stack([hd, o]))
                lws.append(w + logp_interval(mc[:, 0], sc[:, 0], a, b))
        if y == 0:                      # hardness of neither grade
            for a, b in ((-INF, 348), (357.5, 363), (378, INF)):
                hd = draw_interval(mc[:, 0], sc[:, 0], a, b, rng)
                opts.append(np.column_stack([hd, h[:, 1:3]]))
                lws.append(logp_interval(mc[:, 0], sc[:, 0], a, b))
        lw = np.column_stack(lws)
        c = pick(lw, rng)
        h[:, :3] = np.stack(opts)[c, np.arange(len(m))]
        if y != 0:
            h[:, 3] = np.array(en)[c]
        return h, logsumexp(lw, axis=1)


class Warehouse(Row):
    LIMIT = 28.0

    def draw(self, y, m, s, rng, cur=None):
        P, k = len(m), m.shape[1] - 1
        md, sd = m[:, 1:], s[:, 1:]
        below = logp_interval(md, sd, -INF, self.LIMIT)
        above = logp_interval(md, sd, self.LIMIT, INF)
        # tail[j][c]: log P(final count acceptable | c late so far, delays j.. to come)
        tail = np.full((k + 1, 3, P), -INF)
        for c in ((0, 1) if y != 0 else (2,)):
            tail[k, c] = 0.0
        for j in range(k - 1, -1, -1):
            for c in range(3):
                tail[j, c] = np.logaddexp(below[:, j] + tail[j + 1, c], above[:, j] + tail[j + 1, min(c + 1, 2)])
        late, count, r = np.zeros((P, k), bool), np.zeros(P, int), np.arange(P)
        for j in range(k):
            la = above[:, j] + tail[j + 1, np.minimum(count + 1, 2), r]
            late[:, j] = np.log(rng.random(P)) < la - tail[j, count, r]
            count = np.minimum(count + late[:, j], 2)
        h = m + s * rng.standard_normal(m.shape)
        h[:, 1:] = draw_interval(md, sd, np.where(late, self.LIMIT, -INF), np.where(late, INF, self.LIMIT), rng)
        lw = tail[0, 0].copy()
        if y != 0:
            h[:, 0] = y
            lw += lognorm(y, m[:, 0], s[:, 0])
        return h, lw


# ---------------------------------------------------------------- ungated
class Target(Row):
    """(h1, h3) lies on an ellipse; the angle has density proportional to the Gaussian
    there, the Jacobian being constant.  Angles come from a grid centred on the most
    likely angle and refined around it, with linear interpolation inside cells."""
    IDX, T, S = (1, 3), (20.0, 0.03), (1.0, 0.005)

    def draw(self, y, m, s, rng, cur=None, G=180):
        P = len(m)
        rho = math.sqrt(max(-y, 0.0))
        a, b = [((m[:, j] - t) / c, s[:, j] / c) for j, t, c in zip(self.IDX, self.T, self.S)]
        ld = lambda th: (lognorm(rho * np.cos(th), a[0][:, None], a[1][:, None])
                         + lognorm(rho * np.sin(th), b[0][:, None], b[1][:, None]))
        coarse = np.linspace(-math.pi, math.pi, G, endpoint=False)[None].repeat(P, 0)
        l0 = ld(coarse)
        # up to two modes; put fine cells around both, at the local width
        first = coarse[np.arange(P), l0.argmax(1)]
        far = np.abs(np.angle(np.exp(1j * (coarse - first[:, None])))) > 0.3
        second = coarse[np.arange(P), np.where(far, l0, -INF).argmax(1)]
        width = np.minimum(a[1], b[1]) / max(rho, 1e-12)
        off = np.concatenate([-np.geomspace(60, 0.03, 40), [0.0], np.geomspace(0.03, 60, 40)])
        th = [coarse]
        for c0 in (first, second):
            c1 = c0
            for r in (2 * math.pi / G, 0.2 * math.pi / G, 0.02 * math.pi / G):     # polish the mode
                loc = c1[:, None] + np.linspace(-r, r, 21)
                c1 = loc[np.arange(P), ld(loc).argmax(1)]
            th.append(np.angle(np.exp(1j * (c1[:, None] + np.minimum(width, 0.05)[:, None] * off))))
        th = np.sort(np.concatenate(th, 1), 1)
        th = np.concatenate([th, th[:, :1] + 2 * math.pi], 1)
        l = ld(th)
        top = l.max(1, keepdims=True)
        d = np.exp(l - top)
        cell = 0.5 * (d[:, 1:] + d[:, :-1]) * np.diff(th, axis=1)
        cum = cell.cumsum(1)
        u = rng.random(P) * cum[:, -1]
        c = np.minimum((cum < u[:, None]).sum(1), cell.shape[1] - 1)
        r = np.arange(P)
        rest = (u - (cum[r, c] - cell[r, c])) / np.maximum(cell[r, c], 1e-300)
        d0, d1 = d[r, c], d[r, c + 1]
        with np.errstate(divide="ignore", invalid="ignore"):         # inverse CDF of a linear density
            t = np.where(np.abs(d1 - d0) < 1e-9 * (d0 + d1), rest,
                         (np.sqrt(d0 ** 2 + rest * (d1 ** 2 - d0 ** 2)) - d0) / (d1 - d0))
        ang = th[r, c] + np.clip(np.nan_to_num(t), 0, 1) * (th[r, c + 1] - th[r, c])
        h = m + s * rng.standard_normal(m.shape)
        h[:, 1] = self.T[0] + self.S[0] * rho * np.cos(ang)
        h[:, 3] = self.T[1] + self.S[1] * rho * np.sin(ang)
        return h, top[:, 0] + np.log(cum[:, -1])


class Max(Row):
    def draw(self, y, m, s, rng, cur=None):
        t, k = -y, m.shape[1]
        below = logp_interval(m, s, -INF, t)
        lw = lognorm(t, m, s) + below.sum(1, keepdims=True) - below
        j = pick(lw, rng)
        h = draw_interval(m, s, np.full(m.shape, -INF), np.full(m.shape, t), rng)
        h[np.arange(len(m)), j] = t
        return h, logsumexp(lw, axis=1)


class Affine(Row):
    def __init__(self, exponential=False):
        self.exp = exponential

    def draw(self, y, m, s, rng, cur=None):
        t = -math.log(y) if self.exp else -y                # the sum of the outputs
        v = s * s
        tot = v.sum(1)
        h = m + s * rng.standard_normal(m.shape)
        h += v / tot[:, None] * (t - h.sum(1))[:, None]
        return h, lognorm(t, m.sum(1), np.sqrt(tot))


class Yield(Row):
    """y = rate * prod_i sigmoid(u_i).  Candidates solve for one output given Gaussian
    draws of the others; pooling the five choices with the balance heuristic gives each
    the weight 1 / sum_l |dg/dh_l| / N(h_l; m_l, s_l) up to a constant."""
    exact = False
    LIM, SC = np.array([95, 0.99, 440, 0.55]), np.array([3.0, -0.004, 15.0, 0.03])

    def __init__(self, M=60):
        self.M = M

    def _logp(self, h):
        return log_expit((self.LIM - h[..., 1:]) / self.SC)

    def _logw(self, y, h, m, s):
        lp = self._logp(h)
        with np.errstate(divide="ignore"):
            lj = np.concatenate([lp.sum(-1, keepdims=True),
                                 math.log(y) + np.log1p(-np.exp(np.minimum(lp, -1e-300))) - np.log(np.abs(self.SC))], -1)
        return -logsumexp(lj - lognorm(h, m, s), axis=-1) + math.log(5)

    def draw(self, y, m, s, rng, cur=None):
        P, k = m.shape
        m3, s3 = m[:, None], s[:, None]
        h = m3 + s3 * rng.standard_normal((P, 5 * self.M, k))
        for l in range(5):
            b = slice(l * self.M, (l + 1) * self.M)
            sub = h[:, b]
            lp = self._logp(sub)
            if l == 0:
                h[:, b, 0] = np.exp(np.minimum(math.log(y) - lp.sum(-1), 700))
            else:
                with np.errstate(divide="ignore", invalid="ignore"):
                    want = math.log(y) - np.log(sub[..., 0]) - lp.sum(-1) + lp[..., l - 1]
                ok = want < 0                               # NaN if the rate is negative
                want = np.where(ok, want, -1.0)
                u = want - _log1mexp(want)                  # logit of exp(want)
                h[:, b, l] = np.where(ok, self.LIM[l - 1] - self.SC[l - 1] * u, INF)
        bad = ~np.isfinite(h).all(-1)
        lw = np.where(bad, -INF, self._logw(y, np.where(bad[..., None], m3, h), m3, s3))
        if cur is not None:                                 # conditional importance sampling keeps the
            slot = rng.integers(0, 5 * self.M, P)           # current row as one candidate of its stratum
            h[np.arange(P), slot] = cur
            lw[np.arange(P), slot] = self._logw(y, cur, m, s)
        lw = np.nan_to_num(lw, nan=-INF)
        c = pick(lw, rng)
        return h[np.arange(P), c], logsumexp(lw, axis=1) - math.log(5 * self.M)


def _shampoo(e, f, lo, hi):
    return Box(4, {1: (-INF, e), 2: (-INF, f), 3: (lo, hi)})


_MED = _shampoo(0.68, 0.075, 3.0, 15.0)
RULES = {
    "shampoo": _MED, "shampoo/feasible-start": _MED, "shampoo/all-rejected-start": _MED,
    "shampoo/loose": _shampoo(0.83, 0.13, 2.5, 18.0), "shampoo/tight": _shampoo(0.58, 0.035, 4.0, 12.0),
    "injection_molding": Box(5, {1: (-INF, 95), 2: (0.99, INF), 3: (-INF, 440), 4: (-INF, 0.55)}),
    "injection_molding/yield": Yield(),
    "barrier_coating": Coating(), "barrier_coating/target": Target(), "heat_treatment": Heat(),
    "dryer_energy": Affine(), "dryer_energy/nonseparable": Affine(),
    "dryer_energy/separable-exponential": Affine(True),
    "wastewater": Box(10, {1 + 3 * a + b: (-INF, c) for a in range(3) for b, c in enumerate((5.2, 1.20, 24))}),
    "electronics_cooling": Box(5, {1: (-INF, 82), 2: (-INF, 82), 3: (-INF, 82), 4: (-INF, 5.2)}),
    "electronics_cooling/ungated": Max(), "warehouse_dispatch": Warehouse(),
    "microgrid_dispatch": Box(4, {1: (-INF, 30), 2: (-INF, 70), 3: (160, INF)}),
    "irrigation": Box(6, {1: (0.188, INF), 2: (0.194, INF), 3: (-INF, 0.38), 4: (-INF, 0.38), 5: (-INF, 6)}),
}


# ---------------------------------------------------------------- particles
def pinned(rule, H, y):
    """(n, k) or (P, n, k) mask of the entries that the score fixes exactly; None if the
    rule ties several outputs together in one equation."""
    P, n, k = H.shape
    if isinstance(rule, Max):
        return H == -np.asarray(y)[None, :, None]
    col = {Box: getattr(rule, "v", 0), Coating: 0, Heat: 3, Warehouse: 0}.get(type(rule))
    if col is None:
        return None
    mask = np.zeros((n, k), bool)
    mask[:, col] = y != 0
    return mask


def systematic(w, n, rng):
    return np.minimum(np.searchsorted(np.cumsum(w), (np.arange(n) + rng.random()) / n), len(w) - 1)


class ExactSampler:
    """Particles of z(X) given y = g(h) exactly, under induced_bo.Prior.

    Kept between evaluations.  A new evaluation adds one row, drawn given its score and
    weighted by the probability of that score; the particles are resampled when the
    weights are uneven, then moved by MCMC that leaves the posterior unchanged:
    elliptical slice sampling of one output at all points, with hard constraints, and
    Gibbs updates of one point at all outputs."""

    def __init__(self, problem, rule, prior, rng, particles=256, slices=15, gibbs=2):
        self.problem, self.rule, self.prior, self.rng = problem, rule, prior, rng
        self.P, self.slices, self.gibbs = particles, slices, gibbs
        self.Z, self.logZ, self.stats = np.zeros((particles, 0, prior.k)), 0.0, []

    def _add(self, y, Ls):
        i, k, mu, sd = self.Z.shape[1], self.prior.k, self.prior.mu, self.prior.sd
        mz, sz = np.empty((self.P, k)), np.empty(k)
        for j, L in enumerate(Ls):
            mz[:, j] = solve_triangular(L[:i, :i], self.Z[:, :, j].T, lower=True).T @ L[i, :i] if i else 0.0
            sz[j] = L[i, i]
        h, lw = self.rule.draw(y, mu + sd * mz, np.broadcast_to(sd * sz, (self.P, k)), self.rng)
        top = logsumexp(lw)
        if not np.isfinite(top):
            raise RuntimeError("every particle died")
        w = np.exp(lw - top)
        self.Z = np.concatenate([self.Z, ((h - mu) / sd)[:, None]], 1)
        self.logZ += top - math.log(self.P)
        self.Z = self.Z[systematic(w, self.P, self.rng)]
        return 1 / (w @ w) / self.P

    def _slice(self, y, Ks, Ls):
        """One elliptical slice update per output.  Entries fixed by the score stay put:
        the ellipse is drawn from the prior conditioned on them."""
        P, n, k = self.Z.shape
        for j in self.rng.permutation(k):
            H = self.prior.to_h(self.Z)
            F = pinned(self.rule, H, y)[..., j]
            z = self.Z[:, :, j]
            nu = self.rng.standard_normal((P, n)) @ Ls[j].T
            if F.any():
                if F.ndim == 1:
                    W = np.linalg.solve(Ks[j][np.ix_(F, F)], Ks[j][F])
                    c, nu = z[:, F] @ W, nu - nu[:, F] @ W
                    c[:, F], nu[:, F] = z[:, F], 0.0
                else:
                    M = np.where(F[:, :, None] & F[:, None, :], Ks[j], np.eye(n))
                    both = np.linalg.solve(M, np.stack([z * F, nu * F], -1))
                    c, nu = np.einsum("nm,pm->pn", Ks[j], both[..., 0]), nu - np.einsum("nm,pm->pn", Ks[j], both[..., 1])
                    c, nu = np.where(F, z, c), np.where(F, 0.0, nu)
            else:
                c = np.zeros_like(z)
            R = z - c
            th = self.rng.random(P) * 2 * math.pi
            lo, hi = th - 2 * math.pi, th.copy()
            todo = np.arange(P)
            for _ in range(60):
                t = th[todo, None]
                prop = c[todo] + R[todo] * np.cos(t) + nu[todo] * np.sin(t)
                trial = H[todo]
                keep = np.broadcast_to(F, (P, n))[todo]             # keep fixed values bit for bit
                trial[:, :, j] = np.where(keep, trial[:, :, j], self.prior.mu[j] + self.prior.sd[j] * prop)
                ok = (np.abs(self.problem.score(trial) - y) <= 1e-9 * (1 + np.abs(y))).all(1)
                self.Z[todo[ok], :, j] = np.where(keep[ok], self.Z[todo[ok], :, j], prop[ok])
                todo = todo[~ok]
                if not len(todo):
                    break
                neg = th[todo] < 0
                lo[todo], hi[todo] = np.where(neg, th[todo], lo[todo]), np.where(neg, hi[todo], th[todo])
                th[todo] = lo[todo] + (hi[todo] - lo[todo]) * self.rng.random(len(todo))

    def _gibbs(self, y, Qs):
        P, n, k = self.Z.shape
        mu, sd = self.prior.mu, self.prior.sd
        for i in self.rng.permutation(n):
            q = np.array([Q[i, i] for Q in Qs])
            mz = np.column_stack([self.Z[:, i, j] - self.Z[:, :, j] @ Qs[j][i] / q[j] for j in range(k)])
            h, _ = self.rule.draw(float(y[i]), mu + sd * mz, np.broadcast_to(sd / np.sqrt(q), (P, k)), self.rng,
                                  cur=mu + sd * self.Z[:, i])
            self.Z[:, i] = (h - mu) / sd

    def move(self, y, Ls, slices, gibbs):
        n = len(y)
        Ks, Qs = [L @ L.T for L in Ls], [cho_solve((L, True), np.eye(n)) for L in Ls]
        if isinstance(self.rule, Affine) or pinned(self.rule, self.prior.to_h(self.Z), y) is None:
            slices = 0
        turns = max(slices, gibbs)
        for t in range(turns):
            if t < slices:
                self._slice(y, Ks, Ls)
            if t * gibbs // turns != (t + 1) * gibbs // turns:
                self._gibbs(y, Qs)

    def fit(self, x, y, Ls):
        """(P, n, k) equally weighted samples; the interface of InducedSampler.fit."""
        low = 1.0
        for i in range(self.Z.shape[1], len(x)):
            sub = [L[:i + 1, :i + 1] for L in Ls]
            low = min(low, self._add(float(y[i]), sub))
            self.move(y[:i + 1], sub, self.slices, self.gibbs)
        self.stats.append((0.0, float(self.Z.var(0).mean()), low))
        return self.Z[self.rng.permutation(self.P)]
