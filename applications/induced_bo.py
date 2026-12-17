"""Prior channel vs information channel on the physical benchmarks.

The ten benchmarks compare Composite GP against BlackBox-GP.  That total gain mixes two
things: the prior that the known rule g induces on the score, and the intermediate
measurements h that only Composite observes.  This runner separates them with the same
three-arm design as the synthetic grids (three_arm/arms.py):

    BlackBox-GP (fixed)  GP on the score y.  Hyperparameters fixed per trial by maximum
                         likelihood on an offline Sobol scan of y (256 points).
    BlackBox-Induced     Independent GPs on each h_j, hyperparameters fixed per trial on
                         the same scan of h.  Conditioned on y = g(h) only: h never
                         enters the model.  The posterior over h(X) is sampled by
                         elliptical slice sampling with an annealed Gaussian likelihood
                         on y, warm-started between BO steps, as in three_arm LatentArm,
                         plus point-wise conditional importance-resampling sweeps
                         that let rows cross an indicator gate.
    Composite (fixed)    The same prior as Induced, conditioned on the observed h.

    prior channel        Induced - BlackBox-GP (fixed)   same data y, different prior
    information channel  Composite (fixed) - Induced     same prior, different data

Fixing hyperparameters on an offline scan gives every arm an equally good, equally
"oracle" prior, the analogue of the synthetic grids handing all arms the generator's
kernel; the scan costs no budget and is the same across arms.  Composite (fixed) is
reported next to the MLE Composite GP of extended_bo.py, so the effect of fixing the
hyperparameters is visible on its own.

Every trial reuses extended_bo.py's initial design, candidate pools and posterior
normals, so the arms pair with each other and with the trials in results/applications.
One .npz per (configuration, trial) under results/applications_induced; an interrupted
run resumes where it stopped, and --minutes stops cleanly between trials.

    python induced_bo.py run --trials 30 --jobs 4 --minutes 30
    python induced_bo.py run --only shampoo --trials 2
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import math
import time
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.linalg import cho_factor, cho_solve, cholesky, solve_triangular
from scipy.special import ndtri
from sklearn.gaussian_process import GaussianProcessRegressor
from sklearn.gaussian_process.kernels import ConstantKernel, Matern
from threadpoolctl import threadpool_limits

from extended_bo import CONFIGS, factory
from single_objective_bo import initial_design, sobol_points

ROOT = Path(__file__).resolve().parent
OUT = ROOT.parent / "results" / "applications_induced"
ARMS = ("BlackBox-GP (fixed)", "BlackBox-Induced", "Composite (fixed)")
JITTER = 1e-6
SCAN = 256


# ------------------------------------------------------------------ fixed prior
class FixedGP:
    """Zero-mean GP on a standardised output, hyperparameters frozen."""

    def __init__(self, x, y):
        self.mu, self.sd = float(y.mean()), float(y.std()) or 1.0
        z = (y - self.mu) / self.sd
        kernel = ConstantKernel(1.0, (0.05, 20.0)) * Matern(np.full(x.shape[1], 0.65), (0.12, 4.0), nu=2.5)
        if np.ptp(z) > 1e-12:
            gp = GaussianProcessRegressor(kernel=kernel, alpha=JITTER, normalize_y=False, n_restarts_optimizer=2,
                                          random_state=0).fit(x, z)
            kernel = gp.kernel_
        self.kernel = kernel

    def K(self, a, b=None):
        return self.kernel(a, b)


class Prior:
    """Independent fixed GPs on the k columns of an output matrix."""

    def __init__(self, x, out):
        self.gps = [FixedGP(x, col) for col in out.T]
        self.k = len(self.gps)
        self.mu = np.array([g.mu for g in self.gps])
        self.sd = np.array([g.sd for g in self.gps])

    def to_z(self, h):
        return (h - self.mu) / self.sd

    def to_h(self, z):
        return self.mu + self.sd * z

    def chol(self, x):
        return [cholesky(g.K(x) + JITTER * np.eye(len(x)), lower=True) for g in self.gps]

    def predictor(self, x, Ls, xc):
        """A_j = K_j^{-1} k_j(X, xc) and the predictive sd of each z_j at xc."""
        A, sd = [], []
        for g, L in zip(self.gps, Ls):
            ks = g.K(x, xc)
            a = cho_solve((L, True), ks)
            var = np.diag(g.K(xc[:1], xc[:1]))[0] - (ks * a).sum(0)
            A.append(a)
            sd.append(np.sqrt(np.maximum(var, 1e-12)))
        return A, np.column_stack(sd)


# ------------------------------------------------------------ induced sampler
class InducedSampler:
    """p(z(X) | y) with z ~ fixed prior and y = g(h(z)) observed through N(0, sigma^2)
    noise on the scaled score.  Elliptical slice sampling on the whole latent matrix,
    annealed from sigma0 on a cold start, warm-started (new rows at their conditional
    mean, no annealing) after each new evaluation."""

    def __init__(self, problem, prior, scale, rng, noise=1e-2, chains=2, burn_first=500, burn=150,
                 keep=200, thin=2, gibbs_every=5):
        self.problem, self.prior, self.scale, self.rng = problem, prior, scale, rng
        self.noise, self.chains = noise, chains
        self.burn_first, self.burn, self.keep, self.thin = burn_first, burn, keep, thin
        self.states, self.n_prev, self.gibbs_every = None, 0, gibbs_every
        self.stats = []

    def _g(self, Z):
        return self.problem.score(self.prior.to_h(Z)) / self.scale

    def _ll(self, Z, y, sigma):
        r = (y - self._g(Z)) / sigma
        return -0.5 * float(r @ r)

    def _ess(self, Z, y, sigma, ll, Ls):
        n, k = Z.shape
        nu = np.column_stack([L @ self.rng.standard_normal(n) for L in Ls])
        log_t = ll + math.log(max(self.rng.random(), 1e-300))
        theta = self.rng.random() * 2 * math.pi
        lo, hi = theta - 2 * math.pi, theta
        for _ in range(200):
            Zn = Z * math.cos(theta) + nu * math.sin(theta)
            lln = self._ll(Zn, y, sigma)
            if lln > log_t:
                return Zn, lln, True
            if theta < 0:
                lo = theta
            else:
                hi = theta
            theta = lo + (hi - lo) * self.rng.random()
        return Z, ll, False

    def _gibbs(self, Z, y, sigma, Qs, M=256):
        """One sweep of conditional importance resampling, point by point.  Row i is
        proposed from its Gaussian prior conditional given the other rows, the current
        row is kept as one of the M candidates, and one is drawn by likelihood weight:
        a valid MCMC kernel for p(z | y) (iterated conditional importance sampling).
        ESS alone barely moves a row that sits on the wrong side of an indicator."""
        n, k = Z.shape
        Z = Z.copy()
        for i in self.rng.permutation(n):
            P = np.empty((M, k))
            for j, Q in enumerate(Qs):
                q = Q[i, i]
                mean = -(Q[i] @ Z[:, j] - q * Z[i, j]) / q
                P[:, j] = mean + self.rng.standard_normal(M) / math.sqrt(q)
            P[0] = Z[i]
            r = (y[i] - self.problem.score(self.prior.to_h(P)) / self.scale) / sigma
            lw = -0.5 * r * r
            w = np.exp(lw - lw.max())
            Z[i] = P[self.rng.choice(M, p=w / w.sum())]
        return Z

    def fit(self, x, y, Ls):
        n, k = len(x), self.prior.k
        ys = y / self.scale
        if self.states is not None and self.n_prev < n:
            A, _ = self.prior.predictor(x[:self.n_prev], [L[:self.n_prev, :self.n_prev] for L in Ls], x[self.n_prev:])
            states = [np.vstack([Z, np.column_stack([A[j].T @ Z[:, j] for j in range(k)])]) for Z in self.states]
            burn, sigma0 = self.burn, self.noise
        else:
            states = [np.column_stack([L @ self.rng.standard_normal(n) for L in Ls]) for _ in range(self.chains)]
            burn, sigma0 = self.burn_first, max(0.3, self.noise)
        anneal = max(1, burn // 2)
        Qs = [cho_solve((L, True), np.eye(n)) for L in Ls]
        samples, acc = [], 0
        for c, Z in enumerate(states):
            for t in range(burn + self.keep):
                sigma = sigma0 * (self.noise / sigma0) ** min(1.0, t / anneal)
                if t % self.gibbs_every == 0:
                    Z = self._gibbs(Z, ys, sigma, Qs)
                Z, _, ok = self._ess(Z, ys, sigma, self._ll(Z, ys, sigma), Ls)
                if t >= burn:
                    acc += ok
                    if (t - burn) % self.thin == 0:
                        samples.append(Z.copy())
            states[c] = Z
        self.states, self.n_prev = states, n
        F = np.stack(samples)                                   # (S, n, k)
        resid = np.abs(self._g(F) - ys[None]) / self.noise      # in units of sigma
        self.stats.append((float(np.mean(resid > 3)), float(F.var(0).mean()), acc / (self.keep * self.chains)))
        return F


# ------------------------------------------------------------------ BO loop
def _mc_ei(problem, prior, x, Ls, Fz, pool, normals, incumbent, composite, idx):
    """MC-EI of the score at the pool.  Fz is (S, n, k) latent z at x; sample i pairs
    latent row idx[i] with normal draw i."""
    A, sd = prior.predictor(x, Ls, pool)
    S = len(normals)
    z = np.empty((S, len(pool), prior.k))
    for j in range(prior.k):
        z[..., j] = Fz[idx, :, j] @ A[j] + sd[:, j] * normals[:, None, j]
    y = problem.score(prior.to_h(z)) if composite else prior.to_h(z)[..., 0]
    return np.maximum(y - incumbent, 0.0).mean(0)


def optimize(problem, arm, x0, h0, y0, candidates, normals, prior_h, prior_y, scale, rng):
    n0, budget = len(x0), len(x0) + len(candidates)
    x = np.empty((budget, x0.shape[1]))
    h = np.empty((budget, h0.shape[1]))
    y = np.empty(budget)
    x[:n0], h[:n0], y[:n0] = x0, h0, y0
    incumbent = y[:n0].max()
    prior = prior_y if arm == "BlackBox-GP (fixed)" else prior_h
    sampler = InducedSampler(problem, prior_h, scale, rng) if arm == "BlackBox-Induced" else None
    t0 = perf_counter()
    for step, pool in enumerate(candidates):
        n = n0 + step
        Ls = prior.chol(x[:n])
        S = len(normals[step])
        if arm == "BlackBox-GP (fixed)":
            Fz, idx, comp = prior.to_z(y[:n, None])[None], np.zeros(S, int), False
        elif arm == "Composite (fixed)":
            Fz, idx, comp = prior.to_z(h[:n])[None], np.zeros(S, int), True
        else:
            Fz = sampler.fit(x[:n], y[:n], Ls)
            idx, comp = np.arange(S) % len(Fz), True
        acq = _mc_ei(problem, prior, x[:n], Ls, Fz, pool, normals[step][:, :prior.k], incumbent, comp, idx)
        x[n] = pool[np.argmax(acq)]
        hm, sc = problem.evaluate(x[n:n + 1])
        h[n], y[n] = hm[0], sc[0]
        incumbent = max(incumbent, y[n])
    stats = np.array(sampler.stats) if sampler else np.zeros((0, 3))
    return x, h, y, perf_counter() - t0, stats


def run_trial(name, trial, trials, args):
    make, variant, start = factory(name)
    path = OUT / name / f"trial_{trial:02d}.npz"
    if path.exists():
        return str(path) + " (exists)"
    seed = int(np.random.SeedSequence(args.seed).generate_state(trials)[trial])
    problem = make(variant, seed)
    rng = np.random.default_rng(seed)
    seeds = rng.integers(0, 2**32, size=(args.budget - args.initial + 1, 2))
    with threadpool_limits(limits=1, user_api="blas"):
        # identical to extended_bo.run_trial
        x0, h0, y0, _ = initial_design(problem, args.initial, start, int(seeds[0, 0]))
        cands = [2 * sobol_points(args.candidates, problem.dimension, int(cs)) - 1 for cs, _ in seeds[1:]]
        normals = [ndtri(np.clip(sobol_points(args.samples, len(problem.response_names), int(ds)), 1e-12, 1 - 1e-12))
                   for _, ds in seeds[1:]]
        # offline scan that fixes every arm's hyperparameters (no budget)
        xs = 2 * sobol_points(SCAN, problem.dimension, int(seeds[0, 1]) ^ 0x5EED) - 1
        hs, ys = problem.evaluate(xs)
        prior_h, prior_y = Prior(xs, hs), Prior(xs, ys[:, None])
        scale = float(ys[ys > 0].std()) if problem.gated and (ys > 0).sum() > 1 else float(ys.std())
        scale = scale or 1.0
        rec = {}
        for arm in ARMS:
            x, h, y, secs, st = optimize(problem, arm, x0, h0, y0, cands, normals, prior_h, prior_y, scale,
                                         np.random.default_rng([seed, 7]))
            rec[arm] = dict(x=x, h=h, y=y, seconds=secs, stats=st)
    path.parent.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(path, methods=np.asarray(ARMS), seed=seed, gated=problem.gated, initial=args.initial,
                        scale=scale, **{f"{k}__{m}": v for m, r in rec.items() for k, v in r.items()})
    return f"{path} ({rec['BlackBox-Induced']['seconds']:.0f}s induced)"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["run"])
    ap.add_argument("--only", nargs="+", default=list(CONFIGS))
    ap.add_argument("--trials", type=int, default=30)
    ap.add_argument("--first-trial", type=int, default=0)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--budget", type=int, default=45)
    ap.add_argument("--initial", type=int, default=5)
    ap.add_argument("--candidates", type=int, default=1024)
    ap.add_argument("--samples", type=int, default=128)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--minutes", type=float, default=None, help="stop submitting new trials after this long")
    args = ap.parse_args()
    jobs = [(n, t) for t in range(args.first_trial, args.trials) for n in args.only
            if not (OUT / n / f"trial_{t:02d}.npz").exists()]
    print(f"{len(jobs)} trials to run", flush=True)
    stop = time.time() + 60 * args.minutes if args.minutes else math.inf
    with cf.ProcessPoolExecutor(args.jobs) as ex:
        pending, it = set(), iter(jobs)
        done = 0
        while True:
            while len(pending) < args.jobs and time.time() < stop:
                nxt = next(it, None)
                if nxt is None:
                    break
                pending.add(ex.submit(run_trial, *nxt, args.trials, args))
            if not pending:
                break
            fin, pending = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for f in fin:
                done += 1
                print(f"[{done}/{len(jobs)}] {f.result()}", flush=True)


if __name__ == "__main__":
    main()
