"""Pool-based BO on real experiments: Composite, BlackBox-Induced, BlackBox-GP, random.

    python pool_bo.py run --jobs 4 --minutes 9     # resumable, one .npz per trial
    python pool_bo.py check                        # sampler against the exact posterior

See PROTOCOL.md for every setting.  Result files hold design indices and averaged scores
scaled to the pool (0 = median, 1 = best), not raw measurements.
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import math
import sys
import time
import warnings
import zlib
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.linalg import cho_solve
from scipy.special import ndtri
from sklearn.exceptions import ConvergenceWarning
from sklearn.gaussian_process import GaussianProcessRegressor
from sklearn.gaussian_process.kernels import ConstantKernel, Matern, WhiteKernel
from threadpoolctl import threadpool_limits

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "applications"))
from exact_induced import ExactSampler  # noqa: E402
from induced_bo import JITTER, InducedSampler, Prior  # noqa: E402
from single_objective_bo import sobol_points  # noqa: E402

from problems import GATED, PROBLEMS, Pool  # noqa: E402

warnings.filterwarnings("ignore", category=ConvergenceWarning)   # lengthscales at their bounds
OUT = HERE.parent / "results" / "real_data"
ARMS = ("Composite", "BlackBox-GP", "Composite (fixed)", "BlackBox-Induced", "BlackBox-GP (fixed)", "Random")


def fit_kernel(x, z, restarts):
    """Maximum likelihood Matern-5/2 plus noise.  Several columns of z share one kernel."""
    kernel = (ConstantKernel(1.0, (0.05, 20.0)) * Matern(np.full(x.shape[1], 0.65), (0.12, 4.0), nu=2.5)
              + WhiteKernel(0.1, (1e-6, 2.0)))
    if np.ptp(z) < 1e-12:
        return kernel
    return GaussianProcessRegressor(kernel=kernel, alpha=JITTER, n_restarts_optimizer=restarts,
                                    random_state=0).fit(x, z).kernel_


class GP:
    def __init__(self, kernel):
        self.kernel = kernel

    def K(self, a, b=None):
        # scikit-learn adds the noise term only when b is None, that is on the data's own covariance
        return self.kernel(a, b)


class NoisyPrior(Prior):
    """induced_bo.Prior with a fitted noise term.  The latent z is the noisy intermediate."""

    def __init__(self, x, out, shared=False, restarts=2):
        self.k = out.shape[1]
        self.mu, self.sd = out.mean(0), np.where(out.std(0) > 1e-12, out.std(0), 1.0)
        z = self.to_z(out)
        if shared:
            self.gps = [GP(fit_kernel(x, z, restarts))] * self.k
        else:
            self.gps = [GP(fit_kernel(x, col, restarts)) for col in z.T]
        self.noise_var = np.array([g.kernel.k2.noise_level for g in self.gps])


def predict(prior, x, Ls, Fz, xc, normals, idx, noise):
    """Samples of the outputs at xc, in original units.  Fz: (S, n, k) latent values at x."""
    A, sd = prior.predictor(x, Ls, xc)
    if noise:
        sd = np.sqrt(sd ** 2 + prior.noise_var)
    z = np.stack([Fz[idx, :, j] @ A[j] + sd[:, j] * normals[:, None, j] for j in range(prior.k)], -1)
    return prior.to_h(z)


def optimize(pool: Pool, arm, start, h, y, normals, fixed_h, fixed_y, rng):
    """Indices of the designs visited, and of the design recommended after each experiment."""
    N, seen, rec = len(pool.x), list(start), []
    steps = len(normals)
    if arm == "Random":
        rest = rng.permutation(np.setdiff1d(np.arange(N), seen))[:steps]
        seen += list(rest)
        n0 = len(start)
        return seen, [seen[int(np.argmax(y[seen[:n]]))] for n in range(n0, n0 + steps + 1)]
    blackbox, induced = arm.startswith("BlackBox-GP"), arm == "BlackBox-Induced"
    refit = arm in ("Composite", "BlackBox-GP")
    g = (lambda v: v[..., 0]) if blackbox else pool.score
    data = y[:, None] if blackbox else h
    sampler = None
    if induced and pool.rule is not None:
        sampler = ExactSampler(pool, pool.rule, fixed_h, rng, slices=40, gibbs=4)
    elif induced:
        sampler = InducedSampler(pool, fixed_h, float(y.std()), rng)
    for step in range(steps + 1):
        s = np.array(seen)
        prior = (NoisyPrior(pool.x[s], data[s], pool.shared and not blackbox, 1) if refit
                 else fixed_y if blackbox else fixed_h)
        x, Ls = pool.x[s], prior.chol(pool.x[s])
        eps = normals[min(step, steps - 1)][:, :prior.k]
        if induced:
            Fz = sampler.fit(x, y[s], Ls)
            idx = np.arange(len(eps)) % len(Fz)
        else:
            Fz, idx = prior.to_z(data[s])[None], np.zeros(len(eps), int)
        if pool.noisy:
            means = g(predict(prior, x, Ls, Fz, x, eps, idx, False)).mean(0)
            rec.append(int(s[np.argmax(means)]))
            best = means.max()
        else:
            rec.append(int(s[np.argmax(y[s])]))
            best = y[s].max()
        if step == steps:
            break
        rest = np.setdiff1d(np.arange(N), s)
        f = g(predict(prior, x, Ls, Fz, pool.x[rest], eps, idx, not pool.noisy))
        seen.append(int(rest[np.argmax(np.maximum(f - best, 0.0).mean(0))]))
    return seen, rec


@lru_cache(None)
def load(name):
    return {**PROBLEMS, **GATED}[name]()


def run_trial(name, trial, args):
    path = OUT / name / f"trial_{trial:02d}.npz"
    if path.exists():
        return f"{path.name} exists"
    t0 = time.time()
    pool = load(name)
    # the log controls and the noisy versions start from the same designs as their parent problem
    base = zlib.crc32(name.split("_log")[0].replace("_noisy", "").encode())
    rng = np.random.default_rng([args.seed, trial, base])
    start = rng.choice(len(pool.x), args.initial, replace=False)
    normals = [ndtri(np.clip(sobol_points(args.samples, pool.h.shape[1], int(q)), 1e-12, 1 - 1e-12))
               for q in rng.integers(0, 2 ** 31, args.steps)]
    h, y = pool.draw(rng)
    rec, secs = {}, {}
    with threadpool_limits(limits=1, user_api="blas"):
        fixed_h, fixed_y = NoisyPrior(pool.x, h, pool.shared), NoisyPrior(pool.x, y[:, None])
        for arm in ARMS:
            t = time.time()
            rec[arm] = optimize(pool, arm, start, h, y, normals, fixed_h, fixed_y,
                                np.random.default_rng([args.seed, trial, 7]))
            secs[arm] = time.time() - t
    lo, hi = np.median(pool.y), pool.y.max()
    path.parent.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(path, arms=np.array(ARMS), seen=np.array([rec[a][0] for a in ARMS]),
                        recommended=np.array([rec[a][1] for a in ARMS]), scaled=(pool.y - lo) / (hi - lo),
                        initial=args.initial, seconds=np.array([secs[a] for a in ARMS]))
    return f"{name} {trial} {time.time() - t0:.0f}s"


def check():
    """With one kernel for all intermediates and a sum as score, p(f | y) is known exactly."""
    rng = np.random.default_rng(0)
    x = rng.uniform(-1, 1, (120, 3))
    f = np.column_stack([np.sin(2 * x[:, 0]) + x[:, 1], np.cos(2 * x[:, 1]) * x[:, 2], x[:, 0] * x[:, 2]])
    pool = Pool("check", x, list(f[:, None] + 0.1 * rng.standard_normal((120, 1, 3))), lambda v: v.sum(-1), True)
    prior = NoisyPrior(x, pool.h, True)
    s, rest = np.arange(20), np.arange(20, 120)
    Ls = prior.chol(x[s])
    exact = pool.y.mean() + cho_solve((Ls[0], True), prior.gps[0].K(x[s], x[rest])).T @ (pool.y[s] - pool.y.mean())
    sampler = InducedSampler(pool, prior, float(pool.y.std()), rng)
    Fz = sampler.fit(x[s], pool.y[s], Ls)
    A, _ = prior.predictor(x[s], Ls, x[rest])
    comp = pool.score(prior.to_h(np.stack([prior.to_z(pool.h[s])[:, j] @ A[j] for j in range(3)], -1)))
    ind = pool.score(prior.to_h(np.stack([Fz[..., j] @ A[j] for j in range(3)], -1)))
    sd = pool.y.std()
    print("Composite mean vs exact, max error / score sd:", np.abs(comp - exact).max() / sd)
    print("Induced mean vs exact, max error / score sd:  ", np.abs(ind.mean(0) - exact).max() / sd)
    print("Induced spread of the mean (exact value 0):   ", ind.std(0).max() / sd)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["run", "check"])
    ap.add_argument("--only", nargs="+", default=list(PROBLEMS), choices=[*PROBLEMS, *GATED])
    ap.add_argument("--trials", type=int, default=50)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--initial", type=int, default=5)
    ap.add_argument("--steps", type=int, default=30)
    ap.add_argument("--samples", type=int, default=256)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--minutes", type=float, default=math.inf, help="start no new trial after this long")
    args = ap.parse_args()
    if args.cmd == "check":
        return check()
    todo = [(n, t) for n in args.only for t in range(args.trials) if not (OUT / n / f"trial_{t:02d}.npz").exists()]
    print(len(todo), "trials to run", flush=True)
    stop, jobs = time.time() + 60 * args.minutes, iter(todo)
    with cf.ProcessPoolExecutor(args.jobs) as ex:
        pending = set()
        while True:
            while len(pending) < args.jobs and time.time() < stop and (job := next(jobs, None)):
                pending.add(ex.submit(run_trial, *job, args))
            if not pending:
                break
            done, pending = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for f in done:
                print(f.result(), flush=True)


if __name__ == "__main__":
    main()
