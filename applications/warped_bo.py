"""BlackBox-Warped on the simulators, on the same trials as induced_bo.py.

A GP on a learned increasing transform of the score (three_arm/warped_arm.py,
TanhWarp).  As for the other arms here, everything is fixed per trial on the
offline scan of 256 designs: the kernel (same form, bounds and jitter as
BlackBox-GP) and the warp are fitted jointly by maximum likelihood.  Initial
designs, candidate pools, normals and acquisition are induced_bo's, so runs pair
with results/applications_induced and results/applications_exact.

Ties.  A failed design scores exactly 0, and no increasing map can separate equal
scores: they stay tied after the warp, at a height the fit is free to choose.
Their Jacobian is left out of the likelihood.  Kept in, it would reward an
infinitely steep warp at 0, since the density of a repeated value is unbounded.
What the warp can still do is shrink the jump between failing and passing.

PowerWarp is not used: its lower limit is learned on the scan, and the search
finds better scores than the scan's best, where that warp is undefined.

    OMP_NUM_THREADS=1 python applications/warped_bo.py --jobs 4     # resumable
"""
import argparse
import concurrent.futures as cf
import math
import sys
import time
import traceback
from pathlib import Path

import numpy as np
import torch
from scipy.optimize import minimize
from scipy.special import ndtri
from sklearn.gaussian_process.kernels import ConstantKernel, Matern
from threadpoolctl import threadpool_limits

import induced_bo as ib
from exact_bo import GATES, ROOT, UNGATED

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_arm.warped_arm import IdentityWarp, TanhWarp                # noqa: E402

BB = "BlackBox-GP (fixed)"
LO, HI = math.log(0.05), math.log(20.0)
LS_LO, LS_HI = math.log(0.12), math.log(4.0)
STARTS = {TanhWarp: TanhWarp.starts + [(1.0, 2.0, (-1.0, 0.0, 1.0))]}


class _GP:
    def __init__(self, kernel):
        self.K = lambda a, b=None: kernel(a, b)


class WarpedPrior(ib.Prior):
    """ib.Prior for one output with z = standardized w(-(y - mean) / sd).
    The sign makes better scores smaller, as on the squares."""

    def __init__(self, x, y, cls=TanhWarp):
        self.k, self.my, self.sy = 1, float(y.mean()), float(y.std()) or 1.0
        t = torch.as_tensor(-(y - self.my) / self.sy)
        _, inv, n = np.unique(y, return_inverse=True, return_counts=True)
        single = torch.as_tensor(n[inv] == 1)
        base = ib.FixedGP(x, -y).kernel                         # BlackBox-GP's own fit
        k0 = torch.as_tensor(np.concatenate([[math.log(base.k1.constant_value)], np.log(base.k2.length_scale)]))
        self.fits = [self._fit(torch.as_tensor(x), t, single, k0, cls(t, s)) for s in STARTS.get(cls, cls.starts)]
        self.nll, th, self.warp, self.m, self.s = min(self.fits, key=lambda f: f[0])
        self.gps = [_GP(ConstantKernel(math.exp(th[0])) * Matern(np.exp(th[1:]), nu=2.5))]

    @staticmethod
    def _fit(X, t, single, k0, warp):
        th = k0.clone().requires_grad_(True)
        ps = [th] + list(warp.parameters())
        sizes = [p.numel() for p in ps]
        eye = torch.eye(len(X), dtype=torch.double)
        D2 = (X[:, None] - X[None]) ** 2

        def nll():
            w, ld = warp(t)
            m, s = w.mean(), w.std(unbiased=False)
            z = (w - m) / s
            r = math.sqrt(5) * ((D2 * torch.exp(-2 * th[1:])).sum(-1) + 1e-30).sqrt()
            K = th[0].exp() * (1 + r + r * r / 3) * torch.exp(-r) + ib.JITTER * eye
            L = torch.linalg.cholesky(K)
            a = torch.linalg.solve_triangular(L, z[:, None], upper=False)
            return (0.5 * (a * a).sum() + L.diagonal().log().sum() - (ld - s.log())[single].sum() - warp.log_prior(), m, s)

        def put(v):
            with torch.no_grad():
                for p, q in zip(ps, torch.as_tensor(v).split(sizes)):
                    p.copy_(q.view_as(p))

        def fun(v):
            put(v)
            for p in ps:
                p.grad = None
            try:
                f = nll()[0]
                f.backward()
            except torch.linalg.LinAlgError:
                return 1e10, np.zeros(len(v))
            return float(f.detach()), torch.cat([p.grad.reshape(-1) for p in ps]).numpy()

        v0 = torch.cat([p.detach().reshape(-1) for p in ps]).numpy().copy()
        bounds = [(LO, HI)] + [(LS_LO, LS_HI)] * (len(k0) - 1) + [(None, None)] * (len(v0) - len(k0))
        r = minimize(fun, v0, jac=True, method="L-BFGS-B", bounds=bounds, options={"maxiter": 300})
        put(r.x)
        with torch.no_grad():
            f, m, s = nll()
        return float(f), th.detach().numpy().copy(), warp, float(m), float(s)

    def to_z(self, y):
        with torch.no_grad():
            return (self.warp(torch.as_tensor(-(y - self.my) / self.sy))[0].numpy() - self.m) / self.s

    def to_h(self, z):
        with torch.no_grad():
            return self.my - self.sy * self.warp.inverse(self.m + self.s * torch.as_tensor(z)).numpy()


def run_trial(name, trial, out, cls):
    torch.set_num_threads(1)
    make, variant, start = ib.factory(name)
    seed = int(np.random.SeedSequence(2026).generate_state(30)[trial])
    problem = make(variant, seed)
    seeds = np.random.default_rng(seed).integers(0, 2**32, size=(41, 2))
    with threadpool_limits(limits=1, user_api="blas"):          # as exact_bo.run_trial
        x0, h0, y0, _ = ib.initial_design(problem, 5, start, int(seeds[0, 0]))
        cands = [2 * ib.sobol_points(1024, problem.dimension, int(c)) - 1 for c, _ in seeds[1:]]
        normals = [ndtri(np.clip(ib.sobol_points(128, len(problem.response_names), int(d)), 1e-12, 1 - 1e-12))
                   for _, d in seeds[1:]]
        xs = 2 * ib.sobol_points(ib.SCAN, problem.dimension, int(seeds[0, 1]) ^ 0x5EED) - 1
        ys = problem.evaluate(xs)[1]
        t0 = time.time()
        prior = WarpedPrior(xs, ys, cls)
        x, h, y, _, _ = ib.optimize(problem, BB, x0, h0, y0, cands, normals, None, prior, 1.0, None)
    path = out / name / f"trial_{trial:02d}.npz"
    path.parent.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(path, x=x, y=y, seed=seed, nll=[f[0] for f in prior.fits], shift=[prior.m, prior.s],
                        warp=np.concatenate([p.detach().numpy().reshape(-1) for p in prior.warp.parameters()] or [[]]))
    return f"{name} {trial} ({time.time() - t0:.0f}s)"


def safe(*a):
    try:
        return run_trial(*a)
    except Exception:
        return f"FAILED {a[0]} {a[1]}\n{traceback.format_exc()}"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--only", nargs="+", default=GATES + UNGATED)
    ap.add_argument("--trials", type=int, default=30)
    ap.add_argument("--identity", action="store_true", help="no warp: has to reproduce BlackBox-GP")
    ap.add_argument("--out", default="warped/applications")
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    out = ROOT / a.out
    with cf.ProcessPoolExecutor(a.jobs) as ex:
        fs = [ex.submit(safe, n, t, out, IdentityWarp if a.identity else TanhWarp) for t in range(a.trials) for n in a.only
              if not (out / n / f"trial_{t:02d}.npz").exists()]
        for f in cf.as_completed(fs):
            print(f.result(), flush=True)


if __name__ == "__main__":
    main()
