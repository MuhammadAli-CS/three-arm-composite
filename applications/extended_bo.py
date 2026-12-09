"""Extended comparison on the physical benchmarks: more baselines, metrics and trials.

Methods (same initial designs, candidate pools and posterior normals within a trial):
    BlackBox-GP    GP on the reported score (as in the original runner)
    Composite GP   GP per measurement, score through the known rule (as in the original)
    cEI            Composite models, but before the first passing design it maximises
                   the probability of passing (Gardner et al. 2014).  After a pass,
                   Composite's Monte Carlo EI already equals P(pass) * EI(value) for a
                   gate Q * 1{checks}, so the two only differ before the first pass.
    PassValue      Scalar two-part model: a GP classifier for P(pass) on the 0/1
                   outcome and a GP on the score of passing designs; acquisition
                   P(pass) * EI(value).  Sees only the score, like BlackBox-GP.
    Random         The first point of each step's Sobol candidate pool.

cEI and PassValue run only on gated problems.  Each (configuration, trial) writes one
.npz, so an interrupted grid resumes where it stopped.

    python extended_bo.py run --trials 30 --jobs 4
    python extended_bo.py run --only shampoo/tight --trials 30
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import importlib
import json
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.special import ndtri
from scipy.stats import norm
from sklearn.gaussian_process import GaussianProcessClassifier
from sklearn.gaussian_process.kernels import ConstantKernel, Matern
from threadpoolctl import threadpool_limits

from single_objective_bo import fit_models, initial_design, sobol_points
import variants

ROOT = Path(__file__).resolve().parent
OUT = ROOT.parent / "results" / "applications"
METHODS = ("BlackBox-GP", "Composite GP", "cEI", "PassValue", "Random")

# name -> (module or factory, variant, start, mechanism tags)
CONFIGS = {
    "shampoo": ("benchmark_shampoo", "medium", "random", "M2"),
    "shampoo/loose": ("benchmark_shampoo", "loose", "random", "M2"),
    "shampoo/tight": ("benchmark_shampoo", "tight", "random", "M2"),
    "shampoo/feasible-start": ("benchmark_shampoo", "medium", "feasible", "M2"),
    "shampoo/all-rejected-start": ("benchmark_shampoo", "medium", "all-rejected", "M2"),
    "injection_molding": ("benchmark_injection_molding", "default", "random", "M2"),
    "injection_molding/yield": (variants.molding_yield, "yield", "random", "M3"),
    "barrier_coating": ("benchmark_barrier_coating", "default", "random", "M2, M4"),
    "barrier_coating/target": (variants.coating_target, "target", "random", "M1"),
    "heat_treatment": ("benchmark_heat_treatment", "default", "random", "M2, M4"),
    "dryer_energy": ("benchmark_dryer_energy", "separable", "random", "control (affine)"),
    "dryer_energy/nonseparable": ("benchmark_dryer_energy", "nonseparable", "random", "control (affine)"),
    "dryer_energy/separable-exponential": ("benchmark_dryer_energy", "separable-exponential", "random", "control (bijective)"),
    "wastewater": ("benchmark_wastewater", "default", "random", "M2"),
    "electronics_cooling": ("benchmark_electronics_cooling", "gated", "random", "M2"),
    "electronics_cooling/ungated": ("benchmark_electronics_cooling", "ungated", "random", "M4"),
    "electronics_cooling/k3-branches": (variants.cooling_branches, "k3", "random", "M4"),
    "electronics_cooling/k6-branches": (variants.cooling_branches, "k6", "random", "M4"),
    "electronics_cooling/k3-dominant": (variants.cooling_branches, "k3-dominant", "random", "M4 control"),
    "warehouse_dispatch": ("benchmark_warehouse_dispatch", "default", "random", "M2"),
    "microgrid_dispatch": ("benchmark_microgrid_dispatch", "default", "random", "M2"),
    "irrigation": ("benchmark_irrigation", "default", "random", "M2"),
    "irrigation/water-cost": (variants.irrigation_water_cost, "water-cost", "random", "M2"),
}


def factory(name):
    src, variant, start, _ = CONFIGS[name]
    make = importlib.import_module(src).problem if isinstance(src, str) else src
    return make, variant, start


# --------------------------------------------------------------- acquisitions
def _draw_scores(problem, models, candidates, normals, composite):
    preds = [m.predict(candidates, return_std=True) for m in models]
    means = np.column_stack([p[0] for p in preds])
    stds = np.column_stack([p[1] for p in preds])
    draws = normals[:, None, :len(models)]
    out = np.empty((len(normals), len(candidates)))
    for s in range(0, len(candidates), 256):
        sub = slice(s, s + 256)
        post = means[sub] + stds[sub] * draws
        out[:, sub] = problem.score(post) if composite else post[..., 0]
    return out


def _maximin(x_obs, candidates):
    d = ((candidates[:, None, :] - x_obs[None]) ** 2).sum(-1).min(1)
    return candidates[np.argmax(d)]


class PassValueModel:
    def __init__(self):
        self.gpc_kernel = None
        self.value_kernels = None

    def propose(self, x, y, candidates, incumbent, refit):
        passed = y > 0
        if passed.all() or not passed.any():
            p = np.full(len(candidates), float(passed.all()))
            if not passed.any():
                return _maximin(x, candidates)
        else:
            kernel = (ConstantKernel(1.0, (0.05, 20.0)) * Matern(np.full(x.shape[1], 0.65), (0.12, 4.0), nu=2.5)
                      if self.gpc_kernel is None else self.gpc_kernel)
            gpc = GaussianProcessClassifier(kernel=kernel, optimizer="fmin_l_bfgs_b" if refit else None,
                                            max_iter_predict=100)
            gpc.fit(x, passed.astype(int))
            self.gpc_kernel = gpc.kernel_
            p = gpc.predict_proba(candidates)[:, 1]
        if passed.sum() < 2:
            return candidates[np.argmax(p)]
        models = fit_models(x[passed], y[passed, None], self.value_kernels, refit)
        self.value_kernels = [m.kernel_ for m in models]
        mu, sd = models[0].predict(candidates, return_std=True)
        sd = np.maximum(sd, 1e-12)
        z = (mu - incumbent) / sd
        ei = sd * norm.pdf(z) + (mu - incumbent) * norm.cdf(z)
        return candidates[np.argmax(p * ei)]


def optimize(problem, method, x0, h0, y0, candidates, normals, refit_interval):
    n0 = len(x0)
    budget = n0 + len(candidates)
    x = np.empty((budget, x0.shape[1]))
    h = np.empty((budget, h0.shape[1]))
    y = np.empty(budget)
    x[:n0], h[:n0], y[:n0] = x0, h0, y0
    kernels, pv = None, PassValueModel()
    incumbent = y[:n0].max()
    t0 = perf_counter()
    for step, pool in enumerate(candidates):
        n = n0 + step
        refit = step % refit_interval == 0
        if method == "Random":
            nxt = pool[0]
        elif method == "PassValue":
            nxt = pv.propose(x[:n], y[:n], pool, incumbent, refit)
        else:
            composite = method != "BlackBox-GP"
            models = fit_models(x[:n], h[:n] if composite else y[:n, None], kernels, refit)
            kernels = [m.kernel_ for m in models]
            draws = _draw_scores(problem, models, pool, normals[step], composite)
            if method == "cEI" and incumbent <= 0:
                acq = (draws > 0).mean(0)
            else:
                acq = np.maximum(draws - incumbent, 0.0).mean(0)
            nxt = pool[np.argmax(acq)]
        x[n] = nxt
        hm, sc = problem.evaluate(x[n:n + 1])
        h[n], y[n] = hm[0], sc[0]
        incumbent = max(incumbent, y[n])
    return x, h, y, perf_counter() - t0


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
        x0, h0, y0, screened = initial_design(problem, args.initial, start, int(seeds[0, 0]))
        cands = [2 * sobol_points(args.candidates, problem.dimension, int(cs)) - 1 for cs, _ in seeds[1:]]
        normals = [ndtri(np.clip(sobol_points(args.samples, len(problem.response_names), int(ds)), 1e-12, 1 - 1e-12))
                   for _, ds in seeds[1:]]
        methods = METHODS if problem.gated else ("BlackBox-GP", "Composite GP", "Random")
        rec = {}
        for m in methods:
            x, h, y, secs = optimize(problem, m, x0, h0, y0, cands, normals, args.refit_interval)
            rec[m] = dict(x=x, h=h, y=y, seconds=secs)
    path.parent.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(path, methods=np.asarray(methods), screened=screened, seed=seed,
                        gated=problem.gated, initial=args.initial,
                        **{f"{k}__{m}": v for m, r in rec.items() for k, v in r.items()})
    return str(path)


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
    ap.add_argument("--refit-interval", type=int, default=5)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    jobs = [(n, t) for t in range(args.first_trial, args.trials) for n in args.only]
    with cf.ProcessPoolExecutor(args.jobs) as ex:
        futs = [ex.submit(run_trial, n, t, args.trials, args) for n, t in jobs]
        for i, f in enumerate(cf.as_completed(futs), 1):
            print(f"[{i}/{len(jobs)}] {f.result()}", flush=True)


if __name__ == "__main__":
    main()
