"""Why Composite does badly on concrete.  Rules: PROTOCOL_CONCRETE.md.

    python concrete_why.py run      # variants of Composite on the stored trials, both pools; resumable
    python concrete_why.py sim      # made-up pools where the model is right; resumable
    python concrete_why.py table
"""

import concurrent.futures as cf
import math
import sys
from copy import copy

import numpy as np
from scipy.optimize import minimize
from scipy.special import ndtri
from scipy.stats import norm
from sklearn.gaussian_process import GaussianProcessRegressor
from sklearn.gaussian_process.kernels import ConstantKernel, Matern, WhiteKernel

import pool_bo as b
import summary as s
from exact_induced import Box
from problems import Gate, Pool

OUT = b.OUT.parent / "real_data_concrete_why"
NAMES, TRIALS, STEPS, N0 = ("concrete", "agnw"), 100, 30, 5
POOLS, PER_POOL = 60, 10
VARIANTS = ("Composite", "spread first", "pass first", "pass first (fixed)", "gate fixed", "value fixed",
            "Composite + prior", "BlackBox-GP + prior")


def fit_map(x, z, restarts):
    """pool_bo.fit_kernel with a log-normal prior on the lengthscales (Hvarfner et al. 2024)."""
    d = x.shape[1]
    mu, var = math.sqrt(2) + math.log(d) / 2 + math.log(2), 3.0       # log(2): inputs span [-1, 1], not [0, 1]
    kernel = (ConstantKernel(1.0, (0.05, 20.0)) * Matern(np.full(d, 0.65), (0.12, 40.0), nu=2.5)
              + WhiteKernel(0.1, (1e-6, 2.0)))
    if np.ptp(z) < 1e-12:
        return kernel

    def optimizer(obj, theta, bounds):
        def f(t):
            v, grad = obj(t, eval_gradient=True)
            u, grad = t[1:1 + d], grad.copy()
            grad[1:1 + d] += 1 + (u - mu) / var
            return v + (u + (u - mu) ** 2 / (2 * var)).sum(), grad
        r = minimize(f, theta, jac=True, method="L-BFGS-B", bounds=bounds)
        return r.x, r.fun

    return GaussianProcessRegressor(kernel=kernel, alpha=b.JITTER, n_restarts_optimizer=restarts, random_state=0,
                                    optimizer=optimizer).fit(x, z).kernel_


def with_prior(x, out):
    p = b.NoisyPrior.__new__(b.NoisyPrior)
    p.k = out.shape[1]
    p.mu, p.sd = out.mean(0), np.where(out.std(0) > 1e-12, out.std(0), 1.0)
    p.gps = [b.GP(fit_map(x, c, 1)) for c in p.to_z(out).T]
    p.noise_var = np.array([g.kernel.k2.noise_level for g in p.gps])
    return p


def mix(refit, fixed, j):
    """The refitted model with output j taken from the fixed one."""
    p = copy(refit)
    p.gps = list(p.gps)
    p.gps[j] = fixed.gps[j]
    for k in ("mu", "sd", "noise_var"):
        v = getattr(refit, k).copy()
        v[j] = getattr(fixed, k)[j]
        setattr(p, k, v)
    return p


def visit(pool, arm, start, normals, fixed_h):
    """Designs visited.  Follows pool_bo.optimize, with the one change that `arm` names."""
    seen, h, y = list(start), pool.h, pool.y
    for step in range(len(normals)):
        q = np.array(seen)
        before = not (y[q] > 0).any()
        blackbox = arm.startswith("BlackBox-GP") or (arm == "spread first" and before)
        data = y[:, None] if blackbox else h
        if arm.endswith("+ prior"):
            prior = with_prior(pool.x[q], data[q])
        elif arm == "pass first (fixed)":
            prior = fixed_h
        else:
            prior = b.NoisyPrior(pool.x[q], data[q], False, 1)
            if arm in ("gate fixed", "value fixed"):
                prior = mix(prior, fixed_h, int(arm == "gate fixed"))
        rest = np.setdiff1d(np.arange(len(y)), q)
        eps = normals[step][:, :prior.k]
        draws = b.predict(prior, pool.x[q], prior.chol(pool.x[q]), prior.to_z(data[q])[None], pool.x[rest], eps,
                          np.zeros(len(eps), int), True)
        f = draws[..., 0] if blackbox else pool.score(draws)
        if before and arm.startswith("pass first"):
            f = (f > 0).astype(float)
        seen.append(int(rest[np.argmax(np.maximum(f - y[q].max(), 0.0).mean(0))]))
    return seen


def trial(job):
    name, t = job
    path = OUT / "trials" / f"{name}_{t:02d}.npy"
    if path.exists():
        return np.load(path)
    pool, d = b.load(name), np.load(b.OUT / name / f"trial_{t:02d}.npz")
    rng = np.random.default_rng([2026, t, b.zlib.crc32(name.encode())])
    start = rng.choice(len(pool.x), N0, replace=False)
    normals = [ndtri(np.clip(b.sobol_points(256, 2, int(q)), 1e-12, 1 - 1e-12)) for q in rng.integers(0, 2 ** 31, STEPS)]
    with b.threadpool_limits(limits=1, user_api="blas"):
        fixed = b.NoisyPrior(pool.x, pool.h)
        out = [visit(pool, a, start, normals, fixed) for a in VARIANTS]
    assert out[0] == d["seen"][0].tolist(), "does not reproduce the stored Composite trial"
    np.save(path, np.array(out))
    return np.array(out)


def run():
    (OUT / "trials").mkdir(parents=True, exist_ok=True)
    with cf.ProcessPoolExecutor(4) as ex:
        for name in NAMES:
            seen = list(ex.map(trial, [(name, t) for t in range(TRIALS)]))
            np.savez_compressed(OUT / f"{name}.npz", seen=np.array(seen), arms=np.array(VARIANTS))
            print(name, "done", flush=True)


# ------------------------------------------------------------ made-up pools where the model is right
def sim_pool(i):
    real = b.load("concrete")
    prior = b.NoisyPrior(real.x, real.h)
    rng = np.random.default_rng([2026, 41, i])
    z = np.column_stack([L @ rng.standard_normal(len(real.x)) for L in prior.chol(real.x)])   # K includes the noise
    h = prior.to_h(z)
    below = int((real.h[:, 1] <= real.score.lo).sum())
    o = np.sort(h[:, 1])
    lo, hi = o[below - 1:below + 1].mean(), o[below + 9:below + 11].mean()
    pool = Pool(f"sim{i}", real.x, list(h[:, None]), Gate(lo, hi), rule=Box(2, {1: (lo, hi)}))
    assert (pool.y > 0).sum() == 10 and (real.y > 0).sum() == 10
    return pool, prior


def sim_job(i):
    path = OUT / "sim" / f"pool_{i:02d}.npz"
    if path.exists():
        return
    pool, true = sim_pool(i)
    seen = []
    with b.threadpool_limits(limits=1, user_api="blas"):
        fixed_y = b.NoisyPrior(pool.x, pool.y[:, None])
        for t in range(PER_POOL):
            rng = np.random.default_rng([2026, 43, i, t])
            start = rng.choice(len(pool.x), N0, replace=False)
            normals = [ndtri(np.clip(b.sobol_points(256, 2, int(q)), 1e-12, 1 - 1e-12)) for q in rng.integers(0, 2 ** 31, STEPS)]
            seen.append([b.optimize(pool, a, start, pool.h, pool.y, normals, true, fixed_y,
                                    np.random.default_rng([2026, 44, i, t]))[0] for a in b.ARMS])
    path.parent.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(path, seen=np.array(seen), scaled=pool.y / pool.y.max())
    print("pool", i, flush=True)


def sim():
    with cf.ProcessPoolExecutor(4) as ex:
        list(ex.map(sim_job, range(POOLS)))


# ------------------------------------------------------------ tables
def nauc(v):
    y = np.maximum.accumulate(v, -1)[..., N0 - 1:]
    return np.trapezoid(y, axis=-1) / (y.shape[-1] - 1)


def table():
    out = ["# Why Composite does badly on concrete", "", "Rules: `real_data/PROTOCOL_CONCRETE.md`, a follow-up chosen after seeing the "
           "loss. nAUC, ± one standard error over 100 paired trials that differ only in starting designs."]
    for name in NAMES:
        d = [np.load(b.OUT / name / f"trial_{t:02d}.npz") for t in range(TRIALS)]
        sc, new = d[0]["scaled"], np.load(OUT / f"{name}.npz")
        seen = np.concatenate([[v["seen"] for v in d], new["seen"][:, 1:]], 1)
        arms = d[0]["arms"].tolist() + new["arms"].tolist()[1:]
        v = sc[seen]
        a = dict(zip(arms, nauc(v).T))
        first = np.where((v > 0).any(2), (v > 0).argmax(2) + 1, v.shape[2] + 1).mean(0)
        best = (seen == sc.argmax()).any(2).mean(0)
        out += ["", f"## {name}", "", "| method | nAUC | minus Composite | minus BlackBox-GP | first pass | found the best |", "|---|---|---|---|---|---|"]
        out += [f"| {m} | {a[m].mean():.3f} | {s.pm(a[m] - a['Composite'])} | {s.pm(a[m] - a['BlackBox-GP'])} | {f:.1f} | {h:.0%} |"
                for m, f, h in zip(arms, first, best)]
        out += ["", f"- pass first (fixed) minus Composite (fixed): {s.pm(a['pass first (fixed)'] - a['Composite (fixed)'])}",
                f"- Composite + prior minus BlackBox-GP + prior: {s.pm(a['Composite + prior'] - a['BlackBox-GP + prior'])}"]
    files = sorted((OUT / "sim").glob("pool_*.npz"))
    v = np.array([nauc(q["scaled"][q["seen"]]) for q in map(np.load, files)])            # pool, trial, method
    at = {m: i for i, m in enumerate(b.ARMS)}
    out += ["", f"## Made-up pools where the model is right ({len(v)} pools, {v.shape[1]} trials each; errors are over pools)", "",
            "| difference | mean | real concrete | spread between pools (sd) | pools as low as concrete: observed | same, noise removed |", "|---|---|---|---|---|---|"]
    real = np.array([nauc(q["scaled"][q["seen"]]) for q in (np.load(b.OUT / "concrete" / f"trial_{t:02d}.npz") for t in range(TRIALS))])
    for k, (p, q) in {"seeing h": s.PAIRS["observing h"], "knowing g": s.PAIRS["knowing g"], "total, fixed": ("Composite (fixed)", "BlackBox-GP (fixed)"),
                      "refitting Composite": ("Composite", "Composite (fixed)"), "total, refitted": ("Composite", "BlackBox-GP")}.items():
        e, r = v[..., at[p]] - v[..., at[q]], (real[:, at[p]] - real[:, at[q]])
        m, w = e.mean(1), e.var(1, ddof=1).mean()
        between = max(m.var(ddof=1) - w / e.shape[1], 0.0)
        low = norm.cdf((r.mean() - m.mean()) / math.sqrt(between + w / 100))
        out.append(f"| {k} | {s.pm(m)} | {s.pm(r)} | {math.sqrt(between):.3f} | {(m <= r.mean()).mean():.0%} | {low:.1%} |")
    out += ["", "| method | nAUC |", "|---|---|"] + [f"| {m} | {v[..., i].mean():.3f} |" for m, i in at.items()]
    text = "\n".join(out) + "\n"
    (OUT / "tables.md").write_text(text)
    print(text)


if __name__ == "__main__":
    {"run": run, "sim": sim, "table": table}[sys.argv[1]]()
