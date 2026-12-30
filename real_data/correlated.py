"""Follow-up with a GP that models correlation between intermediates.  See PROTOCOL_CORRELATED.md.

    python correlated.py check
    python correlated.py run --jobs 4
    python correlated.py summary
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import time
import zlib

import numpy as np
from scipy.linalg import cho_solve, cholesky, solve_triangular
from scipy.special import ndtri
from threadpoolctl import threadpool_limits

import pool_bo
from pool_bo import GP, JITTER, NoisyPrior, fit_kernel, load, optimize, sobol_points

OUT = pool_bo.HERE.parent / "results" / "real_data_correlated"
NAMES = ("propeller", "propeller_peak", "agnp", "perovskite")


class CorrelatedPrior(NoisyPrior):
    """h = mu + sd * (C u), with u independent GPs sharing one kernel, so Cov(h) = (C C') x kernel."""

    def __init__(self, x, out, shared=True, restarts=2, rounds=3):
        self.k = out.shape[1]
        self.mu, self.sd = out.mean(0), np.where(out.std(0) > 1e-12, out.std(0), 1.0)
        z, n = (out - self.mu) / self.sd, len(x)
        self.C = np.eye(self.k)
        for r in range(rounds):
            u = solve_triangular(self.C, z.T, lower=True).T
            kernel = fit_kernel(x, u, restarts if r == 0 else 0)
            L = cholesky(kernel(x) + JITTER * np.eye(n), lower=True)
            B = (z.T @ cho_solve((L, True), z) + self.k * np.eye(self.k)) / (n + self.k)
            self.C = cholesky(B, lower=True)
        u = solve_triangular(self.C, z.T, lower=True).T
        self.gps = [GP(fit_kernel(x, u, 0))] * self.k
        self.noise_var = np.full(self.k, self.gps[0].kernel.k2.noise_level)

    def to_z(self, h):
        return np.linalg.solve(self.C, ((h - self.mu) / self.sd)[..., None])[..., 0]

    def to_h(self, z):
        return self.mu + self.sd * (z @ self.C.T)


class SharedPrior(NoisyPrior):
    def __init__(self, x, out, shared=True, restarts=2):
        super().__init__(x, out, True, restarts)


MODELS = {"shared": SharedPrior, "correlated": CorrelatedPrior}


class Refitting:
    """Swap the model that pool_bo.optimize refits at every step."""

    def __init__(self, model):
        self.model = model

    def __enter__(self):
        self.old, pool_bo.NoisyPrior = pool_bo.NoisyPrior, self.model

    def __exit__(self, *_):
        pool_bo.NoisyPrior = self.old


def run_trial(name, trial, seed=2026, initial=5, steps=30, samples=256):
    path = OUT / name / f"trial_{trial:02d}.npz"
    pool, t0 = load(name), time.time()
    # identical to pool_bo.run_trial
    rng = np.random.default_rng([seed, trial, zlib.crc32(name.encode())])
    start = rng.choice(len(pool.x), initial, replace=False)
    normals = [ndtri(np.clip(sobol_points(samples, pool.h.shape[1], int(q)), 1e-12, 1 - 1e-12))
               for q in rng.integers(0, 2 ** 31, steps)]
    old = np.load(pool_bo.OUT / name / f"trial_{trial:02d}.npz")
    assert (old["seen"][:, :initial] == start).all(), "not the stored trial"
    rec = {}
    with threadpool_limits(limits=1, user_api="blas"):
        for label, model in MODELS.items():
            fixed = model(pool.x, pool.h)
            arms = {"Composite": f"Composite, {label}", "Composite (fixed)": f"Composite, {label} (fixed)"}
            if label == "correlated":
                arms["BlackBox-Induced"] = "BlackBox-Induced, correlated"
            for arm, title in arms.items():
                with Refitting(model):
                    rec[title] = optimize(pool, arm, start, pool.h, pool.y, normals, fixed, None,
                                          np.random.default_rng([seed, trial, 7]))
    path.parent.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(path, arms=np.array(list(rec)), seen=np.array([v[0] for v in rec.values()]),
                        recommended=np.array([v[1] for v in rec.values()]), scaled=old["scaled"], initial=initial)
    return f"{name} {trial} {time.time() - t0:.0f}s"


def check():
    """Recover a known correlation, and round-trip the transform."""
    rng = np.random.default_rng(1)
    x = rng.uniform(-1, 1, (150, 2))
    kernel = fit_kernel(x, np.zeros((150, 1)), 0)
    u = np.linalg.cholesky(kernel(x)) @ rng.standard_normal((150, 2))
    h = np.array([3.0, -1.0]) + np.array([2.0, 0.1]) * (u @ np.array([[1, 0.9], [0, np.sqrt(1 - 0.81)]]))
    p = CorrelatedPrior(x, h)
    B = p.C @ p.C.T
    print("correlation, true 0.90, fitted:", round(B[0, 1] / np.sqrt(B[0, 0] * B[1, 1]), 3))
    print("round-trip error:", np.abs(p.to_h(p.to_z(h)) - h).max())


def summary():
    import summary as s
    rows, prac, tab = [], [], []
    for name in NAMES:
        a0, y0, _, _ = s.load(name)
        s.OUT, keep = OUT, s.OUT
        a1, y1, _, _ = s.load(name)
        s.OUT = keep
        arms = a0 + a1
        nauc = np.trapezoid(np.concatenate([y0, y1], 1), axis=2) / (y0.shape[2] - 1)
        v = {m: nauc[:, i] for i, m in enumerate(arms)}
        d = lambda p, q: s.pm(v[p] - v[q])  # noqa: E731
        rows.append(f"| {name} | {d('Composite (fixed)', 'BlackBox-Induced')} | "
                    f"{d('Composite, shared (fixed)', 'Composite (fixed)')} | "
                    f"{d('Composite, correlated (fixed)', 'Composite, shared (fixed)')} | "
                    f"{d('Composite, correlated (fixed)', 'BlackBox-Induced, correlated')} |")
        prac.append(f"| {name} | " + " | ".join(d(m, "BlackBox-GP") for m in
                    ("Composite", "Composite, shared", "Composite, correlated")) + " |")
        tab += [f"| {name} | {m} | {v[m].mean():.3f} |" for m in arms]
    text = "\n".join([
        "# Follow-up: correlated intermediates", "", "Chosen after seeing the main results. Rule: `real_data/PROTOCOL_CORRELATED.md`. "
        f"nAUC differences ± one standard error, {len(y1)} paired trials.", "", "## Fixed hyperparameters (decision rule)", "",
        "| problem | original: observing h | effect of sharing the kernel | effect of correlation | observing h, correlated model |",
        "|---|---|---|---|---|", *rows, "", "## Refitted, against the original BlackBox-GP", "",
        "| problem | separate GPs (original) | shared kernel | correlated |", "|---|---|---|---|", *prac, "",
        "## Leave-one-out error of the predicted score / its sd", "", "| problem | BlackBox-GP | separate GPs | shared kernel | correlated |",
        "|---|---|---|---|---|", *loo_rows(), "", "## nAUC of every method", "", "| problem | method | nAUC |", "|---|---|---|", *tab, ""])
    (OUT / "tables.md").write_text(text)
    print(text)


def loo_rows():
    for name in NAMES:
        p, cells = load(name), []
        for model, out in ((NoisyPrior, p.y[:, None]), (NoisyPrior, p.h), (SharedPrior, p.h), (CorrelatedPrior, p.h)):
            prior = model(p.x, out)
            z = prior.to_z(out)
            mean, sd = np.empty_like(z), np.empty_like(z)
            for j, g in enumerate(prior.gps):
                P = np.linalg.inv(g.K(p.x) + JITTER * np.eye(len(z)))
                sd[:, j], mean[:, j] = 1 / np.sqrt(np.diag(P)), z[:, j] - (P @ z[:, j]) / np.diag(P)
            f = prior.to_h(mean + sd * np.random.default_rng(0).standard_normal((4000, *z.shape)))
            f = (f[..., 0] if out is not p.h else p.score(f)).mean(0)
            cells.append(f"{np.sqrt(np.mean((f - p.y) ** 2)) / p.y.std():.2f}")
        yield f"| {name} | " + " | ".join(cells) + " |"


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["run", "check", "summary"])
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--trials", type=int, default=50)
    args = ap.parse_args()
    if args.cmd != "run":
        {"check": check, "summary": summary}[args.cmd]()
    else:
        todo = [(n, t) for n in NAMES for t in range(args.trials) if not (OUT / n / f"trial_{t:02d}.npz").exists()]
        with cf.ProcessPoolExecutor(args.jobs) as ex:
            for f in cf.as_completed([ex.submit(run_trial, *j) for j in todo]):
                print(f.result(), flush=True)
