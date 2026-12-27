"""Do the formulas in note/quantify.tex predict which benchmarks gain most?

Measured gain: the information channel, nAUC(Composite fixed) - nAUC(BlackBox-Induced),
already stored in results/applications_induced/split.json. No BO is run here.

Predictors, fixed before looking at any correlation:
  delta     PRIMARY. Delta(x) / Var f(x), averaged over x, n = 15 random points, with h
            drawn from the fitted prior, so the note's assumptions hold exactly
  leading   the leading-order term A^2 of the two-sided bound, same normalisation
  explained Var(M_H) / Var f(x), the upper bound on delta (what Composite explains)
  decision  value of recommending argmax M_H instead of argmax M_F, over the spread of f
and, on the real simulator instead of a prior draw:
  real_mse  drop in squared prediction error, over Var f

The posterior of h given scores uses the benchmark arm's own sampler (induced_bo.py).
The shampoo start variants are left out: they share one prior, so the predictors, which
assume a random design, cannot tell them apart.

    python predict_gain.py run --jobs 4   # resumable, one .npz per (config, prior)
    python predict_gain.py table
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.stats import spearmanr
from threadpoolctl import threadpool_limits

from extended_bo import CONFIGS, factory
from induced_bo import SCAN, InducedSampler, Prior
from single_objective_bo import sobol_points

RES = Path(__file__).resolve().parent.parent / "results"
OUT = RES / "predict_gain"
SKIP = {"shampoo/feasible-start", "shampoo/all-rejected-start"}
N, T, Q, S = 15, 256, 64, 60


def names():
    return [r["name"] for r in json.loads((RES / "applications_induced" / "split.json").read_text())
            if r["name"] not in SKIP]


def post_means(problem, prior, A, sd, Z, eps):
    """M_H(x) for each latent draw Z (s, n, k); eps (q, k) shared across draws."""
    mu = np.stack([Z[:, :, j] @ A[j] for j in range(prior.k)], -1)            # (s, T, k)
    return np.stack([problem.score(prior.to_h(m[None] + sd[None] * eps[:, None])).mean(0) for m in mu])


def one(problem, prior, scale, x, y, xt, Ztrue, ftrue, eps, rng):
    Ls = prior.chol(x)
    A, sd = prior.predictor(x, Ls, xt)
    F = InducedSampler(problem, prior, scale, rng).fit(x, y, Ls)
    Zs = F[np.linspace(0, len(F) - 1, S).astype(int)]
    a, b = (post_means(problem, prior, A, sd, Zs, e) for e in eps)            # independent halves
    delta = ((a - a.mean(0)) * (b - b.mean(0))).sum(0) / (S - 1)              # unbiased for MC noise
    MF = (a.mean(0) + b.mean(0)) / 2
    ta, tb = (post_means(problem, prior, A, sd, Ztrue[None], e)[0] for e in eps)
    MH = (ta + tb) / 2
    mu = np.stack([Zs[:, :, j] @ A[j] for j in range(prior.k)], -1)
    return dict(delta=delta.mean(), delta_direct=((ta - a.mean(0)) * (tb - b.mean(0))).mean(),
                mu=mu, decision=ftrue[MH.argmax()] - ftrue[MF.argmax()],
                decision_model=MH[MH.argmax()] - MH[MF.argmax()],
                mse_gain=((ftrue - MF) ** 2 - (ftrue - MH) ** 2).mean(), MHa=ta, MHb=tb)


def run(name, t, draws):
    path = OUT / name / f"prior_{t}.npz"
    if path.exists():
        return f"{path} (exists)"
    t0 = perf_counter()
    make, variant, _ = factory(name)
    seed = int(np.random.SeedSequence(2026).generate_state(30)[t])
    problem = make(variant, seed)
    rng = np.random.default_rng([seed, 11])
    d = problem.dimension
    with threadpool_limits(limits=1):
        xs = 2 * sobol_points(SCAN, d, int(rng.integers(2**32))) - 1
        hs, ys = problem.evaluate(xs)
        prior = Prior(xs, hs)
        tfit = perf_counter() - t0
        k = prior.k
        amp = np.array([np.sqrt(g.K(xs[:1])[0, 0]) for g in prior.gps])
        z = rng.standard_normal((40000, k))
        f = problem.score(prior.to_h(z * amp))
        var_f = f.var()
        c = (z * (f - f.mean())[:, None]).mean(0)                             # first Hermite coefficients
        pos = f[f > 0]
        scale_prior = float(pos.std()) if problem.gated and len(pos) > 1 else float(f.std())
        rows = []
        for r in range(draws):
            x = 2 * sobol_points(N, d, int(rng.integers(2**32))) - 1
            xt = 2 * sobol_points(T, d, int(rng.integers(2**32))) - 1
            eps = rng.standard_normal((2, Q, k))
            xx = np.vstack([x, xt])
            Zall = np.column_stack([np.linalg.cholesky(g.K(xx) + 1e-6 * np.eye(len(xx))) @ rng.standard_normal(len(xx))
                                    for g in prior.gps])
            fall = problem.score(prior.to_h(Zall))
            p = one(problem, prior, scale_prior or 1.0, x, fall[:N], xt, Zall[:N], fall[N:], eps, rng)
            lead = (p["mu"] / amp @ c).var(0, ddof=1).mean()
            hr, yr = problem.evaluate(xx)
            pos = ys[ys > 0]
            sc = float(pos.std()) if problem.gated and len(pos) > 1 else float(ys.std())
            q = one(problem, prior, sc or 1.0, x, yr[:N], xt, prior.to_z(hr[:N]), yr[N:], eps, rng)
            mean_f = f.mean()
            rows.append([p["delta"] / var_f, p["delta_direct"] / var_f, lead / var_f,
                         ((p["MHa"] - mean_f) * (p["MHb"] - mean_f)).mean() / var_f,
                         p["decision_model"] / (fall[N:].max() - np.median(fall[N:]) or np.nan),
                         q["mse_gain"] / ys.var(), q["decision"] / (yr[N:].max() - np.median(yr[N:]))])
    path.parent.mkdir(parents=True, exist_ok=True)
    np.savez(path, rows=np.array(rows), pass_prior=float((f > 0).mean()), pass_real=float((ys > 0).mean()))
    return f"{name} prior {t}: fit {tfit:.0f}s, total {perf_counter() - t0:.0f}s"


COLS = ("delta", "delta_direct", "leading", "explained", "decision", "real_mse", "real_decision")


def table():
    split = {r["name"]: r for r in json.loads((RES / "applications_induced" / "split.json").read_text())}
    rows = []
    for n in names():
        files = sorted((OUT / n).glob("prior_*.npz"))
        if not files:
            continue
        V = np.concatenate([np.load(f)["rows"] for f in files])
        rows.append((n, split[n]["info"][0], split[n]["info"][1], np.nanmean(V, 0),
                     np.nanstd(V, 0, ddof=1) / np.sqrt(len(V)), len(V)))
    rows.sort(key=lambda r: -r[1])
    out = [f"| benchmark | measured gain (nAUC) | " + " | ".join(COLS) + " | draws |", "|---" * (len(COLS) + 3) + "|"]
    for n, g, gs, m, s, c in rows:
        out.append(f"| {n} | {g:+.3f} ± {gs:.3f} | " + " | ".join(f"{a:+.3f} ± {b:.3f}" for a, b in zip(m, s)) + f" | {c} |")
    g = np.array([r[1] for r in rows])
    M = np.array([r[3] for r in rows])
    main = np.array(["/" not in r[0] for r in rows])
    rng = np.random.default_rng(0)
    out += ["", "| predictor | Spearman, all | 95% bootstrap | Spearman, ten default configurations |", "|---|---|---|---|"]
    for j, col in enumerate(COLS):
        bs = [spearmanr(g[i], M[i, j])[0] for i in rng.integers(0, len(g), (2000, len(g)))]
        lo, hi = np.nanpercentile(bs, [2.5, 97.5])
        out.append(f"| {col} | {spearmanr(g, M[:, j])[0]:+.2f} | [{lo:+.2f}, {hi:+.2f}] | {spearmanr(g[main], M[main, j])[0]:+.2f} |")
    (OUT / "table.md").write_text("\n".join(out) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--only", nargs="+")
    ap.add_argument("--priors", type=int, default=4)
    ap.add_argument("--draws", type=int, default=4)
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    if a.cmd == "table":
        table()
    else:
        jobs = [(n, t) for t in range(a.priors) for n in (a.only or names())]
        with cf.ProcessPoolExecutor(a.jobs) as ex:
            for f in cf.as_completed([ex.submit(run, n, t, a.draws) for n, t in jobs]):
                print(f.result(), flush=True)
