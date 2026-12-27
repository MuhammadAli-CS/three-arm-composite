"""One-step gain near the optimum, against measured benchmark gains.
The plan, fixed in advance, is results/predict_step/PROTOCOL.md.

    python predict_step.py run --jobs 4   # resumable
    python predict_step.py table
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

from extended_bo import factory
from induced_bo import SCAN, InducedSampler, Prior
from predict_gain import RES, names
from single_objective_bo import sobol_points

OUT = RES / "predict_step"
NS, T, S, QF, QH = (5, 15, 30), 512, 40, 64, 1024
COLS = ("model", "plugin", "realised")


def ei(problem, prior, A, sd, Z, eps, b):
    """E[(f - b)^+ | Z] at the candidates, averaged over latent draws Z (s, n, k)."""
    tot = np.zeros(len(sd))
    for z in Z:
        mu = np.column_stack([z[:, j] @ A[j] for j in range(prior.k)])
        tot += np.maximum(problem.score(prior.to_h(mu[None] + sd[None] * eps[:, None])) - b, 0).mean(0)
    return tot / len(Z)


def step(problem, prior, scale, x, y, xc, ztrue, fc, rng):
    """Returns EI_H(x_H) - EI_H(x_F) and the realised difference in improvement."""
    b, k = y.max(), prior.k
    Ls = prior.chol(x)
    A, sd = prior.predictor(x, Ls, xc)
    F = InducedSampler(problem, prior, scale, rng).fit(x, y, Ls)
    Zs = F[np.linspace(0, len(F) - 1, S).astype(int)]
    xF = ei(problem, prior, A, sd, Zs, rng.standard_normal((QF, k)), b).argmax()
    pick, value = (ei(problem, prior, A, sd, ztrue[None], rng.standard_normal((QH, k)), b) for _ in range(2))
    xH = pick.argmax()                                    # chosen and valued with independent normals
    imp = np.maximum(fc - b, 0)
    return value[xH] - value[xF], imp[xH] - imp[xF]


def run(name, t, draws):
    path = OUT / name / f"prior_{t}.npz"
    if path.exists():
        return f"{path} (exists)"
    t0 = perf_counter()
    make, variant, _ = factory(name)
    seed = int(np.random.SeedSequence(2026).generate_state(30)[t])
    problem = make(variant, seed)
    rng = np.random.default_rng([seed, 23])
    d = problem.dimension
    sob = lambda n: 2 * sobol_points(n, d, int(rng.integers(2**32))) - 1
    spread = lambda f: f.max() - np.median(f)
    scl = lambda f: (float(f[f > 0].std()) if problem.gated and (f > 0).sum() > 1 else float(f.std())) or 1.0
    rows = []
    with threadpool_limits(limits=1):
        xs = sob(SCAN)
        hs, ys = problem.evaluate(xs)
        prior = Prior(xs, hs)
        amp = np.array([np.sqrt(g.K(xs[:1])[0, 0]) for g in prior.gps])
        fprior = problem.score(prior.to_h(rng.standard_normal((40000, prior.k)) * amp))
        for r in range(draws):
            x, xc = sob(max(NS)), sob(T)
            xx = np.vstack([x, xc])
            Z = np.column_stack([np.linalg.cholesky(g.K(xx) + 1e-6 * np.eye(len(xx))) @ rng.standard_normal(len(xx))
                                 for g in prior.gps])
            f = problem.score(prior.to_h(Z))
            hr, fr = problem.evaluate(xx)
            zr, m = prior.to_z(hr), max(NS)
            for n in NS:
                g, _ = step(problem, prior, scl(fprior), x[:n], f[:n], xc, Z[:n], f[m:], rng)
                gp, gr = step(problem, prior, scl(ys), x[:n], fr[:n], xc, zr[:n], fr[m:], rng)
                sp, sr = spread(f[m:]), spread(fr[m:])
                rows.append([r, n, g / sp if sp > 0 else np.nan, gp / sr, gr / sr])
    path.parent.mkdir(parents=True, exist_ok=True)
    np.savez(path, rows=np.array(rows))
    return f"{name} prior {t}: {perf_counter() - t0:.0f}s"


def table():
    split = {r["name"]: r for r in json.loads((RES / "applications_induced" / "split.json").read_text())}
    rows = []
    for n in names():
        files = sorted((OUT / n).glob("prior_*.npz"))
        assert len(files) == 4, n
        per = []                                          # one row per design, averaged over n
        for f in files:
            R = np.load(f)["rows"]
            per += [np.nanmean(R[R[:, 0] == r, 2:], 0) for r in np.unique(R[:, 0])]
        per = np.array(per)
        ok = np.isfinite(per).sum(0)
        rows.append((n, split[n]["info"], np.nanmean(per, 0), np.nanstd(per, 0, ddof=1) / np.sqrt(ok), ok.min()))
    rows.sort(key=lambda r: -r[1][0])
    out = ["| setting | measured gain (nAUC) | " + " | ".join(COLS) + " | designs |", "|---|---|---|---|---|---|"]
    for n, g, m, s, c in rows:
        out.append(f"| {n} | {g[0]:+.3f} ± {g[1]:.3f} | " + " | ".join(f"{a:+.3f} ± {b:.3f}" for a, b in zip(m, s)) + f" | {c} |")
    g = np.array([r[1][0] for r in rows])
    M = np.array([r[2] for r in rows])
    fam = np.array([r[0].split("/")[0] for r in rows])
    nc = np.flatnonzero(fam != "dryer_energy")
    fams = np.unique(fam[nc])
    rng = np.random.default_rng(0)
    out += ["", "| predictor | Spearman, 15 settings | 95% family bootstrap | Spearman, all 18 | meets criterion |", "|---|---|---|---|---|"]
    for j, col in enumerate(COLS):
        rho = spearmanr(g[nc], M[nc, j])[0]
        bs = []
        for _ in range(4000):
            i = np.concatenate([nc[fam[nc] == q] for q in rng.choice(fams, len(fams))])
            bs.append(spearmanr(g[i], M[i, j])[0])
        lo, hi = np.nanpercentile(bs, [2.5, 97.5])
        out.append(f"| {col} | {rho:+.2f} | [{lo:+.2f}, {hi:+.2f}] | {spearmanr(g, M[:, j])[0]:+.2f} | "
                   f"{'yes' if rho >= 0.6 and lo > 0 else 'no'} |")
    (OUT / "table.md").write_text("\n".join(out) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--only", nargs="+")
    ap.add_argument("--priors", type=int, default=4)
    ap.add_argument("--draws", type=int, default=6)
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    if a.cmd == "table":
        table()
    else:
        jobs = [(n, t) for t in range(a.priors) for n in (a.only or names())]
        with cf.ProcessPoolExecutor(a.jobs) as ex:
            for f in cf.as_completed([ex.submit(run, n, t, a.draws) for n, t in jobs]):
                print(f.result(), flush=True)
