"""PassValue baseline on the pass/fail pools, paired with the stored trials.  See PROTOCOL_PASSVALUE.md.

    python passvalue.py run      # results/real_data_passvalue/<pool>.npz
    python passvalue.py table
"""

import concurrent.futures as cf
import sys

import numpy as np

import pool_bo as b
import summary as s
from sklearn.gaussian_process import GaussianProcessClassifier
from sklearn.gaussian_process.kernels import ConstantKernel, Matern
from scipy.stats import norm

OUT = b.OUT.parent / "real_data_passvalue"
NAMES, TRIALS, STEPS = ("agnw", "concrete"), 100, 30


def propose(x, y, xc):
    """Index into xc: P(pass) from a GP classifier times EI from a GP on passing scores."""
    passed = y > 0
    if not passed.any():
        return int(np.argmax(((xc[:, None] - x[None]) ** 2).sum(-1).min(1)))
    p = np.ones(len(xc))
    if not passed.all():
        kernel = ConstantKernel(1.0, (0.05, 20.0)) * Matern(np.full(x.shape[1], 0.65), (0.12, 4.0), nu=2.5)
        p = GaussianProcessClassifier(kernel, n_restarts_optimizer=1, random_state=0).fit(x, passed).predict_proba(xc)[:, 1]
    if passed.sum() < 2:
        return int(np.argmax(p))
    xp, v = x[passed], y[passed, None]
    prior = b.NoisyPrior(xp, v, False, 1)
    A, sd = prior.predictor(xp, prior.chol(xp), xc)
    mu = prior.to_z(v)[:, 0] @ A[0]
    sd = np.sqrt(sd[:, 0] ** 2 + prior.noise_var[0])
    gap = mu - prior.to_z(v).max()
    return int(np.argmax(p * (gap * norm.cdf(gap / sd) + sd * norm.pdf(gap / sd))))


def trial(name, t):
    pool, d = b.load(name), np.load(b.OUT / name / f"trial_{t:02d}.npz")
    starts = d["seen"][:, :int(d["initial"])]
    assert (starts == starts[0]).all()
    seen = list(starts[0])
    with b.threadpool_limits(limits=1, user_api="blas"):
        for _ in range(STEPS):
            rest = np.setdiff1d(np.arange(len(pool.x)), seen)
            seen.append(int(rest[propose(pool.x[seen], pool.y[seen], pool.x[rest])]))
    assert len(set(seen)) == len(seen)
    return seen


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    with cf.ProcessPoolExecutor(4) as ex:
        for name in NAMES:
            np.savez_compressed(OUT / f"{name}.npz", seen=np.array(list(ex.map(trial, [name] * TRIALS, range(TRIALS)))))


def table():
    out = ["# Pass/fail baseline, added after the first results", "", "Rule: `real_data/PROTOCOL_PASSVALUE.md`. "
           "± is one standard error over 100 paired trials, which differ only in starting designs."]
    for name in NAMES:
        d = [np.load(b.OUT / name / f"trial_{t:02d}.npz") for t in range(TRIALS)]
        scaled, n0, arms = d[0]["scaled"], int(d[0]["initial"]), d[0]["arms"].tolist() + ["PassValue"]
        seen = np.concatenate([[v["seen"] for v in d], np.load(OUT / f"{name}.npz")["seen"][:, None]], 1)
        v = scaled[seen]
        y = np.maximum.accumulate(v, 2)[..., n0 - 1:]
        assert np.allclose(y[:, :-1], [scaled[q["recommended"]] for q in d])
        low = scaled[scaled > 0].min()
        area = lambda c: np.trapezoid(c, axis=2) / (c.shape[2] - 1)  # noqa: E731
        a, w = area(y), area(np.where(y > 0, (y - low) / (1 - low), 0))
        at = {m: i for i, m in enumerate(arms)}
        first = np.where((v > 0).any(2), (v > 0).argmax(2) + 1, v.shape[2] + 1)

        def rows(title, pairs):
            r = ["", f"| {title} | compares | nAUC (primary) | nAUC among passing designs |", "|---|---|---|---|"]
            return r + [f"| {k} | {p} − {q} | {s.pm(a[:, at[p]] - a[:, at[q]])} | {s.pm(w[:, at[p]] - w[:, at[q]])} |"
                        for k, p, q in pairs]

        C, B, CF, BF, I, P, R = ("Composite", "BlackBox-GP", "Composite (fixed)", "BlackBox-GP (fixed)",
                                 "BlackBox-Induced", "PassValue", "Random")
        out += ["", f"## {name}"]
        out += rows("new baseline", [("Composite against it", C, P), ("it against random", P, R), ("it against BlackBox-GP", P, B)])
        out += rows("rows that add up (fixed hyperparameters)", [("seeing h", CF, I), ("knowing g", I, BF), ("sum of the two", CF, BF)])
        out += rows("from fixed to refitted", [("total, fixed", CF, BF), ("plus: refitting Composite", C, CF),
                                               ("minus: refitting BlackBox-GP", B, BF), ("total, refitted", C, B)])
        out += ["", "| method | nAUC | nAUC among passing | found the best | mean experiments to first pass |", "|---|---|---|---|---|"]
        out += [f"| {m} | {a[:, i].mean():.3f} | {w[:, i].mean():.3f} | {(seen[:, i] == scaled.argmax()).any(1).mean():.0%} | "
                f"{first[:, i].mean():.1f} |" for m, i in at.items()]
    text = "\n".join(out) + "\n"
    (OUT / "tables.md").write_text(text)
    print(text)


if __name__ == "__main__":
    {"run": run, "table": table}[sys.argv[1]]()
