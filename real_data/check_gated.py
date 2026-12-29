"""Exact BlackBox-Induced sampler against brute force on the two pass/fail pools: two designs,
one passing and one failing, or both failing.  Prints the largest gap in posterior sd."""

import numpy as np

import pool_bo as pb
from exact_induced import ExactSampler

for name in ("agnw", "concrete"):
    p = pb.load(name)
    prior, rng = pb.NoisyPrior(p.x, p.h), np.random.default_rng(0)
    d = ((p.x[:, None] - p.x[None]) ** 2).sum(-1) + 1e9 * np.eye(len(p.x))
    for case, want in {"pass, fail": (True, False), "fail, fail": (False, False)}.items():
        ok = p.y > 0
        pairs = d + 1e9 * ((ok[:, None] != want[0]) | (ok[None] != want[1]))
        s = np.array(np.unravel_index(pairs.argmin(), d.shape))
        Ls, y = prior.chol(p.x[s]), p.y[s]
        kept = []
        for _ in range(30):
            h = prior.to_h(np.stack([rng.standard_normal((250_000, 2)) @ L.T for L in Ls], -1))
            f = p.score(h)
            kept.append(h[np.where(y == 0, f == 0, np.abs(f - y) < 0.02 * p.h[:, 0].std()).all(1)])
        B = prior.to_z(np.concatenate(kept))
        E = np.array([ExactSampler(p, p.rule, prior, np.random.default_rng(r), slices=40, gibbs=4).fit(p.x[s], y, Ls)
                      for r in range(12)]).reshape(-1, 2, 2)
        gap = np.abs(B.mean(0) - E.mean(0)) / B.std(0).clip(0.05)
        free = B.std(0) > 0.05            # the passing score itself is fixed, up to the brute-force tolerance
        spread = np.abs(E.std(0) / B.std(0) - 1)[free]
        print(f"{name:9s} {case}: {len(B)} brute-force draws, gap in mean {gap.max():.3f}, in sd {spread.max():.3f}")
