"""Added after seeing the results: why Composite does or doesn't help.  Leave-one-out predictions of
the score from each fixed model, with the whole pool as data."""

import numpy as np

from pool_bo import NoisyPrior
from problems import PROBLEMS


def loo(prior, x, z):
    """Leave-one-out mean and sd of each noisy output, standardized."""
    mean, sd = np.empty_like(z), np.empty_like(z)
    for j, g in enumerate(prior.gps):
        P = np.linalg.inv(g.K(x) + 1e-6 * np.eye(len(x)))
        sd[:, j] = 1 / np.sqrt(np.diag(P))
        mean[:, j] = z[:, j] - (P @ z[:, j]) / np.diag(P)
    return mean, sd


rng = np.random.default_rng(0)
print("| problem | error of predicted score / sd, BlackBox-GP | Composite | predicted sd / actual error, BlackBox-GP | Composite | largest correlation between residuals of two intermediates |")
print("|---|---|---|---|---|---|")
for name in ("agnp", "perovskite", "perovskite_log", "propeller", "propeller_peak"):
    p = PROBLEMS[name]()
    out = []
    for composite in (False, True):
        prior = NoisyPrior(p.x, p.h if composite else p.y[:, None])
        z = prior.to_z(p.h if composite else p.y[:, None])
        m, s = loo(prior, p.x, z)
        f = prior.to_h(m + s * rng.standard_normal((4000, *m.shape)))
        f = p.score(f) if composite else f[..., 0]
        err = np.sqrt(np.mean((f.mean(0) - p.y) ** 2))
        out.append((err / p.y.std(), np.sqrt(np.mean(f.var(0))) / err))
        if composite:
            c = np.corrcoef(((z - m) / s).T) - np.eye(p.h.shape[1])
            c = c.flat[np.abs(c).argmax()]
    print(f"| {name} | {out[0][0]:.2f} | {out[1][0]:.2f} | {out[0][1]:.2f} | {out[1][1]:.2f} | {c:+.2f} |")
