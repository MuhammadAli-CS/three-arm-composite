"""BlackBox-Induced with exact observations on the binding problems (BindingProblem).

LatentArm assumes noise 1e-2 on y; this one conditions on y exactly with the sampler of
applications/exact_induced.py.  y = h0 where h1 <= a and M elsewhere, so a passing point
fixes h0 and says h1 <= a, and a failing one says only h1 > a."""
import sys
from pathlib import Path

import numpy as np
import torch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "applications"))
from exact_induced import INF, Box, ExactSampler  # noqa: E402

from three_arm.arms import KnownPrior, LatentArm  # noqa: E402
from three_arm.test_functions import DTYPE  # noqa: E402


class _Score:
    """The gated score with 0 for a rejected point, as exact_induced's Box expects."""

    def __init__(self, a):
        self.a = a

    def score(self, h):
        return np.where(h[..., 1] <= self.a, h[..., 0], 0.0)


class _Prior:
    def __init__(self, p):
        self.mu, self.sd, self.k = p.m.numpy(), p.v.sqrt().numpy(), p.k

    def to_h(self, z):
        return self.mu + self.sd * z


class ExactLatentArm(LatentArm):
    name = "latent_exact"

    def __init__(self, problem, slices=40, gibbs=4, seed=0):
        self.problem, self.outer, self.stats = problem, problem.outer, {}
        self.prior = KnownPrior.from_problem(problem)
        a = float(problem.a)
        self.sampler = ExactSampler(_Score(a), Box(2, {1: (-INF, a)}), _Prior(self.prior),
                                    np.random.default_rng(seed), slices=slices, gibbs=gibbs)

    def fit(self, X, H, y):
        del H
        self.X, self.L = X, self.prior.unit_chol(X)
        score = np.where(y.numpy() == self.problem.M, 0.0, y.numpy())
        L = self.L.numpy()
        z = self.sampler.fit(X.numpy(), score, [L, L])
        self.F = torch.as_tensor(self.sampler.prior.to_h(z), dtype=DTYPE)
