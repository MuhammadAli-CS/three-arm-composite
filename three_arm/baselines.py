"""Extra black-box baselines that observe only the reported score y.

    GPCArm   GP classifier on the pass/fail label 1{y == f_feasible}.  Its
             acquisition is the probability of passing, which is what EI on
             y reduces to while no feasible point has been seen.  It answers
             "is BlackBox-GP a straw man because a regression GP is the wrong
             model for a 0/1 response?": a model with the right likelihood
             still sees only labels, never the margin of a violation.

Laplace approximation with a logistic link and a Matern-5/2 ARD kernel.  The
lengthscales come from a regression GP fitted to the labels; the outputscale is
picked from a small grid by the Laplace evidence.  Predictions are
differentiable in x so the shared acquisition refinement works unchanged.
"""

from __future__ import annotations

import math

import torch
from botorch.fit import fit_gpytorch_mll
from botorch.models import SingleTaskGP
from gpytorch.mlls import ExactMarginalLogLikelihood

DTYPE = torch.double


def matern52(X1, X2, ls):
    A, B = X1 / ls, X2 / ls
    d2 = (A * A).sum(-1, keepdim=True) - 2.0 * A @ B.transpose(-1, -2) + (B * B).sum(-1).unsqueeze(-2)
    r = d2.clamp_min(1e-30).sqrt() * math.sqrt(5.0)
    return (1.0 + r + r * r / 3.0) * torch.exp(-r)


class LaplaceGPC:
    def __init__(self, X, labels, ls, outputscale, jitter=1e-6, iters=50):
        self.X, self.ls, self.s2 = X, ls, outputscale
        n = len(X)
        K = outputscale * matern52(X, X, ls) + jitter * torch.eye(n, dtype=DTYPE)
        f = torch.zeros(n, dtype=DTYPE)
        t = labels.to(DTYPE)
        for _ in range(iters):                      # Newton, GPML alg. 3.1
            pi = torch.sigmoid(f)
            W = pi * (1 - pi)
            sW = W.sqrt()
            B = torch.eye(n, dtype=DTYPE) + sW[:, None] * K * sW[None, :]
            L = torch.linalg.cholesky(B)
            b = W * f + (t - pi)
            a = b - sW * torch.cholesky_solve((sW * (K @ b)).unsqueeze(-1), L).squeeze(-1)
            f_new = K @ a
            if (f_new - f).abs().max() < 1e-8:
                f = f_new
                break
            f = f_new
        pi = torch.sigmoid(f)
        W = pi * (1 - pi)
        self.sW = W.sqrt()
        B = torch.eye(n, dtype=DTYPE) + self.sW[:, None] * K * self.sW[None, :]
        self.L = torch.linalg.cholesky(B)
        self.grad = t - pi
        self.log_evidence = (-0.5 * (f @ torch.linalg.solve(K, f))
                             + torch.nn.functional.logsigmoid((2 * t - 1) * f).sum()
                             - torch.log(torch.diagonal(self.L)).sum()).item()

    def prob(self, Xc):
        Ks = self.s2 * matern52(self.X, Xc, self.ls)          # (n, m)
        mean = self.grad @ Ks
        v = torch.cholesky_solve(self.sW[:, None] * Ks, self.L)
        var = (self.s2 - (self.sW[:, None] * Ks * v).sum(0)).clamp_min(1e-12)
        # probit approximation to the logistic-Gaussian integral
        return torch.sigmoid(mean / torch.sqrt(1.0 + math.pi * var / 8.0))


class GPCArm:
    """For the minimised constraint family: pass means y == 0."""
    name = "gpc"

    def __init__(self, problem):
        self.problem = problem

    def fit(self, X, H, y):
        del H
        labels = (y <= 0.0).to(DTYPE)
        reg = SingleTaskGP(X, labels.unsqueeze(-1))
        try:
            fit_gpytorch_mll(ExactMarginalLogLikelihood(reg.likelihood, reg))
        except Exception:
            pass
        ls = reg.covar_module.base_kernel.lengthscale.detach().reshape(-1).clamp(0.05, 4.0)
        best = None
        for s2 in (1.0, 4.0, 16.0):
            m = LaplaceGPC(X, labels, ls, s2)
            if best is None or m.log_evidence > best.log_evidence:
                best = m
        self.model = best

    def prepare_samples(self, n: int, seed: int):
        self.n = n

    def sample_f(self, Xc):
        # EI on f = 1 - pass with incumbent 1 equals P(pass); a constant sample
        # row reproduces it through the shared log-EI.
        return (1.0 - self.model.prob(Xc)).unsqueeze(0).expand(self.n, -1)

    def diagnostics(self):
        return {}
