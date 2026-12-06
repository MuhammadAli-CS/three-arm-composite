"""Multiple-constraint problems: g(y) = prod_i 1(y_i <= a_i), and its soft version.

The ICML story pairs Proposition 1 (where composite modelling cannot help) with
practical families where it helps a lot.  This is the "meet several specs at
once" family:

    feasibility      f(x) = 1 - prod_i 1(h_i(x) <= a_i)                (tau = 0)
    soft / staged    f(x) = 1 - prod_i sigmoid((a_i - h_i(x)) / tau)  (tau > 0)

minimised, so f = 0 means every constraint is met.  The soft version is the
manufacturing bullet, prod_i logistic(y_i): every stage must go right, and as
tau -> 0 it becomes the hard feasibility problem.  One family, two bullets.

Why the hard version is the extreme case for the existing theory.  The note's
plateau result says composite helps when g is flat at its optimum, because an
accurate model of h then resolves what y cannot.  Here g is flat EVERYWHERE:
on the infeasible region y = 1 whatever the margin of violation, so a model of
y alone receives no signal pointing toward the feasible set, while each h_i
still says how far, and in which direction, its own constraint is violated.
The destroyed information is not resolution at the optimum but the search
signal that leads there.

Knobs
    I      number of constraints (k = I intermediates)
    rho    fraction of the domain that is feasible, calibrated on a Sobol
           reference set, so problems are equally hard for random search
    dep    "full": every h_i depends on all of x;  "sub": h_i depends only on
           its own disjoint block of coordinates (a stage depends on its own
           settings), which is the manufacturing structure
    tau    softness; 0 is the indicator

Each h_i is a random-Fourier-feature GP draw from the same generator the rest
of the repo uses, so the inner function is never a confound.

Problem names:  feas_I{I}_r{rho%}_{dep}            e.g. feas_I2_r1_sub
                soft_I{I}_r{rho%}_{dep}_t{tau}     e.g. soft_I2_r1_sub_t0.3
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import List

import torch
from torch.quasirandom import SobolEngine

from three_arm.test_functions import DTYPE, RFFDraw, _CHUNK

_NAME = re.compile(r"^(feas|soft)_I(\d+)_r([0-9.]+)_(full|sub)(?:_t([0-9.]+))?$")


@dataclass
class _Outer:
    """Just enough of test_functions.OuterMap for the run harness."""
    k: int
    kind: str = "lossy"
    moves: tuple = ()     # no level-set moves; the latent arm relies on ESS alone


class _BlockDraw:
    """An RFF draw that reads only the coordinates in ``dims``."""

    def __init__(self, dims: List[int], lengthscale: float, seed: int, kernel: str):
        self.dims = dims
        self.draw = RFFDraw(len(dims), lengthscale, seed=seed, kernel=kernel)

    def __call__(self, X: torch.Tensor) -> torch.Tensor:
        return self.draw(X[..., self.dims])


def parse(name: str):
    m = _NAME.match(name)
    if not m:
        raise ValueError(f"not a constraint problem name: {name}")
    kind, I, rho, dep, tau = m.groups()
    tau = 0.0 if kind == "feas" else float(tau)
    if kind == "soft" and tau <= 0:
        raise ValueError("soft problems need _t<tau> with tau > 0")
    return int(I), float(rho) / 100.0, dep, tau


def is_constraint_problem(name: str) -> bool:
    return bool(_NAME.match(name))


class ConstraintProblem:
    """Same interface as test_functions.Problem: h, g, f, f_min, d, outer.k."""

    def __init__(self, name: str, d: int = 6, lengthscale: float = 0.5,
                 draw_seed: int = 0, n_ref: int = 1 << 17, kernel: str = "matern"):
        I, rho, dep, tau = parse(name)
        if dep == "sub" and d < I:
            raise ValueError(f"{name}: need d >= I for disjoint blocks")
        self.name, self.d, self.lengthscale, self.kernel = name, d, lengthscale, kernel
        self.I, self.rho, self.dep, self.tau = I, rho, dep, tau
        self.outer = _Outer(k=I)

        blocks = ([list(range(d))] * I if dep == "full"
                  else [list(b) for b in torch.arange(d).tensor_split(I)])
        self.blocks = blocks
        self.draws = [_BlockDraw(b, lengthscale, seed=1000 * draw_seed + 500 + j, kernel=kernel)
                      for j, b in enumerate(blocks)]

        ref = SobolEngine(d, scramble=True, seed=4242).draw(n_ref).to(DTYPE)
        Href = self._h_chunked(ref)
        self.a = self._calibrate(Href, rho)
        feas = (Href <= self.a).all(-1)
        self.rho_ref = feas.double().mean().item()
        if feas.sum() == 0:
            raise RuntimeError(f"{name}: no feasible reference point; raise rho")
        self.f_min = 0.0 if tau == 0 else self._soft_min(ref, Href)

    # calibration -------------------------------------------------------------
    def _calibrate(self, Href: torch.Tensor, rho: float) -> torch.Tensor:
        """Thresholds with equal marginal pass rate p and joint pass rate rho.

        With disjoint blocks the constraints are independent under uniform x,
        so p = rho^(1/I) is exact up to reference sampling.  With full
        dependence they are not, so p is found by bisection on the joint rate.
        """
        def thresholds(p):
            return torch.stack([torch.quantile(Href[:, j], p) for j in range(self.I)])

        def joint(p):
            return (Href <= thresholds(p)).all(-1).double().mean().item()

        p = rho ** (1.0 / self.I)
        if self.dep == "full":
            lo, hi = rho, 1.0
            for _ in range(40):
                p = 0.5 * (lo + hi)
                lo, hi = (p, hi) if joint(p) < rho else (lo, p)
            p = hi
        return thresholds(p)

    def _soft_min(self, ref, Href) -> float:
        """min f for the soft problem: best reference point, then polished."""
        with torch.no_grad():
            vals = self.g(Href)
        X = ref[vals.argsort()[:20]].clone().requires_grad_(True)
        opt = torch.optim.Adam([X], lr=0.01)
        for _ in range(300):
            opt.zero_grad()
            self.f(X).sum().backward()
            opt.step()
            with torch.no_grad():
                X.clamp_(0.0, 1.0)
        with torch.no_grad():
            return min(vals.min().item(), self.f(X).min().item())

    # oracle ------------------------------------------------------------------
    def _h_chunked(self, X):
        return torch.cat([self.h(X[i:i + _CHUNK]) for i in range(0, len(X), _CHUNK)])

    def h(self, X: torch.Tensor) -> torch.Tensor:
        return torch.stack([dr(X) for dr in self.draws], dim=-1)

    def g(self, H: torch.Tensor) -> torch.Tensor:
        if self.tau == 0:
            return 1.0 - (H <= self.a).all(-1).to(H.dtype)
        return 1.0 - torch.sigmoid((self.a - H) / self.tau).prod(-1)

    def f(self, X: torch.Tensor) -> torch.Tensor:
        return self.g(self.h(X))

    def feasible(self, H: torch.Tensor) -> torch.Tensor:
        return (H <= self.a).all(-1)

    # known prior (only exact for dep="full" with an RBF draw) ----------------
    @property
    def prior_means(self) -> List[float]:
        return [dr.draw.prior_mean for dr in self.draws]

    @property
    def prior_vars(self) -> List[float]:
        return [dr.draw.prior_var for dr in self.draws]

    def describe(self) -> str:
        blocks = "all of x" if self.dep == "full" else f"blocks {[len(b) for b in self.blocks]}"
        soft = "indicator" if self.tau == 0 else f"sigmoid, tau={self.tau:g}"
        return (f"{self.name}: I={self.I} constraints ({soft}), each on {blocks}, "
                f"feasible fraction {self.rho_ref:.4f} (target {self.rho:g})")
