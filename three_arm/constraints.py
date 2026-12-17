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
    p      (alternative to rho, names with _p) each constraint's own pass rate,
           so adding a constraint makes the problem rarer (joint rate ~ p^I)
           instead of loosening every constraint
    dep    "full": every h_i depends on all of x;  "sub": h_i depends only on
           its own disjoint block of coordinates (a stage depends on its own
           settings), which is the manufacturing structure;  "rot": h_i is a
           draw on its own random subspace of the same dimension as its "sub"
           block, so each constraint is exactly as hard as in "sub" but the
           subspaces overlap and are not axis-aligned (the matched control
           for sub vs full)
    tau    softness; 0 is the indicator

Each h_i is a random-Fourier-feature GP draw from the same generator the rest
of the repo uses, so the inner function is never a confound.

Problem names:  feas_I{I}_r{rho%}_{dep}            e.g. feas_I2_r1_sub
                feas_I{I}_p{p%}_{dep}              e.g. feas_I3_p20_full
                soft_I{I}_r{rho%}_{dep}_t{tau}     e.g. soft_I2_r1_sub_t0.3
                obj_I{I}_r{rho%}_full_c{c}         e.g. obj_I2_r1_full_c0.8

Constrained optimisation with a competing objective (obj_*).  Minimise h_0
subject to h_i <= a_i, reported as the gated score
    f(x) = h_0(x)  if every constraint holds,   M  otherwise,
with M the largest h_0 on the reference set (a rejected design is worse than
any accepted one and carries no margin).  The constraints are
    h_i = -c h_0 + sqrt(1 - c^2) z_i,
with z_i independent draws, so each h_i is still a unit-variance GP draw and c
sets how strongly a lower (better) h_0 pushes h_i up toward violation.  c = 0
is the non-competing control; Spearman rho(-h_0, feasible) < 0 for c > 0.
"""

from __future__ import annotations

import json
import math
import re
from pathlib import Path
from dataclasses import dataclass
from typing import List

import torch
from torch.quasirandom import SobolEngine

from three_arm.test_functions import DTYPE, RFFDraw, _CHUNK

_NAME = re.compile(r"^(feas|soft)_I(\d+)_(r|p)([0-9.]+)_(full|sub|rot)(?:_t([0-9.]+))?$")
_OBJ = re.compile(r"^obj_I(\d+)_r([0-9.]+)_full_c([0-9.]+)$")
_SEEDS = Path(__file__).with_name("bind_seeds.json")
_BIND = re.compile(r"^bind_I1_r([0-9.]+)_(in|out|slack|never)$")


@dataclass
class _Outer:
    """Just enough of test_functions.OuterMap for the run harness."""
    k: int
    kind: str = "lossy"
    moves: tuple = ()     # no level-set moves; the latent arm relies on ESS alone


class _ProjDraw:
    """An RFF draw on the projection z = X @ P, P a (d, b) matrix with orthonormal columns."""

    def __init__(self, P: torch.Tensor, lengthscale: float, seed: int, kernel: str):
        self.P = P
        self.draw = RFFDraw(P.shape[1], lengthscale, seed=seed, kernel=kernel)

    def __call__(self, X: torch.Tensor) -> torch.Tensor:
        return self.draw(X @ self.P)


def _random_frame(d: int, b: int, seed: int) -> torch.Tensor:
    """A uniformly random (d, b) matrix with orthonormal columns."""
    gen = torch.Generator().manual_seed(seed)
    Q, R = torch.linalg.qr(torch.randn(d, b, generator=gen, dtype=DTYPE))
    return Q * torch.sign(torch.diagonal(R))


class _BlockDraw:
    """An RFF draw that reads only the coordinates in ``dims``."""

    def __init__(self, dims: List[int], lengthscale: float, seed: int, kernel: str):
        self.dims = dims
        self.draw = RFFDraw(len(dims), lengthscale, seed=seed, kernel=kernel)

    def __call__(self, X: torch.Tensor) -> torch.Tensor:
        return self.draw(X[..., self.dims])


def parse(name: str):
    """(I, rate, dep, tau, mode): mode "r" fixes the joint feasible fraction,
    mode "p" fixes each constraint's own pass rate (the joint rate is then about p^I)."""
    m = _NAME.match(name)
    if not m:
        raise ValueError(f"not a constraint problem name: {name}")
    kind, I, mode, rho, dep, tau = m.groups()
    tau = 0.0 if kind == "feas" else float(tau)
    if kind == "soft" and tau <= 0:
        raise ValueError("soft problems need _t<tau> with tau > 0")
    return int(I), float(rho) / 100.0, dep, tau, mode


def is_constraint_problem(name: str) -> bool:
    return bool(_NAME.match(name) or _OBJ.match(name) or _BIND.match(name))


class ConstraintProblem:
    """Same interface as test_functions.Problem: h, g, f, f_min, d, outer.k."""

    def __init__(self, name: str, d: int = 6, lengthscale: float = 0.5,
                 draw_seed: int = 0, n_ref: int = 1 << 17, kernel: str = "matern"):
        I, rho, dep, tau, mode = parse(name)
        if dep in ("sub", "rot") and d < I:
            raise ValueError(f"{name}: need d >= I for disjoint blocks")
        self.name, self.d, self.lengthscale, self.kernel = name, d, lengthscale, kernel
        self.I, self.rho, self.dep, self.tau, self.mode = I, rho, dep, tau, mode
        self.outer = _Outer(k=I)

        blocks = ([list(range(d))] * I if dep == "full"
                  else [list(b) for b in torch.arange(d).tensor_split(I)])
        self.blocks = blocks
        if dep == "rot":
            # each h_i is a GP draw on its own random b-dimensional subspace of x:
            # the same per-constraint difficulty as "sub" (a b-dim function, same
            # lengthscale), but the subspaces overlap and are not axis-aligned
            self.frames = [_random_frame(d, len(b), seed=1000 * draw_seed + 900 + j)
                           for j, b in enumerate(blocks)]
            self.draws = [_ProjDraw(P, lengthscale, seed=1000 * draw_seed + 500 + j, kernel=kernel)
                          for j, P in enumerate(self.frames)]
        else:
            eye = torch.eye(d, dtype=DTYPE)
            self.frames = None if dep == "full" else [eye[:, b] for b in blocks]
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

        if getattr(self, "mode", "r") == "p":
            self.p = rho
            return thresholds(rho)
        p = rho ** (1.0 / self.I)
        if self.dep in ("full", "rot"):
            lo, hi = rho, 1.0
            for _ in range(40):
                p = 0.5 * (lo + hi)
                lo, hi = (p, hi) if joint(p) < rho else (lo, p)
            p = hi
        self.p = p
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

    # known prior (exact for an RBF draw; per-channel projections for sub/rot) --
    @property
    def prior_proj(self):
        return self.frames
    @property
    def prior_means(self) -> List[float]:
        return [dr.draw.prior_mean for dr in self.draws]

    @property
    def prior_vars(self) -> List[float]:
        return [dr.draw.prior_var for dr in self.draws]

    def describe(self) -> str:
        blocks = ("all of x" if self.dep == "full" else f"blocks {[len(b) for b in self.blocks]}"
                  if self.dep == "sub" else f"random subspaces of dim {[len(b) for b in self.blocks]}")
        soft = "indicator" if self.tau == 0 else f"sigmoid, tau={self.tau:g}"
        return (f"{self.name}: I={self.I} constraints ({soft}), each on {blocks}, "
                f"feasible fraction {self.rho_ref:.4f}, per-constraint pass rate {self.p:.3f}")


class ObjectiveProblem(ConstraintProblem):
    """min h_0 s.t. h_i <= a_i, with h_i negatively tied to h_0 (see module doc).

    Channels: H[..., 0] = h_0, H[..., i] = h_i.  ``feasible`` and the
    thresholds refer to channels 1..I only.
    """

    def __init__(self, name: str, d: int = 6, lengthscale: float = 0.5,
                 draw_seed: int = 0, n_ref: int = 1 << 17, kernel: str = "matern"):
        m = _OBJ.match(name)
        if not m:
            raise ValueError(f"not an objective problem name: {name}")
        I, rho, c = int(m.group(1)), float(m.group(2)) / 100.0, float(m.group(3))
        self.name, self.d, self.lengthscale, self.kernel = name, d, lengthscale, kernel
        self.I, self.rho, self.dep, self.tau, self.c = I, rho, "full", 0.0, c
        self.frames = None
        self.outer = _Outer(k=I + 1)
        self.blocks = [list(range(d))] * (I + 1)
        self.draws = [_BlockDraw(list(range(d)), lengthscale, seed=1000 * draw_seed + 700 + j, kernel=kernel)
                      for j in range(I + 1)]
        ref = SobolEngine(d, scramble=True, seed=4242).draw(n_ref).to(DTYPE)
        Href = self._h_chunked(ref)
        self.a = self._calibrate(Href[:, 1:], rho)
        feas = (Href[:, 1:] <= self.a).all(-1)
        self.rho_ref = feas.double().mean().item()
        if feas.sum() == 0:
            raise RuntimeError(f"{name}: no feasible reference point")
        self.M = Href[:, 0].max().item()
        self.f_min = Href[feas, 0].min().item()   # reference optimum (Sobol, not polished)
        self._ref_H = Href

    def _calibrate(self, Hc, rho):
        I = Hc.shape[1]
        thr = lambda p: torch.stack([torch.quantile(Hc[:, j], p) for j in range(I)])
        lo, hi = rho, 1.0
        for _ in range(40):
            p = 0.5 * (lo + hi)
            lo, hi = (p, hi) if (Hc <= thr(p)).all(-1).double().mean().item() < rho else (lo, p)
        return thr(hi)

    def h(self, X):
        Z = torch.stack([dr(X) for dr in self.draws], dim=-1)
        h0 = Z[..., :1]
        return torch.cat([h0, -self.c * h0 + math.sqrt(1 - self.c ** 2) * Z[..., 1:]], dim=-1)

    def feasible(self, H):
        return (H[..., 1:] <= self.a).all(-1)

    def g(self, H):
        ok = self.feasible(H).to(H.dtype)
        return ok * H[..., 0] + (1 - ok) * self.M

    def spearman(self, n: int = 1 << 14) -> float:
        """Spearman correlation between performance (-h_0) and feasibility."""
        from scipy.stats import spearmanr
        H = self._ref_H[:n]
        return float(spearmanr((-H[:, 0]).numpy(), self.feasible(H).double().numpy()).statistic)

    def spearman_slack(self, n: int = 1 << 14) -> float:
        """Spearman correlation between performance (-h_0) and the binding slack min_i(a_i - h_i)."""
        from scipy.stats import spearmanr
        H = self._ref_H[:n]
        return float(spearmanr((-H[:, 0]).numpy(), (self.a - H[:, 1:]).min(-1).values.numpy()).statistic)

    def describe(self):
        return (f"{self.name}: min h0 s.t. {self.I} constraints, c={self.c:g}, "
                f"feasible fraction {self.rho_ref:.4f}, Spearman(-h0, feasible)={self.spearman():+.2f}, "
                f"Spearman(-h0, binding slack)={self.spearman_slack():+.2f}")


class BindingProblem(ObjectiveProblem):
    """Binding knob at a fixed pass rate: min h_0 s.t. h_1 <= a, one constraint.

    ``bind_I1_r{rho%}_{in|out}``.  h_0 is the same draw as obj_* for this draw
    seed, and h_1 is an independent draw (c = 0, so the known prior is exact for
    the RBF kernel).  The threshold a is the rho-quantile of h_1, so the pass
    rate is rho in both conditions.  The constraint draw is chosen by rejection
    over seeds, using the binding test of the benchmarks on the reference set
    (share of the best 1% of designs by h_0 that are feasible):

        in    the reference minimiser of h_0 and >= 50% of the best 0.1% are
              feasible:
              the unconstrained optimum is interior, the constraint is slack
        slack the draw (of MAX_TRIES) with the largest top-1% share, among
              those where the minimiser is feasible: as slack as one
              constraint at this pass rate allows (about 0.85 at 20%)
        out   share == 0: the unconstrained optimum, and every design near it,
              is infeasible, so the constrained optimum lies on the boundary.
              If no try reaches 0 (high pass rates), the try with the lowest
              share among those whose minimiser is infeasible.

    Only the constraint draw differs between ``in`` and ``out``; h_0, the pass
    rate, the initial designs and the budget are shared.

        never the null control: the ``out`` constraint draw with the threshold
              set to +inf, so the gate never fails and f = h_0.  Composite and
              BlackBox-Induced then hold the same information about f (h_0 is
              observed exactly through y), so any Composite - Induced gap is
              sampler error, not the information channel.
    """

    MAX_TRIES = 1000

    def __init__(self, name: str, d: int = 6, lengthscale: float = 0.5,
                 draw_seed: int = 0, n_ref: int = 1 << 17, kernel: str = "matern"):
        m = _BIND.match(name)
        if not m:
            raise ValueError(f"not a binding problem name: {name}")
        rho, mode = float(m.group(1)) / 100.0, m.group(2)
        self.name, self.d, self.lengthscale, self.kernel = name, d, lengthscale, kernel
        self.I, self.rho, self.dep, self.tau, self.c, self.mode = 1, rho, "full", 0.0, 0.0, mode
        self.outer = _Outer(k=2)
        self.blocks = [list(range(d))] * 2
        ref = SobolEngine(d, scramble=True, seed=4242).draw(n_ref).to(DTYPE)
        d0 = _BlockDraw(list(range(d)), lengthscale, seed=1000 * draw_seed + 700, kernel=kernel)
        h0 = torch.cat([d0(ref[i:i + _CHUNK]) for i in range(0, n_ref, _CHUNK)])
        order = h0.argsort()
        top1, top01 = order[:max(1, n_ref // 100)], order[:max(1, n_ref // 1000)]
        sub = torch.arange(min(n_ref, 1 << 14))           # a Sobol prefix (not a stride) sets the quantile
        idx = torch.cat([sub, top1])
        best = None
        # constraint seeds found by earlier searches (same rule), to skip the search
        known = json.loads(_SEEDS.read_text()).get(f"{name}@d{draw_seed}".replace("_never", "_out")) \
            if _SEEDS.exists() else None
        if mode == "never" and known is None:
            known = 0                                    # any draw: the gate never reads it
        tries = [known] if mode == "never" else \
            [known] if (known is not None and kernel == "rbf" and n_ref == 1 << 17) else range(self.MAX_TRIES)
        for j in tries:
            d1 = _BlockDraw(list(range(d)), lengthscale, seed=1000 * draw_seed + 800 + j, kernel=kernel)
            v = d1(ref[idx])
            a = torch.quantile(v[:len(sub)], rho)
            ok1 = v[len(sub):] <= a                      # feasibility of the top-1% designs
            share = ok1.double().mean().item()
            share01 = ok1[:len(top01)].double().mean().item()
            if len(tries) == 1:                          # cached seed: take it as found
                break
            if mode == "slack":                          # the most slack draw of all tries
                if bool(ok1[0]) and (best is None or share > best[0]):
                    best = (share, j, d1, a)
                continue
            if mode == "out" and not bool(ok1[0]) and (best is None or share < best[0]):
                best = (share, j, d1, a)                 # fallback: the least slack draw
            ok = (share01 >= 0.5 and bool(ok1[0])) if mode == "in" else share == 0.0
            if ok:
                break
        else:
            if best is None:
                raise RuntimeError(f"{name}@d{draw_seed}: no constraint draw in {self.MAX_TRIES} tries")
            share, j, d1, a = best
        h1 = torch.cat([d1(ref[i:i + _CHUNK]) for i in range(0, n_ref, _CHUNK)])
        self.constraint_seed = j
        self.draws = [d0, d1]
        self.a = a.reshape(1)
        if mode == "never":
            self.a = torch.full((1,), math.inf, dtype=DTYPE)
            share = 1.0
        Href = torch.stack([h0, h1], dim=-1)
        feas = Href[:, 1] <= self.a
        self.rho_ref = feas.double().mean().item()
        self.top1_pass = share
        self.M = h0.max().item()
        self.f_min = h0[feas].min().item()
        self.f_unc = h0.min().item()
        self._ref_H = Href

    def h(self, X):
        return torch.stack([dr(X) for dr in self.draws], dim=-1)

    def describe(self):
        return (f"{self.name}: min h0 s.t. h1 <= a, feasible fraction {self.rho_ref:.4f}, "
                f"constraint seed {self.constraint_seed}, top-1% pass share {self.top1_pass:.3f}, "
                f"constrained min {self.f_min:.3f} vs unconstrained {self.f_unc:.3f}, "
                f"Spearman(-h0, binding slack)={self.spearman_slack():+.2f}")


def make_constraint_problem(name, **kw):
    if _BIND.match(name):
        return BindingProblem(name, **kw)
    return ObjectiveProblem(name, **kw) if _OBJ.match(name) else ConstraintProblem(name, **kw)
