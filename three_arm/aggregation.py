"""Aggregation mechanism (M4): f(x) = max_j (h_j(x) + o_j), minimised.

A minimax objective: the worst of k components (peak temperature over k
chips, the slowest of k stages, the most violated of k specs).  The outer map
is known, but y = max only reports the binding component.  Two knobs:

    k     number of components (2, 4, 8)
    s     lead of component 0: o_0 = 0, o_j = -s for j >= 1, in prior-sd units
          (every h_j is a unit-variance GP draw).  s = 0 is symmetric, so the
          binding component switches often across x and several components
          tie at the minimiser; large s makes h_0 bind almost everywhere, so
          f is (nearly) a single GP draw and observing the other k - 1
          components should be worth nothing.  s is therefore the control
          for "how often the binding component switches"; the realised
          switching is measured, not assumed (switch_stats).

Map names: aggmax_k{k}_s{s}  e.g. aggmax_k4_s0, aggmax_k8_s1.5

The maps are registered into test_functions.OUTER_MAPS, so the existing
Problem (normalisation, reference optimum) and the three arms work unchanged:
the offsets live in g, so h_j keep the generator's known prior and the
known-prior arms (Composite, BlackBox-Induced = "latent") are exact.
"""

from __future__ import annotations

import torch

from three_arm.test_functions import OUTER_MAPS, OuterMap

KS = (2, 4, 8)
SS = (0.0, 1.0, 2.0, 4.0)


def offsets(k: int, s: float) -> torch.Tensor:
    o = torch.full((k,), -float(s), dtype=torch.double)
    o[0] = 0.0
    return o


def _walk(o):
    """Level-set move: perturb one non-binding component, staying below the max."""
    from three_arm.test_functions import _pick, _randn

    def move(h, gen):
        z = h + o
        top = int(z.argmax())
        k = len(h)
        others = [j for j in range(k) if j != top]
        j = others[int(torch.randint(len(others), (1,), generator=gen))]
        prop = h.clone()
        prop[j] = prop[j] + _pick([0.05, 0.3, 1.0], gen) * _randn(gen)
        return prop if prop[j] + o[j] < z[top] else None
    return move


def _swap(o):
    """Swap two components with equal offsets: g is symmetric in them."""
    def move(h, gen):
        k = len(h)
        i, j = torch.randperm(k, generator=gen)[:2].tolist()
        if float(o[i]) != float(o[j]):
            return None
        prop = h.clone()
        prop[i], prop[j] = h[j], h[i]
        return prop
    return move


def name(k: int, s: float) -> str:
    return f"aggmax_k{k}_s{s:g}"


def register(ks=KS, ss=SS):
    for k in ks:
        for s in ss:
            o = offsets(k, s)
            OUTER_MAPS[name(k, s)] = OuterMap(
                name(k, s), k, (lambda y, o=o: (y + o.to(y.dtype)).max(-1).values), "lossy",
                f"every component but the binding one of {k} (lead s={s:g})",
                moves=[_walk(o), _swap(o)])


register()


def switch_stats(problem, n: int = 1 << 15, top: float = 0.01) -> dict:
    """How often the binding component changes, measured on a Sobol set.

    lead_share   fraction of x where component 0 binds (1 = never switches)
    n_binding    number of distinct components that bind somewhere (>=0.5% of x)
    switch_nn    probability that the binding component differs between a
                 point and a nearby point (step 0.05 per coordinate): the local
                 switching rate along a search path
    top_active   mean number of components within 0.05 prior sd of the max
                 among the best `top` fraction of x: how many tie at the optimum
    """
    from torch.quasirandom import SobolEngine
    k = problem.outer.k
    s = float(problem.name.split("_s")[1])
    o = offsets(k, s)
    X = SobolEngine(problem.d, scramble=True, seed=777).draw(n).to(torch.double)
    with torch.no_grad():
        Z = problem.h(X) + o
        arg = Z.argmax(-1)
        gen = torch.Generator().manual_seed(1)
        Xn = (X + 0.05 * torch.randn(X.shape, generator=gen, dtype=X.dtype)).clamp(0, 1)
        argn = (problem.h(Xn) + o).argmax(-1)
        f = Z.max(-1).values
        best = f.argsort()[: max(1, int(top * n))]
        gapZ = f[best].unsqueeze(-1) - Z[best]
    counts = torch.bincount(arg, minlength=k).double() / n
    return {"lead_share": float(counts[0]), "n_binding": int((counts >= 0.005).sum()),
            "switch_nn": float((arg != argn).double().mean()),
            "top_active": float((gapZ < 0.05).double().sum(-1).mean()),
            "top_lead": float((arg[best] == 0).double().mean())}
