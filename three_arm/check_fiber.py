"""Checks of fiber_arms.py against answers known without it.

    python three_arm/check_fiber.py

1. histories() against listing all 2^12 sign vectors (weights, log p(y)).
2. The same at 45 points on a clustered design, against 16 times more particles.
3. Injective g: induced_mle and composite_mle_crn give the same samples of f, and
   induced_true and composite_true do.
4. Squares: if the signs are revealed, the fit is the one Composite makes.
"""
from __future__ import annotations

import itertools
import sys
import warnings
from pathlib import Path

import torch
from torch.quasirandom import SobolEngine

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from three_arm.arms import DTYPE, FittedCompositeCRN                          # noqa: E402
from three_arm.fiber_arms import (InducedArm, TrueCompositeArm, branches,      # noqa: E402
                                  fit_params, histories)
from three_arm.test_functions import make_problem                             # noqa: E402

warnings.filterwarnings("ignore")


def design(p, n, seed, near=0):
    """Sobol points, plus `near` points around the best of them, like a BO run."""
    X = SobolEngine(p.d, scramble=True, seed=seed).draw(n - near).to(DTYPE)
    if near:
        gen = torch.Generator().manual_seed(seed)
        scale = 10.0 ** (-3.0 * torch.rand(near, 1, generator=gen, dtype=DTYPE))
        best = X[p.f(X).argmin()]
        X = torch.cat([X, (best + 0.3 * scale * torch.randn(near, p.d, generator=gen, dtype=DTYPE)).clamp(0, 1)])
    return X


def main():
    torch.set_default_dtype(DTYPE)
    ok = True

    def report(label, value, limit):
        nonlocal ok
        ok &= value <= limit
        print(f"  {label:58s} {value:.2e}  (limit {limit:g})  {'PASS' if value <= limit else 'FAIL'}")

    print("[1] all 4096 sign vectors, n = 12")
    for c in ("0", "1", "3"):
        p = make_problem(f"shiftsq_c{c}", draw_seed=1, kernel="matern")
        X = design(p, 12, 3, near=5)
        opts, tp = branches(p, p.f(X)), InducedArm(p, False)._true_params()
        K, L = tp.gram(X), torch.linalg.cholesky(tp.gram(X))
        S = torch.tensor(list(itertools.product((0, 1), repeat=12)))
        H = torch.gather(opts.expand(len(S), 12, 2), 2, S.unsqueeze(-1)).squeeze(-1)
        lw = torch.distributions.MultivariateNormal(torch.full((12,), tp.mean), scale_tril=L).log_prob(H)
        w, logZ = torch.softmax(lw, 0), float(torch.logsumexp(lw, 0))
        err_m = err_z = 0.0
        for keep in (4096, 512):
            gen = torch.Generator().manual_seed(0)
            Hs, ws, lz = histories(opts, K, tp.mean, keep, gen)
            up = lambda H_, w_: w_ @ (H_ > float(c)).to(DTYPE)
            err_m, err_z = float((up(Hs, ws) - up(H, w)).abs().max()), abs(lz - logZ)
            report(f"c={c} keep={keep}: P(h > c)", err_m, 1e-9 if keep == 4096 else 0.03)
            report(f"c={c} keep={keep}: log p(y)", err_z, 1e-9 if keep == 4096 else 0.03)

    print("[2] 45 clustered points, 2048 particles against 32768")
    for c in ("0", "1", "3"):
        p = make_problem(f"shiftsq_c{c}", draw_seed=2, kernel="matern")
        X = design(p, 45, 5, near=30)
        Xt = design(p, 200, 9)
        opts, tp = branches(p, p.f(X)), InducedArm(p, False)._true_params()
        from three_arm.fiber_arms import matern52
        A = torch.linalg.solve(tp.gram(X), tp.var * matern52(X, Xt, tp.ls))
        res = []
        for keep, s in ((32768, 0), (32768, 1), (2048, 2), (2048, 3), (2048, 4)):
            H, w, lz = histories(opts, tp.gram(X), tp.mean, keep, torch.Generator().manual_seed(s))
            res.append((w @ ((tp.mean + (H - tp.mean) @ A) - float(c)).square(), lz))
        ref = (res[0][0] + res[1][0]) / 2
        report(f"c={c}: E[(E[h|H]-c)^2], reference repeat", float((res[0][0] - res[1][0]).abs().max() / ref.max()), 0.02)
        for r in res[2:]:
            report(f"c={c}: E[(E[h|H]-c)^2], 2048 particles", float((r[0] - ref).abs().max() / ref.max()), 0.05)
            report(f"c={c}: log p(y)", abs(r[1] - res[0][1]), 0.2)

    print("[3] injective g: BlackBox-Induced and Composite give the same samples of f")
    for name in ("identity", "exp_b1", "sinh_b1", "mono3"):
        p = make_problem(name, draw_seed=1, kernel="matern")
        X = design(p, 25, 4, near=10)
        H, y, Xt = p.h(X), p.f(X), design(p, 100, 8)
        for a, b in ((InducedArm(p, True), FittedCompositeCRN(p)), (InducedArm(p, False), TrueCompositeArm(p))):
            out = []
            for arm in (a, b):
                arm.fit(X, H, y)
                arm.prepare_samples(256, 11)
                with torch.no_grad():
                    out.append(arm.sample_f(Xt))
            report(f"{name}: {a.name} vs {b.name}", float((out[0] - out[1]).abs().max() / out[1].std()), 1e-3)

    print("[4] squares with the signs revealed: Composite's hyperparameters")
    p = make_problem("shiftsq_c1", draw_seed=1, kernel="matern")
    X = design(p, 30, 4, near=10)
    comp = FittedCompositeCRN(p)
    comp.fit(X, p.h(X), None)
    q = fit_params(X, p.h(X).T, torch.ones(1, dtype=DTYPE))
    report("lengthscales, relative", float((q.ls / comp.models[0].covar_module.base_kernel.lengthscale[0] - 1).abs().max()), 1e-3)
    print("ALL PASS" if ok else "SOME FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
