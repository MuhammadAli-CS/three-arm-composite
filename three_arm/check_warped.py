"""Checks of warped_arm.py: inverses, Jacobians, reduction to BlackBox-GP, and
recovery of a known warp.  Finishes in under a minute.

    python three_arm/check_warped.py
"""
import sys
import warnings
from pathlib import Path

import torch
from torch.quasirandom import SobolEngine

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
warnings.filterwarnings("ignore")
from three_arm.arms import DTYPE, DirectArm                                   # noqa: E402
from three_arm.test_functions import make_problem                              # noqa: E402
from three_arm import warped_arm                                              # noqa: E402
from three_arm.warped_arm import IdentityWarp, PowerWarp, TanhWarp, WarpedArm  # noqa: E402

torch.set_default_dtype(DTYPE)
torch.manual_seed(0)
t = torch.randn(40).sort().values
for cls in (TanhWarp, PowerWarp):
    worst = [0.0, 0.0, 0.0]
    for _ in range(50):
        w = cls(t, cls.starts[1])
        with torch.no_grad():
            for q in w.parameters():
                q += torch.randn_like(q)
        x = t.clone().requires_grad_(True)
        z, ld = w(x)
        d, = torch.autograd.grad(z.sum(), x)
        assert (z.diff() > 0).all()
        zi = z.detach().requires_grad_(True)
        back = w.inverse(zi)
        g, = torch.autograd.grad(back.sum(), zi)
        for i, e in enumerate(((back - t).abs().max(), (d.log() - ld).abs().max(), (g * d - 1).abs().max())):
            worst[i] = max(worst[i], float(e))
    print(cls.__name__, "inverse %.1e, log-Jacobian %.1e, gradient of inverse %.1e" % tuple(worst))
    assert max(worst) < 1e-5

# one fit from the same start; whole runs drift apart by rounding in the optimizer
p = make_problem("shiftsq_c1", d=6, lengthscale=0.5, draw_seed=100, kernel="matern")
X, Xt = SobolEngine(6, seed=1).draw(25).to(DTYPE), SobolEngine(6, seed=2).draw(500).to(DTYPE)
f = []
for arm in (DirectArm(p), WarpedArm(p, IdentityWarp)):
    arm.fit(X, None, p.g(p.h(X)))
    arm.prepare_samples(64, 0)
    with torch.no_grad():
        f.append(arm.sample_f(Xt))
print("identity warp against BlackBox-GP, largest difference in predictive draws: %.1e" % (f[0] - f[1]).abs().max())
assert (f[0] - f[1]).abs().max() < 1e-3

# the fast objective against gpytorch's
y = p.g(p.h(X))
for cls in (IdentityWarp, TanhWarp, PowerWarp):
    arm, seen = WarpedArm(p, cls), []
    fast = warped_arm.maximize
    warped_arm.maximize = lambda *a: seen.append(fast(*a))
    slow = [arm._fit(X, (y - y.mean()) / y.std(), s)[0] for s in cls.starts]
    warped_arm.maximize = fast
    gap = max(abs(u - v) for u, v in zip(seen, slow))
    print(cls.__name__, "objective against gpytorch: %.1e" % gap)
    assert gap < 1e-8

# scores that are an increasing transform of a GP draw: held-out log density must rise
X, Xt = SobolEngine(6, seed=1).draw(60).to(DTYPE), SobolEngine(6, seed=2).draw(500).to(DTYPE)
for name in ("exp_b1", "mono3"):
    p, out = make_problem(name, d=6, lengthscale=0.5, draw_seed=100, kernel="matern"), []
    y, yt = p.g(p.h(X)), p.g(p.h(Xt))
    for arm in (WarpedArm(p, IdentityWarp), WarpedArm(p, TanhWarp), WarpedArm(p, PowerWarp)):
        arm.fit(X, None, y)
        with torch.no_grad():
            w, ld = arm.warp((yt - arm.m0) / arm.s0 if not isinstance(arm.warp, PowerWarp)
                             else ((yt - arm.m0) / arm.s0).clamp_min(arm.warp.tmin))
            post = arm.model.posterior(Xt)
            z = (w - arm.m) / arm.s
            lp = torch.distributions.Normal(post.mean[:, 0], post.variance[:, 0].sqrt()).log_prob(z) + ld - arm.s.log() - arm.s0.log()
        out.append(float(lp.median()))
    print(name, "median held-out log density: BlackBox-GP %.2f, tanh %.2f, power %.2f" % tuple(out))
    assert min(out[1:]) > out[0]
print("all checks pass")
