"""BO experiments for the generalised Proposition 1 (note/prop_general.tex).

Three arms, the same LogEI acquisition and the same paired initial designs:

    direct     BlackBox-GP:      GP on y, hyperparameters by MLE (arms.DirectArm)
    induced    BlackBox-Induced: the true GP prior on h, conditioned on F only
    composite  Composite:        the true GP prior on h, conditioned on H

induced - composite is the value of observing h (zero wherever the
proposition holds); direct - induced is the value of the prior.

Problems are drawn from the prior the two Bayesian arms use, a linear model of
coregionalisation  h = sum_q L_q u_q  with u_q independent RFF draws, so both
arms are exactly correctly specified and any gap between them is information.

Groups
    holds    separable B, g = phi(a'y), phi in {identity, exp, soft constraint}.
             The sufficient-statistic theorem says induced and composite are the same posterior, so
             the two arms must pick the same points (we check the trajectories).
    nonsep   independent outputs with lengthscales l and r*l, g = y_1 + y_2
             (affine, as in the paper's truss and power-flow benchmarks).
             r = 1 is separable; the gap should open with r.
    noisy    I = 1 soft constraint f = 1 - sigmoid((a - h)/tau), h and y both
             measured with 1% relative noise.  Bijective g, so the noiseless
             proposition says no gain; saturation makes the noisy y lose
             information, increasingly as tau shrinks.  Induced is sampled by
             elliptical slice sampling.

    python three_arm/prop_bo.py --group holds --seeds 10 --jobs 4
    python three_arm/prop_bo.py --collect
Results go to results/prop_general/bo/<condition>/<arm>_s<seed>.json and the
runner skips files that exist, so a killed run resumes where it stopped.
"""
from __future__ import annotations

import argparse
import json
import math
import multiprocessing as mp
import sys
import time
import warnings
from dataclasses import dataclass
from pathlib import Path

import torch
from torch.quasirandom import SobolEngine

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from three_arm.arms import DirectArm  # noqa: E402
from three_arm.run import log_ei, optimize_acq  # noqa: E402

warnings.filterwarnings("ignore")
DTYPE = torch.double
OUT = Path("results/prop_general/bo")


@dataclass
class Cfg:
    d: int = 4
    n0: int = 5
    budget: int = 30
    n_mc: int = 128
    n_pool: int = 1024
    n_refine: int = 2
    refine_steps: int = 20
    tau: float = 1e-3          # LogEI smoothing, as run.Config


def rbf(X1, X2, ls):
    A, B = X1 / ls, X2 / ls
    d2 = (A * A).sum(-1, keepdim=True) - 2.0 * A @ B.T + (B * B).sum(-1).unsqueeze(-2)
    return torch.exp(-0.5 * d2.clamp_min(0.0))


class RFF:
    """Unit-variance zero-mean RBF GP draw (no standardisation, so the prior is exact)."""

    def __init__(self, d, ls, gen, M=2048):
        self.w = torch.randn(M, d, generator=gen, dtype=DTYPE) / ls
        self.b = 2 * math.pi * torch.rand(M, generator=gen, dtype=DTYPE)
        self.a = torch.randn(M, generator=gen, dtype=DTYPE) * math.sqrt(2.0 / M)

    def __call__(self, X):
        return torch.cos(X @ self.w.T + self.b) @ self.a


# --------------------------------------------------------------------------
# Problems
# --------------------------------------------------------------------------
class Problem:
    """f(x) = phi(a' h(x)), h ~ LMC prior sum_q k_q B_q, minimised.

    phi:  identity | exp | soft  (soft: 1 - sigmoid((thr - z)/tau_g), thr the
    10% quantile of z under the prior, so f is small where z <= thr).
    noise_rel: measurement noise on h and on y, as a fraction of each one's
    prior sd (0 = noiseless).
    """

    def __init__(self, name, terms, a, phi, tau_g=1.0, noise_rel=0.0, d=4, seed=0):
        self.name, self.d = name, d
        self.terms = [(ls, torch.as_tensor(B, dtype=DTYPE)) for ls, B in terms]
        self.m = self.terms[0][1].shape[0]
        self.a = torch.as_tensor(a, dtype=DTYPE)
        self.phi_name, self.tau_g = phi, tau_g
        gen = torch.Generator().manual_seed(10_000 + seed)
        self.parts = []
        for ls, B in self.terms:
            ev, V = torch.linalg.eigh(B)
            L = V * ev.clamp_min(0).sqrt()
            self.parts.append((L, [RFF(d, ls, gen) for _ in range(self.m)]))
        self.sd_z = math.sqrt(sum(float(self.a @ B @ self.a) for _, B in self.terms))
        self.thr = -1.2815515655446004 * self.sd_z
        self.noise_rel = noise_rel
        self.s_h = noise_rel                      # h_j have unit prior variance
        zs = self.sd_z * torch.randn(200_000, generator=gen, dtype=DTYPE)
        self.s_y = noise_rel * float(self.phi(zs).std())
        self.noise_gen = torch.Generator().manual_seed(20_000 + seed)
        self.f_min = self._min()

    # oracle --------------------------------------------------------------
    def h(self, X):
        return sum(torch.stack([u(X) for u in us], -1) @ L.T for L, us in self.parts)

    def phi(self, z):
        if self.phi_name == "identity":
            return z
        if self.phi_name == "exp":
            return torch.exp(z)
        return 1.0 - torch.sigmoid((self.thr - z) / self.tau_g)

    def phi_inv(self, f):
        if self.phi_name == "identity":
            return f
        if self.phi_name == "exp":
            return torch.log(f)
        return self.thr + self.tau_g * torch.logit(f)   # 1 - sigmoid(u) = sigmoid(-u)

    def f(self, X):
        return self.phi(self.h(X) @ self.a)

    def observe(self, X):
        """(H measured, y measured, y true)."""
        H = self.h(X)
        y = self.phi(H @ self.a)
        if self.noise_rel > 0:
            Hm = H + self.s_h * torch.randn(H.shape, generator=self.noise_gen, dtype=DTYPE)
            ym = y + self.s_y * torch.randn(y.shape, generator=self.noise_gen, dtype=DTYPE)
            return Hm, ym, y
        return H, y, y

    def _min(self):
        ref = SobolEngine(self.d, scramble=True, seed=77).draw(1 << 15).to(DTYPE)
        with torch.no_grad():
            z = self.h(ref) @ self.a
        X = ref[z.argsort()[:16]].clone().requires_grad_(True)
        opt = torch.optim.Adam([X], lr=0.01)
        for _ in range(300):
            opt.zero_grad()
            (self.h(X) @ self.a).sum().backward()
            opt.step()
            with torch.no_grad():
                X.clamp_(0, 1)
        with torch.no_grad():
            zmin = min(float(z.min()), float((self.h(X) @ self.a).min()))
        return float(self.phi(torch.tensor(zmin, dtype=DTYPE)))   # phi increasing

    # prior ---------------------------------------------------------------
    def cov(self, X1, X2):
        """Cov(vec h(X1), vec h(X2)), output-major."""
        return sum(torch.kron(B, rbf(X1, X2, ls)) for ls, B in self.terms)

    def cross_z(self, Xc, X):
        """Cov(a' h(Xc), vec h(X)) : (m_c, m*n)."""
        return torch.cat([sum((self.a @ B)[j] * rbf(Xc, X, ls) for ls, B in self.terms)
                          for j in range(self.m)], 1)


def make_problem(cond: str, seed: int, d: int = 4) -> Problem:
    group, rest = cond.split(":")
    if group == "holds":
        B = [[1.0, 0.5], [0.5, 1.0]]
        phi, tau = (rest, 1.0) if rest in ("identity", "exp") else ("soft", float(rest[4:]))
        return Problem(cond, [(0.5, B)], [1.0, 1.0], phi, tau, d=d, seed=seed)
    if group == "nonsep":
        r = float(rest[1:])
        terms = [(0.35 * r, [[1.0, 0.0], [0.0, 0.0]]), (0.35, [[0.0, 0.0], [0.0, 1.0]])]
        return Problem(cond, terms, [1.0, 1.0], "identity", d=d, seed=seed)
    if group == "noisy":
        tau = float(rest[3:])
        return Problem(cond, [(0.5, [[1.0]])], [1.0], "soft", tau, noise_rel=0.01, d=d, seed=seed)
    raise ValueError(cond)


GROUPS = {
    "holds": ["holds:identity", "holds:exp", "holds:soft0.3"],
    "nonsep": ["nonsep:r1", "nonsep:r2", "nonsep:r4"],
    "noisy": ["noisy:tau3", "noisy:tau1", "noisy:tau0.3", "noisy:tau0.1"],
}
ARMS = ["direct", "induced", "composite"]


# --------------------------------------------------------------------------
# Arms
# --------------------------------------------------------------------------
class GaussianArm:
    """Exact Gaussian posterior of z = a'h at candidates, given either
    vec(H) (composite) or the statistic a'H (induced, recovered from F by
    phi^{-1}).  Noise on H, if any, is iid N(0, s_h^2) per coordinate."""

    def __init__(self, problem, observe):
        self.p, self.observe = problem, observe

    def fit(self, X, H, y):
        p, n = self.p, len(X)
        C = p.cov(X, X)
        if p.noise_rel > 0:
            C = C + p.s_h ** 2 * torch.eye(len(C), dtype=DTYPE)
        if self.observe == "H":
            self.Lmat = torch.eye(p.m * n, dtype=DTYPE)
            d = H.T.reshape(-1)
        else:
            self.Lmat = torch.kron(p.a.unsqueeze(0), torch.eye(n, dtype=DTYPE))
            d = p.phi_inv(y)                         # = a'H, recovered from F
        # Jitter enters as a tiny noise on h with covariance proportional to
        # sum_q B_q, so under a separable prior it is itself separable and both
        # arms regularise the same model (noisy-intermediates corollary).  A plain 1e-9 I on each
        # arm's own Gram matrix would be two different noise models, and once
        # BO clusters its points the two posteriors would drift apart.
        Bs = sum(B for _, B in p.terms)
        C = C + 1e-8 * torch.kron(Bs, torch.eye(n, dtype=DTYPE))
        S = self.Lmat @ C @ self.Lmat.T
        self.Sc = torch.linalg.cholesky(S)
        self.alpha = torch.cholesky_solve(d.unsqueeze(-1), self.Sc).squeeze(-1)
        self.X = X

    def prepare_samples(self, n, seed):
        self.eps = torch.randn(n, generator=torch.Generator().manual_seed(seed), dtype=DTYPE)

    def moments(self, Xc):
        c = self.p.cross_z(Xc, self.X) @ self.Lmat.T              # (mc, nd)
        mean = c @ self.alpha
        v = torch.linalg.solve_triangular(self.Sc, c.T, upper=False)
        var = (self.p.sd_z ** 2 - (v * v).sum(0)).clamp_min(1e-12)
        return mean, var.sqrt()

    def sample_f(self, Xc):
        mean, sd = self.moments(Xc)
        return self.p.phi(mean.unsqueeze(0) + sd.unsqueeze(0) * self.eps.unsqueeze(-1))


class ESSArm:
    """BlackBox-Induced for m = 1 with noisy y: p(h(X) | y) by elliptical slice
    sampling, warm-started across BO iterations; prediction is the resulting
    mixture of GP conditionals."""

    def __init__(self, problem, seed, burn_first=600, burn=150, keep=200, thin=2, chains=2):
        assert problem.m == 1
        self.p = problem
        self.gen = torch.Generator().manual_seed(seed)
        self.burn_first, self.burn, self.keep, self.thin, self.chains = burn_first, burn, keep, thin, chains
        self.states = None

    def _ll(self, z, y, s):
        r = (y - self.p.phi(z)) / s
        return -0.5 * float((r * r).sum())

    def fit(self, X, H, y):
        del H
        p, n = self.p, len(X)
        K = rbf(X, X, p.terms[0][0]) + 1e-8 * torch.eye(n, dtype=DTYPE)
        L = torch.linalg.cholesky(K)
        init_new = lambda yy: (p.thr + p.tau_g * torch.logit(yy.clamp(1e-6, 1 - 1e-6))).clamp(-3.5, 3.5)
        if self.states is None:
            states = [init_new(y) for _ in range(self.chains)]
            burn, s0 = self.burn_first, max(0.1, p.s_y)
        else:
            n_old = len(self.states[0])
            states = [torch.cat([z, init_new(y[n_old:])]) for z in self.states]
            burn, s0 = self.burn, p.s_y
        kept = []
        for c in range(self.chains):
            z = states[c]
            for t in range(burn + self.keep):
                s = s0 * (p.s_y / s0) ** min(1.0, t / max(1, burn // 2))
                ll = self._ll(z, y, s)
                nu = L @ torch.randn(n, generator=self.gen, dtype=DTYPE)
                logy = ll + math.log(max(float(torch.rand((), generator=self.gen)), 1e-300))
                th = float(torch.rand((), generator=self.gen)) * 2 * math.pi
                lo, hi = th - 2 * math.pi, th
                for _ in range(100):
                    zp = z * math.cos(th) + nu * math.sin(th)
                    if self._ll(zp, y, s) > logy:
                        z = zp
                        break
                    lo, hi = (th, hi) if th < 0 else (lo, th)
                    th = lo + (hi - lo) * float(torch.rand((), generator=self.gen))
                if t >= burn and (t - burn) % self.thin == 0:
                    kept.append(z.clone())
            states[c] = z
        self.states = states
        self.Z = torch.stack(kept)                    # (S, n)
        self.X, self.L = X, L
        self.Zalpha = torch.cholesky_solve(self.Z.T, L)  # (n, S)

    def prepare_samples(self, n, seed):
        g = torch.Generator().manual_seed(seed)
        self.eps = torch.randn(n, generator=g, dtype=DTYPE)
        self.idx = torch.arange(n) % self.Z.shape[0]

    def sample_f(self, Xc):
        ks = rbf(Xc, self.X, self.p.terms[0][0])                    # (mc, n)
        mean = (ks @ self.Zalpha).T                                 # (S, mc)
        v = torch.linalg.solve_triangular(self.L, ks.T, upper=False)
        sd = (1.0 - (v * v).sum(0)).clamp_min(1e-12).sqrt()
        return self.p.phi(mean[self.idx] + sd.unsqueeze(0) * self.eps.unsqueeze(-1))


class InducedMLEArm(DirectArm):
    """BlackBox-Induced with hyperparameters fitted, not given (noiseless, bijective phi).

    For g = phi(a'h) with phi a bijection, F determines z = a'H = phi^{-1}(F), and
    under the separable prior z is a scalar GP.  So BlackBox-Induced with its
    hyperparameters fitted by maximum likelihood is a GP on phi^{-1}(y), fitted
    exactly as BlackBox-GP fits its GP on y, with posterior samples pushed through
    phi.  It differs from BlackBox-GP only in knowing g, and the two are equally
    ignorant of the kernel, so BlackBox-GP minus this arm is the prior channel
    without the hyperparameter advantage of the exact-prior arms.  For
    phi = identity it is BlackBox-GP itself, so that prior channel is zero."""

    name = "induced_mle"

    def fit(self, X, H, y):
        super().fit(X, H, self.problem.phi_inv(y))

    def sample_f(self, Xc):
        return self.problem.phi(super().sample_f(Xc))


def make_arm(name, problem, seed):
    if name == "direct":
        return DirectArm(problem)
    if name == "induced_mle":
        assert problem.noise_rel == 0, "induced_mle needs noiseless y (phi^{-1}(y) = a'H)"
        return InducedMLEArm(problem)
    if name == "composite":
        return GaussianArm(problem, "H")
    if problem.noise_rel > 0:
        return ESSArm(problem, seed)
    return GaussianArm(problem, "aH")


# --------------------------------------------------------------------------
# BO loop
# --------------------------------------------------------------------------
def run_bo(cond, arm_name, seed, cfg: Cfg):
    torch.manual_seed(seed)
    p = make_problem(cond, seed, cfg.d)
    X = SobolEngine(p.d, scramble=True, seed=seed).draw(cfg.n0).to(DTYPE)
    H, y, ytrue = p.observe(X)
    arm = make_arm(arm_name, p, seed)
    best = [float(ytrue.min())]
    t0 = time.time()
    for t in range(cfg.budget):
        arm.fit(X, H, y)
        arm.prepare_samples(cfg.n_mc, seed * 7919 + t)
        x = optimize_acq(arm, float(y.min()), p.d, seed * 104729 + t, cfg)
        Hn, yn, ytn = p.observe(x)
        X, H, y, ytrue = torch.cat([X, x]), torch.cat([H, Hn]), torch.cat([y, yn]), torch.cat([ytrue, ytn])
        best.append(float(ytrue.min()))
    return {"cond": cond, "arm": arm_name, "seed": seed, "f_min": p.f_min, "best": best,
            "X": X.tolist(), "seconds": time.time() - t0}


def _job(args):
    cond, arm, seed, cfg, out = args
    path = Path(out) / cond.replace(":", "_") / f"{arm}_s{seed}.json"
    if path.exists():
        return str(path), "skip"
    torch.set_num_threads(1)
    res = run_bo(cond, arm, seed, cfg)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(res))
    tmp.rename(path)
    return str(path), f"{res['seconds']:.0f}s"


# --------------------------------------------------------------------------
# Collection
# --------------------------------------------------------------------------
def log_regret(v, fmin):
    return math.log10(max(v - fmin, 1e-12))


def paired(a, b):
    d = [x - y for x, y in zip(a, b)]
    n = len(d)
    m = sum(d) / n
    se = math.sqrt(sum((x - m) ** 2 for x in d) / (n - 1) / n) if n > 1 else float("nan")
    return m, se


def collect(out):
    rows = []
    for group, conds in GROUPS.items():
        for cond in conds:
            res = {}
            for arm in ARMS:
                files = sorted((Path(out) / cond.replace(":", "_")).glob(f"{arm}_s*.json"))
                res[arm] = {json.loads(f.read_text())["seed"]: json.loads(f.read_text()) for f in files}
            seeds = sorted(set.intersection(*[set(r) for r in res.values()])) if all(res.values()) else []
            if not seeds:
                continue
            fin = {a: [log_regret(res[a][s]["best"][-1], res[a][s]["f_min"]) for s in seeds] for a in ARMS}
            info = paired(fin["induced"], fin["composite"])
            prior = paired(fin["direct"], fin["induced"])
            same = sum(max(abs(u - v) for ru, rv in zip(res["induced"][s]["X"], res["composite"][s]["X"])
                           for u, v in zip(ru, rv)) < 1e-6 for s in seeds)
            maxdx = max(max(abs(u - v) for ru, rv in zip(res["induced"][s]["X"], res["composite"][s]["X"])
                            for u, v in zip(ru, rv)) for s in seeds)
            rows.append({"cond": cond, "seeds": len(seeds),
                         **{f"{a}": sum(fin[a]) / len(seeds) for a in ARMS},
                         "observe_h": info[0], "observe_h_se": info[1],
                         "prior": prior[0], "prior_se": prior[1],
                         "identical_traj": same, "max_dx": maxdx,
                         "curves": {a: [[log_regret(v, res[a][s]["f_min"]) for v in res[a][s]["best"]]
                                        for s in seeds] for a in ARMS}})
    Path(out).mkdir(parents=True, exist_ok=True)
    (Path(out) / "summary.json").write_text(json.dumps(rows))
    print(f"{'condition':18s} {'n':>3s} {'direct':>8s} {'induced':>8s} {'compos':>8s} "
          f"{'observe h':>15s} {'prior':>15s} {'same traj':>9s}")
    for r in rows:
        print(f"{r['cond']:18s} {r['seeds']:3d} {r['direct']:8.2f} {r['induced']:8.2f} {r['composite']:8.2f} "
              f"{r['observe_h']:+7.2f} ± {r['observe_h_se']:.2f} {r['prior']:+7.2f} ± {r['prior_se']:.2f} "
              f"{r['identical_traj']:3d} ({r['max_dx']:.0e})")
    return rows


def path_check(out, n0=5):
    """The identical-BO-runs corollary, checked without chaos: replay Composite's evaluated points and, at
    every iteration, compare the two Bayesian arms' posteriors of z on a
    Sobol grid.  Also report where the two BO paths first part by > 1e-6
    (near-ties in LogEI amplify 1e-12 rounding differences, so the paths can
    split late even though the posteriors agree)."""
    rows = []
    grid = SobolEngine(4, scramble=True, seed=5).draw(512).to(DTYPE)
    for cond in GROUPS["holds"]:
        dmean = dsd = 0.0
        split = []
        for f in sorted((Path(out) / cond.replace(":", "_")).glob("composite_s*.json")):
            rc = json.loads(f.read_text())
            ri = json.loads((f.parent / f.name.replace("composite", "induced")).read_text())
            Xc, Xi = torch.tensor(rc["X"], dtype=DTYPE), torch.tensor(ri["X"], dtype=DTYPE)
            diff = (Xc - Xi).abs().max(1).values
            bad = (diff > 1e-6).nonzero()
            split.append(int(bad[0]) - n0 if len(bad) else len(Xc) - n0)
            p = make_problem(cond, rc["seed"], Xc.shape[1])
            H, y, _ = p.observe(Xc)
            for t in range(n0, len(Xc) + 1):
                a, b = GaussianArm(p, "H"), GaussianArm(p, "aH")
                a.fit(Xc[:t], H[:t], y[:t])
                b.fit(Xc[:t], H[:t], y[:t])
                with torch.no_grad():
                    ma, sa = a.moments(grid)
                    mb, sb = b.moments(grid)
                # relative to the prior sd of z: a relative error of an sd that is
                # itself ~1e-6 next to a data point says nothing
                dmean = max(dmean, float((ma - mb).abs().max()) / p.sd_z)
                dsd = max(dsd, float((sa - sb).abs().max()) / p.sd_z)
        rows.append({"cond": cond, "max_dmean_over_sd": dmean, "max_dsd_rel": dsd,
                     "split_iter_median": sorted(split)[len(split) // 2], "split_iter_min": min(split),
                     "never_split": sum(s_ == len(Xc) - n0 for s_ in split)})
        print(rows[-1])
    (Path(out) / "path_check.json").write_text(json.dumps(rows, indent=1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", nargs="*", default=[])
    ap.add_argument("--conds", nargs="*", default=[])
    ap.add_argument("--arms", nargs="*", default=ARMS)
    ap.add_argument("--seeds", type=int, default=10)
    ap.add_argument("--seed0", type=int, default=0)
    ap.add_argument("--budget", type=int, default=30)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--out", default=str(OUT))
    ap.add_argument("--collect", action="store_true")
    ap.add_argument("--path-check", action="store_true")
    args = ap.parse_args()
    if args.path_check:
        path_check(args.out)
        return
    if args.collect:
        collect(args.out)
        return
    cfg = Cfg(budget=args.budget)
    conds = args.conds + [c for g in args.group for c in GROUPS[g]]
    jobs = [(c, a, s, cfg, args.out) for c in conds for s in range(args.seed0, args.seed0 + args.seeds)
            for a in args.arms]
    # slowest first so the pool drains evenly
    jobs.sort(key=lambda j: (j[1] != "induced" or not j[0].startswith("noisy"), j[1] != "direct"))
    with mp.get_context("fork").Pool(args.jobs) as pool:
        for path, msg in pool.imap_unordered(_job, jobs):
            print(f"{msg:>6s}  {path}", flush=True)


if __name__ == "__main__":
    main()
