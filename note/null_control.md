# Null control for the channel split (BlackBox-Induced MCMC)

**Verdict: the split stands.** On a gate that never fails, where Composite and
BlackBox-Induced must agree, the measured Composite − Induced gap is
**−0.001 ± 0.002 nAUC** (96 paired runs, Composite ahead in 51/96). It does not
move with design clustering. The +0.41-decade bias in the README (Open
problem 1) does not show up here: the final gap in decades is **+0.01 ± 0.10**.
A heavier sampler shows the default chain under-mixes a little on the gated
problems. Induced gains +0.01 to +0.02 (within noise), about the same in the
binding and slack conditions. So the paired binding − slack contrast survives,
and the information-channel *levels* carry a ~0.02 sampler caveat.

## Setup

`bind_I1_r20_never` (three_arm/constraints.py) is the binding experiment
(S9, note/gated_props.tex §exp) with the threshold set to +∞. It uses the same
eight h₀ draws, the same `out` constraint draws, Sobol initial designs (5 points),
budget 40, RBF exact prior, d = 6 and lengthscale 0.5. The acquisition is the same, and
`LatentArm` keeps the binding grid's settings (noise 1e-2, 2 chains, burn 500/150, keep 200,
thin 2, ESS only). Since the gate never fails, f = h₀ and both arms observe h₀
exactly through y, so the true Composite − Induced gap is 0. The run uses 12 initial designs
per draw (the S9 grid used 4).

The binding conditions were also rerun with per-run diagnostics: design
clustering (mean / min nearest-neighbour distance of the evaluated points, in
lengthscales), ESS acceptance and posterior spread (u_lost). They were then rerun with
`latent_heavy`: 4 chains, 3× burn-in, 6× thinning, and the same 200 kept draws.

```
./three_arm/null_control.sh             # resumable; OMP_NUM_THREADS=1
python three_arm/null_tables.py --json results/null_control_summary.json
```

## Results (nAUC, paired, ± 1 SE, positive favours Composite)

**1. Null (truth 0).** Comp − Induced = −0.001 ± 0.002 over 96 runs. Per draw,
the gap ranges from −0.005 to +0.004, and no draw is beyond 1 SE. Regressed on the latent
arm's design clustering it shows no trend: slope on mean NN distance +0.003 ± 0.009
(r = 0.04) over a range of 0.25–1.10 lengthscales, slope on min NN distance −0.001 ± 0.020,
and slope on u_lost +0.002 ± 0.012. ESS acceptance is 1.000 in every fit, so
it carries no signal. Clustering-predicted bias for each S9 condition is −0.001.

**2. S9 conditions reproduce bit for bit.** All 320 composite/latent traces from
the rerun are identical to the stored `results/constraints_bind`. The
binding designs are slightly *less* clustered than the slack ones (NN 0.76 vs
0.68 at ρ = 20%), but in the null the bias does not depend on clustering anyway.

| condition | Comp − Ind (default) | Comp − Ind (heavy) | Ind(heavy) − Ind |
|---|---|---|---|
| ρ=20% outside (binds) | +0.121 ± 0.018 | +0.102 ± 0.020 | +0.019 ± 0.027 |
| ρ=20% most slack | +0.065 ± 0.014 | +0.054 ± 0.022 | +0.011 ± 0.022 |
| **out − slack** | **+0.056 ± 0.023** | **+0.048 ± 0.025** | +0.008 ± 0.030 |

At ρ = 50% the out − slack contrast stays at +0.060 ± 0.019 (default sampler).
The heavy sampler was not run there. The script resumes it if needed (~40 min).

## What this means for the paper

* **Information channel (Composite − Induced):** the MCMC adds no measurable
  bias where the posterior is easy (null), and it does not vary with design. On the
  gated problems, better mixing raises Induced by ~0.01–0.02 (n.s.) in
  both conditions alike. Report the paired out − slack contrast as the
  result (+0.056 ± 0.023, or +0.048 ± 0.025 with the heavier sampler). Quote the
  levels (+0.12 / +0.07) as "up to ~0.02 lower with more MCMC". No correction
  term is needed.
* **Why the README's +0.41 decades does not transfer:** that number is a
  final log-regret difference on `identity` with `run.py`. Final log regret is a very
  noisy single-point metric (here its SE is 0.10 decades against a mean of 0.01). nAUC
  over the whole trace is what S6/S9 report, and on it the null is flat.
* **Scope:** this is the S9 (gated, indicator) setting. S6 uses the same
  `LatentArm` on a different outer map. The null result (no bias when h is
  recoverable from y) should carry over, but S6 was not rerun here.
* **Prior channel (Induced − BB-GP), README Problem 4:** Induced gets the
  generator's exact kernel and BB-GP fits its own, so this channel mixes "knowing g"
  with "knowing the hyperparameters". S2's 1.1–2.6 decades is therefore an upper
  bound on the value of knowing g. The control above does not address this.
  `null_control.sh` step 4 (BB-GP vs Composite-CRN on the null, both MLE) is
  queued but not run.

Files: `results/null_control/`, `results/constraints_bind_diag/`,
`results/constraints_bind_heavy/`, `results/null_control_summary.json`.
