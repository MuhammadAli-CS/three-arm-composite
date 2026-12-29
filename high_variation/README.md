# High-variation experiments

**Seeing h speeds up BO when the score varies quickly because g is wiggly, or is pass/fail. On plain
target matching it adds nothing at any roughness. With no covariance, nothing helps.**

![BO](figs/bo.png)

## Setup
A score f = g(h) can vary quickly for two reasons, and we vary them separately:
- **h is rough:** lengthscale L of h from 1.6 (smooth) to 0.05 (rough), plus "none" (no covariance).
- **g is wiggly:** f = exp(-(h-1.5)^2/2) cos(w (h-1.5)) with ripple rate w = 0, 2, 4, 8. w = 0 is target
  matching. Ripples loosely resemble interference fringes against film thickness.
- **Pass/fail:** f = Phi(h1) if h2 <= c, else 0, with 30% passing on average.

400 designs in the unit square, Matern-5/2, 5 random starts and 25 evaluations, expected improvement,
100 random functions per setting, no noise. Composite and BlackBox-Induced share the true prior, so
their difference is only the value of seeing h. BlackBox-GP is fitted to f. Regret is
(best - found) / (best - average design), averaged over the 25 evaluations. Fixed in advance in
`PROTOCOL.md` (draws per setting were raised from 60 to 100 before the grid ran).

## BO results
Regret saved by seeing h (Induced - Composite), mean ± standard error; full table in `results/tables.md`.

| L | target | ripple 2 | ripple 4 | ripple 8 | pass/fail |
|---|---|---|---|---|---|
| none | +0.003 ± 0.004 | +0.022 ± 0.019 | +0.050 ± 0.026 | +0.025 ± 0.019 | +0.008 ± 0.014 |
| 0.05 | +0.001 ± 0.002 | +0.036 ± 0.012 | **+0.069 ± 0.018** | +0.038 ± 0.014 | +0.027 ± 0.014 |
| 0.1 | -0.002 ± 0.003 | +0.027 ± 0.015 | +0.036 ± 0.014 | +0.034 ± 0.011 | **+0.047 ± 0.012** |
| 0.2 | +0.001 ± 0.003 | +0.027 ± 0.012 | **+0.048 ± 0.012** | **+0.055 ± 0.012** | **+0.073 ± 0.016** |
| 0.4 | -0.000 ± 0.001 | +0.015 ± 0.009 | **+0.025 ± 0.006** | **+0.043 ± 0.007** | **+0.076 ± 0.014** |
| 0.8 | +0.000 ± 0.000 | +0.006 ± 0.002 | +0.006 ± 0.002 | **+0.019 ± 0.003** | **+0.044 ± 0.011** |
| 1.6 | +0.000 ± 0.000 | +0.001 ± 0.000 | +0.002 ± 0.001 | **+0.009 ± 0.002** | **+0.025 ± 0.007** |

Bold: p < 0.05 after Holm correction over all 35 settings.

- At L = 0.4, seeing h cuts average regret by 46% with ripple 8 (0.094 to 0.051) and by 64% with
  pass/fail (0.118 to 0.042).
- **It is mostly speed.** For L >= 0.4 both methods end at about zero regret. At the end of the run a
  difference remains mainly for L = 0.05 to 0.2 (0.02 to 0.04 at ripple 4 and 8).
- **Knowing g is worth more than seeing h** with ripples, by about 5 to 20 times at L = 0.1 to 0.8 for
  ripple 4 and 8. That includes knowing the prior, since BlackBox-GP has to fit its own. BlackBox-GP is often no better than random there.

## Rerun with a learned prior
**The gain from seeing h survives when neither method is given the prior.**

![learned](figs/learned.png)

Composite and BlackBox-Induced average over the same 63 candidate priors (mean, standard deviation,
lengthscale), weighted by the data each one sees. The true values are not in the list. Same functions and
starts as above; plan fixed in `PROTOCOL_LEARNED.md`, full table in `results/tables_learned.md`.

| Regret saved by seeing h, average over L = 0.1 to 0.8 | true prior | learned prior | change |
|---|---|---|---|
| target | -0.000 | +0.001 | +0.001 ± 0.001 |
| ripple 8 | +0.037 | +0.040 | +0.002 ± 0.005 |
| pass/fail | +0.060 | +0.066 | +0.006 ± 0.006 |

- After Holm correction over 15 settings, the gain is significant at L = 0.2, 0.4 and 0.8 with ripple 8, and
  at L = 0.1 to 0.8 with pass/fail. It is not at L = 0.1 with ripple 8 (+0.014 ± 0.010).
- Nothing is significant on the target or with no covariance.
- Knowing g still saves about 3 to 12 times more than seeing h with ripple 8. With pass/fail the two are
  closer (0.1 to 2 times).
- Three times the sampling effort for BlackBox-Induced leaves the gap unchanged (`check_effort_learned.py`).

## Prediction results
![prediction](figs/prediction.png)

- The gain is zero with no covariance, rises, then falls as h gets smoother, as the theory says.
- More ripples move the peak to higher correlation (0.60, 0.80, 0.94, 0.985 for w = 0, 2, 4, 8).
- With one observation the gain is at most 4% of Var f. With ten it reaches 29% (w = 8, L = 0.8).
- **Prediction gain does not locate the BO gain.** At w = 8 prediction gains most at L = 0.8, BO at L = 0.2.
  A likely reason, not tested: BO samples close to good points, not at random.
- The closed formula joining the two limits works for the target rule (worst error 13% of the peak) but
  fails with ripples: 2.2, 24 and 346 times the peak at w = 2, 4, 8. Its limits still hold; the
  middle does not.

## Checks
- `check.py`: Induced against full listing of histories, rejection sampling, and Composite where g is
  one-to-one. All 18 pass.
- `check_thinning.py`, `check_effort.py`: keeping 1000 or 4000 histories gives the same BO gap at w = 8
  within error.
- `check_control.py`: with no covariance, Induced - Composite is -0.005 ± 0.012, +0.019 ± 0.015,
  +0.001 ± 0.011 on 300 new draws (w = 2, 4, 8). It was run because the grid showed +0.050 ± 0.026 at w = 4.

## Limits
The kernel form is correct even in the learned-prior rerun, and that rerun skips ripples 2 and 4. One hidden response (two for pass/fail), two
dimensions, finite pool, no noise. Nothing here is a real problem.

    python check.py; python predict.py; python run_grid.py; python analyze.py
    python check_learned.py; python run_learned.py; python analyze_learned.py
