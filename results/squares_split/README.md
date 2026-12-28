# Does seeing h help on squares?

**Not by the end of the run. Composite gains 2.5 decades of final regret over
BlackBox-GP on $(z-c)^2$, and essentially all of it comes from knowing $g$.**

Mean over $c = 0, 0.5, 1, 2, 3$, 16 function draws, 220 paired runs, errors
clustered by draw, fitted hyperparameters:

| Final log10 regret | 4 draws of the paper | 12 new draws | all 16 |
|---|---|---|---|
| Knowing $g$ (BlackBox-GP to BlackBox-Induced) | +2.51 ± 0.24 | +2.48 ± 0.19 | **+2.49 ± 0.15** |
| Seeing $h$ (BlackBox-Induced to Composite) | +0.40 ± 0.31 | -0.12 ± 0.23 | **+0.01 ± 0.19** (p = 0.97) |
| Total | +2.91 ± 0.16 | +2.35 ± 0.19 | +2.49 ± 0.16 |

![curves](squares_split.png)

The 95% interval for seeing $h$ is about -0.4 to +0.4 decades, so a small effect
is not excluded. No single $c$ shows a significant one in final regret either.

**There is a small early advantage.** With the true prior, regret averaged over
the run is better by +0.25 ± 0.07 decades (p = 0.004), and Composite reaches 1e-4
about one evaluation sooner (0.86 ± 0.26). With fitted hyperparameters the same
two outcomes give +0.15 ± 0.11 and 0.60 ± 0.55, neither significant. Looking at
the curves afterwards, the fitted gap is 0.3 to 0.4 decades between 2 and 10
evaluations and is gone by 30. Those time points were not chosen in advance.

**Controls.** For the five injective $g$ the two should agree. Seeing $h$ gives
+0.01 ± 0.01 with the true prior and +0.04 ± 0.08 fitted (8 runs each). The
fitted runs are not identical because rounding differences grow after about 12
evaluations.

## How BlackBox-Induced is built

$y$ is exact, so on a square it gives $|h - c|$ exactly and hides the sign. The
posterior is a weighted set of sign vectors (`three_arm/fiber_arms.py`).
Hyperparameters maximize the likelihood summed over sign vectors, with
Composite's priors, optimizer and Monte Carlo normals.

- `three_arm/check_fiber.py` compares it with listing all 4,096 sign vectors, and
  with Composite where they must agree. All pass.
- `three_arm/check_em.py` restarts the fit from the true $h$. It never found a
  better objective by more than 0.5 (0 of 175 fits, on 5 draws), so the
  optimizer is not what separates the methods.

## Earlier runs that said otherwise

`results/main` has a BlackBox-Induced on these squares (`latent`), and there
seeing $h$ appeared to give 1.7 to 3.2 decades. Do not use those numbers. That
sampler gave $y$ a noise of 1e-2, while the runs reach regrets of 1e-8, so it
could not separate its own best points. The main README already calls those
numbers untrustworthy. That the noise is the whole explanation is my reading; it
was not isolated in a test.

## Limits

- One response, six dimensions, 40 evaluations, noiseless.
- Both methods that know $g$ end near 1e-8, which may be close to what the
  acquisition function can resolve. That could hide a difference at the end, but
  not the early part of the curves, where knowing $g$ already dominates after
  about 5 evaluations.
- Says nothing about gates, maxima or several responses, where BlackBox-Induced
  was run separately and seeing $h$ did help.

Outcomes and statistics were fixed in `PROTOCOL.md` before the grid ran.

    python three_arm/run_squares.py            # resumable
    python three_arm/squares_tables.py         # tables.md
    python three_arm/squares_fig.py
