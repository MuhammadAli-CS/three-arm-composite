# Protocol, written before the grid was run

Written after timing one run (`shiftsq_c1`, draw 1, seed 0) and before any other.

**Question.** On $(z-c)^2$ with $c = 0, 0.5, 1, 2, 3$, fitted Composite beats
BlackBox-GP by 2.4 to 2.9 decades of final regret (paper v7, Table `tab:maps`).
How much of that is knowing $g$, and how much is seeing $h$?

**Arms.** `direct`, `induced_mle`, `composite_mle_crn`, all with fitted
hyperparameters. Secondary: `induced_true`, `composite_true`, which use the
generator's kernel and mean. See `three_arm/fiber_arms.py`.

**Runs.** Draws 0-3 with 5 initial designs, as in `three_arm/results_matern2`,
whose `direct` runs are reused. Then new draws 4-15 with 2 initial designs.
Injective controls (`identity`, `exp_b1`, `sinh_b1`, `mono3`, `mono5`): draws
0-3 with 2 initial designs.

**Outcomes.** Primary: final log10 regret after 40 evaluations, as in the paper,
floored at 1e-14. Secondary: log10 regret averaged over the 40 evaluations,
because the final value can saturate, and evaluations until the regret is below
1e-4.

**Statistics.** Differences are paired by draw and initial design, averaged
within a draw, and the error and two-sided t test use the draw means. Knowing
$g$ is `direct - induced`, seeing $h$ is `induced - composite`. The mean over the
five squares is the headline, since the maps share the same draws.

**Reading.** On the controls `induced - composite` has to be 0. If it is also
about 0 on the squares, the paper cannot credit the gain there to seeing $h$.
