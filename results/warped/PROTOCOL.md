# Protocol, written before the grids were run

Written after one practice function (draw 100, one start, three squares), which is
not part of the grid. The warps, priors and starts were not changed after it. On
it the warped methods already ended lower than BlackBox-GP on two squares.

**Question.** How much of the gain credited to knowing $g$ does a black-box GP
recover if it learns an increasing transform of the score (Snelson et al., 2004)?

**Arms.** `warped_tanh` (primary, the 2004 warp with three tanh terms) and
`warped_power` (secondary, a Box-Cox warp with a learned shift, which contains the
square root and so is generous on squares). Both see y only. See
`three_arm/warped_arm.py`. `warped_identity` is a control: the same code and
restarts with no warp, to separate the warp from the extra restarts.

**Squares.** $(z-c)^2$, $c = 0, 0.5, 1, 2, 3$, draws 0-15, initial designs 0 and 1,
with all settings, seeds, candidate pools and normals of `run_squares.py`. The
stored BlackBox-GP, BlackBox-Induced and Composite runs are reused. All first
designs run before the second ones.

**Outcomes.** As in `results/squares_split/PROTOCOL.md`: final log10 regret is
primary, regret averaged over the run and evaluations to 1e-4 are secondary.
Errors are clustered by function draw. The recovered share is
(BlackBox-GP - Warped) / (BlackBox-GP - Induced), with a bootstrap over draws.

**Reading.** If the share is well above 0, "knowing g" in the paper has to be split
into what a flexible black box can learn and what needs g itself.

**Simulators.** Added after one timing trial (trial 0) on shampoo, cooling and the
coating target, before the rest. All 15 settings of `applications/exact_bo.py`, 30
trials, `warped_tanh` only, kernel and warp fixed per trial on the same 256-design
scan as BlackBox-GP's hyperparameters. Outcome: nAUC with the bounds of
`exact_split.py`, paired over trials, BlackBox-Induced from the exact runs (both
sampler efforts averaged on the gated ones). Tied scores: see
`applications/warped_bo.py`.

**Change after 5 runs of the squares grid.** One tanh run took 9 minutes, because
the fitting routine restarted itself many times. Each start now gets one L-BFGS run
of at most 300 iterations, and the tanh warp has two fixed starts plus the previous
fit instead of three. The 5 runs were
discarded without looking at their regrets, and repeated. The simulator runs have
their own fitting code and keep all three starts (`applications/warped_bo.py`).
