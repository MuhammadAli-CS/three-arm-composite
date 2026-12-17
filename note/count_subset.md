# Constraint count and sub vs full, redesigned (2026-12-09)

Code: `three_arm/constraints.py` (new `_p` names and `rot` structure), `three_arm/arms.py`
(known prior with per-constraint input projections, so BlackBox-Induced and known-prior
Composite are exact on `sub`/`rot`), `three_arm/constraints_count_grid.sh` (grids a, b, c),
`three_arm/count_subset_tables.py` (tables, regressions, figure
`figures/constraint_count_subset.png`). Full numbers: `results/constraints_count/SUMMARY.txt`.

Setup for all grids: d = 6, lengthscale 0.5, hard indicator gate, n0 = 5, budget 60, 4 function
draws x 5 initial designs, designs that start feasible dropped. Gain = paired difference in
evaluations to the first feasible point (T, 61 = never), BlackBox-GP minus Composite (fitted
hyperparameters) unless named. Arms: random, BlackBox-GP, GP classifier, BlackBox-Induced,
Composite (known prior), Composite (fitted). The fitted Composite uses the same Monte Carlo
normals at every candidate, as BlackBox-GP does (the PR 6 fix, arm `composite_mle_crn`). The old
sampler (`composite_mle`) is kept in the tables as "fitted, old". The fix changes no conclusion; every
fitted-gain number below moved by less than 1 SE. Runs stop at the first feasible point (lossless for
the 0/1 objective).

## (a) Number of constraints I, at a fixed per-constraint pass rate p

Grid: I in {1,2,3,4} x p in {0.4, 0.2, 0.1} (I=4, p=0.1 left out: joint rate 1e-4), RBF draws,
every h_i on all of x. Joint feasible rate runs from 0.4 to 0.0008.

| | per extra constraint | per decade rarer |
|---|---|---|
| naive slope at fixed p (rarity grows with I) | +9.8 ± 2.3 | – |
| regression on I and log10(joint rate): fitted gain | +5.5 ± 2.6 | +12.2 ± 3.0 |
| same, observing h (Induced → Composite) | +4.8 ± 1.6 | +14.6 ± 2.2 |
| same, knowing g (GP → Induced) | +0.7 ± 2.7 | −1.1 ± 3.2 |
| BlackBox-GP's own T (negative = slower) | −4.7 ± 2.4 | −19.7 ± 2.7 |
| Composite (fitted) own T | +0.9 ± 0.6 | −7.5 ± 0.8 |

SEs clustered by (problem, draw), 139 pairs. Robust to dropping I=1, to only cells with
joint rate ≤ 5%, and to a quadratic in log rarity (I coefficient +5 to +7, about 2 SE each time).

**Verdict.** At a fixed per-constraint pass rate, more constraints clearly mean a bigger gain,
but most of that is rarity: each constraint multiplies the joint rate by p. At a fixed joint rate
the residual per-constraint effect is about +5.5 evaluations, roughly 2 SE. It comes entirely from
BlackBox-GP getting slower with more constraints while Composite does not. Recommended wording:
"the gain grows as feasibility gets rarer; adding constraints at a fixed pass rate is one way that
happens". Report the at-fixed-rarity effect as suggestive, not as a separate claim. In the paper the
middle panel of the figure shows the effect most directly: near a 3% joint rate, I = 4 gives
+27.1 ± 5.3 and I = 2 gives +7.2 ± 4.7.

## (b) Sub vs full with per-constraint difficulty matched (RBF, all arms)

Each structure uses the same per-constraint pass rate p. `sub`: h_i on its own block of
b = 6/I inputs. `rot`: h_i on its own random b-dimensional subspace (same per-constraint
difficulty as `sub`, but overlapping and not axis-aligned). `full`: h_i on all 6 inputs. Cells
(I, p) = (2, 0.045), (2, 0.1), (3, 0.1), (3, 0.2). In `rot`, overlapping low-dimensional
constraints are strongly dependent, so the joint rate swings across draws (4 of 12 draws at
I = 3 had no feasible point at all and were replaced by draws 4 and 5). The regression below
therefore controls for log joint rate and I.

| outcome | sub − full | rot − full | sub − rot |
|---|---|---|---|
| fitted gain (GP → Composite, fitted) | **+12.1 ± 5.1** | −3.2 ± 6.2 | **+15.3 ± 5.5** |
| observing h (Induced → Composite) | +15.8 ± 3.4 | +13.1 ± 4.1 | +2.7 ± 3.8 |
| knowing g (GP → Induced) | +2.3 ± 5.1 | −6.0 ± 4.9 | +8.3 ± 4.7 |
| BlackBox-GP's own T (negative = slower) | −7.5 ± 4.5 | +3.9 ± 5.8 | −11.4 ± 5.3 |
| Composite (fitted) own T | +4.6 ± 1.4 | +0.7 ± 1.7 | +3.9 ± 1.3 |

With RBF draws, once per-constraint difficulty is matched, the GP on y no longer benefits from
`sub` (it is slightly slower), and the fitted Composite gain is about 12 evaluations larger in `sub`
than in `full`. The `rot` control shows where that comes from. Observing h helps as much with
rotated low-dimensional constraints as with blocks, because each h_i is a low-dimensional
function either way. The fitted Composite only cashes in when the subspace is an axis-aligned
block, because its per-output ARD can switch off irrelevant inputs but cannot find a rotated subspace.

## (c) Kernel check: the same matched sub vs full cells with Matérn-5/2 draws

The earlier, mixed result used Matérn draws, so the matched cells were rerun with them
(random, BlackBox-GP, fitted Composite).

| outcome | sub − full |
|---|---|
| fitted gain | −0.7 ± 6.0 |
| BlackBox-GP's own T | +12.0 ± 5.0 (faster in sub) |
| Composite (fitted) own T | +11.4 ± 2.9 (faster in sub) |

With rougher Matérn draws, `sub` speeds up the GP on y and Composite by the same ~12 evaluations,
so the gain does not change. Per-cell results go both ways (sub larger at (2, 0.045) and (3, 0.1),
full larger at (3, 0.2)). Two cells for `full` are censored (BlackBox-GP never finds a feasible point),
which compresses those gains.

**Verdict on M5.** The claim "the gain is larger when each h_i depends on its own subset of inputs"
holds with smooth (RBF) draws and fails with Matérn draws, even with difficulty matched.
I recommend dropping it as a headline mechanism. What holds under both kernels is narrower:
Composite itself gets faster when each output has its own inputs (+4.6 RBF, +11.4 Matérn, both
well over 2 SE), and the "observing h" channel helps when each h_i is low-dimensional, whether or not it is
axis-aligned. If kept, state M5 as a property of the method (per-output ARD exploits
block structure), not as a growth in the gain over BlackBox-GP.
