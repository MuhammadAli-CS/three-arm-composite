# Protocol for the rerun with a learned prior (written before it ran)

**Question.** Does the gain from seeing h survive when neither method is given the prior?

**Change.** Composite and BlackBox-Induced get the same 63 candidate priors with equal weight, and
average over them by how well each explains what that method has seen: lengthscale 0.035, 0.07, 0.14,
0.28, 0.56, 1.12, 2.24; mean -1, -0.25, 0.5; standard deviation 0.6, 1.2, 2.4. The true values
(mean 0, sd 1, L as set) are not in the list. The Matern-5/2 form is still assumed and correct.
BlackBox-GP and random are unchanged.

**Settings.** Target, ripple rate 8 and pass/fail; L = none, 0.1, 0.2, 0.4, 0.8. The same functions,
starts and 100 draws as before, so each rerun is paired with its true-prior run.

**Primary outcome.** Induced - Composite in average regret, Holm over the 15 settings. Also reported:
its change from the true-prior run. Results are reported whichever way they come out.
