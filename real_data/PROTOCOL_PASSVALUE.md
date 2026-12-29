# A baseline that models pass/fail separately

Written and committed on 2026-12-29, before this baseline was run on either problem, but **after** the results in `gated.md` were seen. It was added because BlackBox-GP did no better than random search on `agnw`, so beating it says little.

## Method

`PassValue`, as in `applications/extended_bo.py`: a GP classifier for the chance of passing, times expected improvement from a GP on the scores of passing designs. It sees only the score, like BlackBox-GP, but knows that 0 means a failure. Before the first pass it takes the design farthest from those tried; with one pass, the design most likely to pass. One change from that file: the GP on passing scores fits a noise term, with the same kernel and code as the other methods here. The original has none, which would handicap it on measured data. Hyperparameters are refitted at every step, as a user would do and as for refitted Composite. One version is run, with no tuning.

Same 100 trials, starting designs and budget as `PROTOCOL_GATED.md`, on both problems, so all differences pair with the stored runs. Those runs are not changed.

## How the result will be read

The metric is nAUC, as before. For each problem, using refitted Composite:

- **Composite − PassValue above zero by more than 3 standard errors:** the gain survives a baseline that handles failures. If PassValue also beats random by more than 3, that baseline is not a weak one.
- **Within 3 standard errors:** the gain over BlackBox-GP is not shown to be more than BlackBox-GP's poor handling of failures, and the claim that Composite helps a user on that problem is withdrawn.
- **Below zero by more than 3:** Composite loses to it, and the claim is withdrawn.

`agnw` decides, as before. The "seeing h" result does not depend on this baseline, because it compares Composite with BlackBox-Induced. The secondary metrics are reported too.
