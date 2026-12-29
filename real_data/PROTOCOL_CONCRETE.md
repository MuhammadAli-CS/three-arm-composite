# Why does Composite do badly on concrete?

Written and committed on 2026-12-29, before any run below. It is a follow-up, chosen after seeing the loss in `gated.md`. The results there stay the main ones.

## What was already known from the stored runs (looked at first, so not a test)

- The loss of refitted Composite to BlackBox-GP is -0.137 nAUC in the 52 trials that start without a passing mix and -0.023 in the other 48. Of the ten passing mixes, nine score 0.74 or more, so nAUC here mostly measures how soon the first pass is found (experiment 12.5 for Composite and 8.3 for BlackBox-GP in those 52 trials).
- Before the first pass every score is 0, so BlackBox-GP has nothing to model and picks the design it is least certain about: it spreads out.
- Fitted on the whole pool, the slump GP cannot tell which mixes pass: leave-one-out Brier score 0.094, against 0.088 for always saying "10%". On `agnw` it is 0.053 against 0.249.
- "Knowing g" with fixed settings is -0.034 ± 0.015, which is only 2.3 standard errors. It is not established that knowing g hurts.

## Explanations and tests

All real-data runs use the 100 stored trials, starting designs and budget, on `concrete` and `agnw`. "Refitted" and "fixed" are as before. The metric is nAUC. A difference counts if it exceeds 3 standard errors.

1. **The loss is in the search for the first pass.** Run Composite with BlackBox-GP's own choices until the first pass, then Composite ("spread first"), so both are identical up to that point. Supported if this beats Composite and recovers at least half of the 0.081. Ruled out as the main cause if it recovers less than a quarter.
2. **Composite chases strong mixes when it cannot tell which ones pass.** Its choice before a pass is the chance of passing times strength. Run Composite choosing by the chance of passing alone until the first pass ("pass first"), refitted and fixed. Supported if it beats the matching Composite. Otherwise not.
3. **Refitting gives poor settings from few experiments.** Refit one GP only and keep the other fixed: slump fixed, or strength fixed. Whichever one, when fixed, beats refitted Composite is the one whose fit costs. If neither does, the refitting explanation is not supported.
4. **Fixed settings: the slump GP is wrong for these data, or this pool is just unlucky.** Draw 60 made-up pools from the two GPs fitted to the concrete data, with the same mixes, and place the limits at the same ranks, so ten pass. There the model is right, and Composite (fixed) and BlackBox-Induced use the true GPs. Run 10 trials per pool of all six methods. Estimate the spread between pools after removing the within-pool error, and from it the share of right-model pools whose 100-trial average would be as low as the real one, for "knowing g" (-0.034) and for the refitted total (-0.081).
   - If knowing g helps on average there and at most 5% of pools would look as bad, a wrong model is the better explanation.
   - If more than 5% would, bad luck with this one pool cannot be ruled out.
   - If knowing g does not help on average even there, the loss needs no wrong model.

## One fix

Composite refitted with a standard prior on the lengthscales instead of plain maximum likelihood: log-normal with location sqrt(2) + log(d)/2 and scale sqrt(3) (Hvarfner et al. 2024), for inputs scaled to [0, 1], with the upper limit on lengthscales raised from 4 to 40 so that the prior and not the limit decides. One version, no tuning. BlackBox-GP gets the same prior, so the change is not made only for Composite. It counts as a fix only if Composite with the prior beats refitted Composite on `concrete` and does not lose to it on `agnw`. It is reported as chosen after the loss, whichever way it goes.
