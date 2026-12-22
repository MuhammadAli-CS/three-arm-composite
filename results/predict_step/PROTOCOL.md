# Test plan: does the one-step gain predict which benchmarks gain most?

Written and committed before any number below was computed. The first formula, Delta averaged over the
whole space, failed on these same settings (Spearman 0.15 without the dryer controls).

## The formula
Let b = max F be the best score so far. It is known to both methods. For a data set D let
EI_D(x) = E[(f(x) - b)^+ | D], and let x_D maximise EI_D over a finite candidate set C. Define

    Gamma = E[ EI_H(x_H) - EI_H(x_F) ] = E max_x EI_H(x) - E max_x EI_F(x).

This is the extra expected improvement from the next evaluation when h is observed.

Claim: 0 <= Gamma <= ( sum_{x in C} E Var(EI_H(x) | F) )^{1/2}, and Gamma = 0 iff x_F almost surely
also maximises EI_H.
Proof: b is a function of F and F is a function of H, so E[EI_H(x) | F] = EI_F(x). Hence
E EI_H(x_F) = E EI_F(x_F) = E max EI_F, which gives the equality of the two forms. EI_H(x_H) >= EI_H(x_F)
gives the lower bound and the equality case. For the upper bound,
max EI_H - max EI_F <= max_x |EI_H - EI_F| <= (sum_x (EI_H - EI_F)^2)^{1/2}; take expectations and use Jensen.

It is the earlier gain with f replaced by (f - b)^+, so only regions that can beat the incumbent count.

## Predictors (all three will be reported)
All use random designs, averaged over n = 5, 15, 30, with |C| = 512 random candidates, divided by
max f - median f over the candidates (the scale used by nAUC).
1. PRIMARY `model`: Gamma with h drawn from the fitted prior. Uses the model only.
2. `plugin`: EI_H(x_H) - EI_H(x_F) computed from data of the real simulator. Uses the model and real designs.
3. `realised`: (f(x_H) - b)^+ - (f(x_F) - b)^+ on the real simulator. This is one real BO step, so it is
   less a prediction than a check that one step resembles a full run.

## Outcome and criterion
Measured gain: nAUC(Composite fixed) - nAUC(BlackBox-Induced), results/applications_induced/split.json.
Main statistic: Spearman over the 15 settings that are not dryer controls. 95% interval from a bootstrap
that resamples the benchmark families, because variants of one simulator are not independent.
We say a predictor works if Spearman >= 0.6 and the interval excludes 0. The controls should give about 0.
Sizes: 4 fitted priors x 6 designs per setting. No other variant will be tried on these settings without
being reported as an extra.

## Status
Stopped partway on 2026-12-22 at Ali's request. The .npz files here are an incomplete run, saved so it can resume.
No result or correlation has been looked at.
