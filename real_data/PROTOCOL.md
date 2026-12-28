# Protocol: pool-based BO on real experimental data

Written and committed on 2026-12-28, before any optimization was run on these data. Earlier work on the data covered only file checks: counts, replicate spread, recomputing the published scores, principal components of the spectra, and how many propeller runs cover each advance ratio. Deviations go in a dated section at the end.

## Question

On real measurements with a known score rule g, does Composite find good designs faster than BlackBox-GP, and how much of that comes from observing h (Composite against BlackBox-Induced)?

## Problems

| Name | Inputs | Intermediates h | Score g | Pool |
|---|---|---|---|---|
| `agnp` | 5 flow settings | 5 principal-component scores of the absorbance spectrum | published spectrum match | 164 |
| `perovskite` | 6 process settings | Jsc, Voc, FF | Jsc x Voc x FF | 108 |
| `propeller` | diameter, chord and blade angle at 75% radius, rotation speed | CT, CP at advance ratio J = 0.5 | J CT / CP | 299 |
| `propeller_peak` | as above | CT, CP at J = 0.3, 0.4, 0.5, 0.6, 0.7 | max over J of J CT / CP | 218 |
| `perovskite_log_shared` | as `perovskite` | log Jsc, log Voc, log FF, one shared kernel | sum | 108 |
| `perovskite_log` | as `perovskite` | same, separate kernels | sum | 108 |
| `agnp_noisy`, `perovskite_noisy` | as above | one random replicate per design | as above | as above |

**Primary problems:** `agnp`, `perovskite`, `propeller`. The rest are secondary.

- **What one experiment is.** Nanoparticles: one flow setting. Solar cells: one process setting. Propellers: one propeller at one nominal speed (rounded to 1000 rpm), and not one point on a tunnel sweep. J is fixed, as a flight condition would fix it. J = 0.5 was chosen because about as many designs cover it as any other value. `propeller_peak` instead uses the whole sweep of an experiment.
- **Repeats, main problems.** h is averaged over the replicates of a design, then g is applied to the average. The pool is then a fixed table, and no design is visited twice. All devices are kept, including nearly dead ones. Averaged values are still noisy, so every GP has a fitted noise term.
- **Repeats, noisy problems.** Each trial draws one device or droplet per design, and every method sees that draw. Performance is judged with the averaged score.
- **Spectra.** 421 wavelengths can't each get a GP. Spectra are thinned to every 5 nm and reduced to 5 principal components, chosen as the smallest number with an RMS score error below 0.01. The score of the reconstructed spectrum is used as the truth, so g is exactly known. The components come from the whole pool. Composite and BlackBox-Induced both use them.
- **Propellers** are limited to those with a published blade geometry file. Runs of the same propeller and nominal speed are merged. In g, CP is floored at 0.005 and efficiency limited to [-1, 1], which matters only for GP samples.
- **Controls.** For `perovskite_log_shared` theory predicts no difference between Composite and BlackBox-Induced. For `perovskite_log` it does not promise exactly zero.

## Methods

1. **Composite** and **BlackBox-GP**, hyperparameters refitted by maximum likelihood after every experiment. This is what a user would run. Their difference is the *total gain*.
2. **Composite (fixed)**, **BlackBox-Induced**, **BlackBox-GP (fixed)**, hyperparameters fitted once on the whole pool, as in `applications/induced_bo.py`. This uses information a user would not have, equally for the three. Composite (fixed) minus BlackBox-Induced is the *gain from observing h*. BlackBox-Induced minus BlackBox-GP (fixed) is the *gain from knowing g*.
3. **Random search.**

All GPs: zero mean on standardized outputs, Matern-5/2 with one lengthscale per input, plus noise. Acquisition: Monte Carlo expected improvement with 256 common normals, maximized over all unvisited designs. The incumbent is the best observed score. In the noisy problems it is the highest posterior mean among visited designs, and the predicted value excludes noise.

## Budget and metrics

- 5 random initial designs, then 30 experiments. 50 trials, paired: all methods share the initial designs and normals.
- **Primary metric:** nAUC of the best score so far, scaled so that 0 is the pool median and 1 is the pool best, and clipped to [0, 1]. In noisy problems the curve is the averaged score of the design each method would recommend (random search: best observed).
- **Secondary:** scaled score at the end, and the share of trials that found the pool's best design.
- Report the paired mean difference with its standard error. The trials vary only the starting designs. There is one real dataset per problem, so the errors say nothing about other datasets.
- All problems are reported, including no gain or a loss.

## Deviations and additions

- 2026-12-28, after the results: `diagnose.py` (leave-one-out predictions, residual correlations) was added to explain them. No setting was changed and nothing was rerun.
- One trial of each problem was run first, for timing only. Those trials are kept as trial 0. The only code change afterwards hides optimizer warnings.
