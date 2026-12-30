# How much of "knowing g" can a warped GP learn?

**About half on the squares. The rest, 1.1 to 1.5 decades of final regret, still needs g.**

BlackBox-Warped puts a GP on a learned increasing transform of the score (Snelson, Ghahramani and
Rasmussen, 2004). It sees y only and knows neither g nor h.

![curves](warped.png)

## Squares

Mean over $(z-c)^2$, c = 0, 0.5, 1, 2, 3; 16 function draws, 160 paired runs, errors clustered by draw.
BlackBox-GP ends at -5.32, BlackBox-Induced at -7.83 (log10 regret).

| final regret, decades | gain over BlackBox-GP | share of the "knowing g" gain (95%) | knowing g beyond the warp |
|---|---|---|---|
| tanh warp (primary, the 2004 form) | +1.04 ± 0.17 | 41% (29 to 54) | +1.48 ± 0.20 |
| power warp (secondary) | +1.40 ± 0.13 | 56% (48 to 64) | +1.12 ± 0.14 |
| no warp, same code (control) | -0.21 ± 0.14 | -8% (-19 to 3) | |

- Averaged over the run the shares are 33% and 48%.
- The power warp was built to suit this problem: it contains the square root and a learned lower limit.
  It helps at c = 0 to 2 and not detectably at c = 3 (+0.20 ± 0.54).
- The two warps do not differ clearly (0.36 ± 0.18 decades, p = 0.06).
- One-to-one rules (`exp_b1`, `mono5`) are where a warp could in principle recover everything. The tanh
  warp is level with BlackBox-Induced there (-0.25 ± 0.16), the power warp is not clearly better than
  BlackBox-GP. Only 4 draws, so this is weak evidence.

## Simulators

nAUC, 30 paired trials, tanh warp only. Settings where knowing g clearly helps:

| setting | knowing g | warping | recovered (95%) |
|---|---|---|---|
| wastewater | +0.080 ± 0.015 | +0.024 ± 0.012 | 30% (2 to 59) |
| barrier coating, target | +0.059 ± 0.008 | +0.027 ± 0.011 | 46% (12 to 71) |
| barrier coating | +0.055 ± 0.020 | +0.023 ± 0.018 | 42% (-33 to 118) |
| shampoo | +0.050 ± 0.011 | +0.025 ± 0.009 | 49% (14 to 80) |
| electronics cooling | +0.049 ± 0.014 | +0.016 ± 0.008 | 32% (-1 to 89) |
| injection molding | +0.045 ± 0.008 | +0.010 ± 0.007 | 23% (-10 to 54) |
| warehouse | +0.027 ± 0.008 | +0.044 ± 0.009 | 165% (114 to 288) |

The first six together: 37% (26 to 49). This pooling was chosen after seeing the table. On warehouse the
warped GP beats BlackBox-Induced (by 0.017 ± 0.006) and is level with Composite. The other settings have
no clear gain from knowing g; all are in `tables.md`.

**Ties.** Failed designs all score 0, and an increasing map keeps them tied. The warp can only shrink
the jump between failing and passing. Their Jacobian is left out of the likelihood, because a repeated
value would otherwise reward an infinitely steep warp. A model that treats 0 as a cut-off was not tested
and could do better.

## What it means for the paper

- "Knowing g" on squares mixes two things: a score that is not Gaussian, which a flexible black box can
  learn, and g itself.
- The value of seeing h is unchanged: it is BlackBox-Induced against Composite, and neither is touched.
  As a share of Composite's gain over the *warped* GP it is larger: 50 to 84% on the five gated
  settings above, against 34 to 78% over BlackBox-GP.

## Limits

- Warp and hyperparameters are point estimates, as for the other methods.
- On the squares, warped methods fit from several starts and BlackBox-GP from one. The no-warp control
  shows that this does not explain the gain.
- On the simulators the warp is fitted once per trial on the 256-design scan, like every other arm's
  hyperparameters. The power warp is undefined beyond the scan's best score and was not run there.
- The protocol was written first; the fitting code was changed after about 20 runs (`PROTOCOL.md`).

## Rerun

    python three_arm/check_warped.py
    python three_arm/run_squares.py --maps shiftsq_c0 shiftsq_c0.5 shiftsq_c1 shiftsq_c2 shiftsq_c3 \
        --arms warped_tanh warped_power warped_identity --draws 0-15 --seeds 2 --out results/warped/squares
    python applications/warped_bo.py
    python three_arm/warped_tables.py; python three_arm/warped_fig.py
