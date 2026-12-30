# Pass/fail rules on real data

Written and committed on 2026-12-29, before any optimization was run on these two problems. `PROTOCOL.md` holds except where stated here.

## Why this was done

After `PROTOCOL.md` gave no gain in nAUC on three real datasets, we looked for a real pass/fail problem, because the theory and the simulators say that is where observing h should help. So this is a search for a case where Composite does well, and it has to be reported as one, next to the earlier results.

## How the datasets were chosen

Needed: measured data, every intermediate recorded for failing designs too, a limit set by the source or the field, and about 100 designs or more. Looked at in this round:

| Dataset | Decision |
|---|---|
| Silver nanowire electrodes (Zenodo 19206263) | **Main.** The authors' own code sets the limit R <= 10 |
| Concrete slump test (UCI 182) | **Second.** The limit is a standard slump class |
| Shampoo formulations (figshare 7132624) | No: turbidity and viscosity were measured only for stable samples |
| Al-Cu joint strength (Zenodo 15829068), weld bead size (14841254), wobble welding (12726375) | No: 58, 27 and 36 rows including repeats |
| SS316L columns and walls (19071533) | No: strength for few settings, no stated limit |
| LPBF single tracks (15113217) | No: simulated |
| Steel process-property data (24231683) | No: collected from 945 articles, no common design space |
| Cutting edge quality (20696006) | No: 24 inserts |

The nanowire table was already opened on December 28 for the first shortlist, so its values had been seen, but no model or optimizer had been run on it. Before this file was written, only these pool facts were computed:

| | `agnw` (main) | `concrete` (second) |
|---|---|---|
| Inputs | ultrasonic power, flow rate, PVP concentration | 7 ingredient amounts |
| Intermediates h | transmittance T (%), log sheet resistance | 28-day strength (MPa), slump (cm) |
| Score g | T if R <= 10 ohm/sq, otherwise 0 | strength if slump is 100 to 150 mm, otherwise 0 |
| Limit from | `TARGET_REGION` in the authors' code | EN 206 class S3, which a trade guide gives for normal reinforced and pumped concrete |
| Designs, passing | 95, 47% | 103, 10% |
| Passing among the top 10% ignoring the limit | 0% | 0% |

- The authors of `agnw` also want T >= 75. That is left out, because maximizing T makes it redundant. Turning their two targets into one score is our step.
- `agnw` has rows for power 0.05 and 0.1 at zero PVP that are identical, possibly copied. They are kept as published. None of them is the best design.
- `concrete` records flow as well. It is not in the score and is not modeled. Choosing class S3 rather than another class is our step. No other class will be run.
- Neither dataset has replicates.

## Methods

As in `PROTOCOL.md`: Composite and BlackBox-GP refitted, the same two and BlackBox-Induced with fixed hyperparameters, and random search. One change: BlackBox-Induced is sampled with exact scores (`applications/exact_induced.py` from PR 20, copied unchanged), since the older sampler overstated the value of observing h. `check_gated.py` compares it with brute force.

100 paired trials, 5 random starting designs, then 30 experiments.

## Metrics and how the result will be read

- **Primary metric:** nAUC as before, 0 = pool median (here 0, a failing design), 1 = pool best.
- **Secondary:** share of trials that find the best design; experiments until the first pass; and nAUC with 0 for a failing or the worst passing design and 1 for the best, which separates passing designs better.
- **"Seeing h clearly helps" is claimed for a problem** only if Composite (fixed) minus BlackBox-Induced is above zero by more than 3 standard errors.
- **"Composite clearly helps a user" is claimed** only if refitted Composite minus refitted BlackBox-GP is above zero by more than 3 standard errors, and refitted Composite also beats random search by more than 3.
- The main problem decides the answer. The second is reported beside it whichever way it goes. Errors cover starting designs only.

## Note added after the runs

Trial 0 of each pool was run first, to time the code, and is kept in the results. Nothing above was changed after it.
