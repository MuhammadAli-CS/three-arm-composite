# Does the noise in BlackBox-Induced inflate the value of seeing h?

**On the benchmarks, barely. In the binding experiment (S9), yes: its 50% result does not hold up.**

The stored BlackBox-Induced assumes noise of 1% of the score's spread although the scores are exact.
Here its posterior is sampled with exact scores (`applications/exact_induced.py`), on the same trials,
candidate pools and normals. The rerun BlackBox-GP and Composite equal the stored runs exactly.
nAUC, 30 paired trials, ± one SE.

## Pass/fail benchmarks with a clear gain

Share of Composite's gain that comes from seeing h (95% bootstrap interval over trials):

| benchmark | stored | exact | exact, 3x sampler effort | both exact runs averaged |
|---|---|---|---|---|
| microgrid dispatch | 148% | 200% | 132% | 166% (123 to 217) |
| electronics cooling | 74% | 78% | 79% | 78% (67 to 90) |
| barrier coating | 69% | 68% | 73% | 70% (55 to 89) |
| injection molding | 69% | 60% | 62% | 61% (51 to 72) |
| wastewater | 66% | 49% | 66% | 58% (46 to 71) |
| shampoo | 35% | 28% | 39% | 34% (20 to 53) |

No benchmark differs between the two efforts by more than 1.6 SE, so the spread between those columns is
run-to-run noise. Shares move by up to 17 points (68 on microgrid) for that reason alone: quote them with their intervals.
Above 100% on microgrid means that knowing g without seeing h did worse than BlackBox-GP.
Details: `effort_check.md`. Heat treatment, warehouse and irrigation stay near zero (`split.md`).

## Benchmarks without a gate

| benchmark | seeing h, stored | seeing h, exact | total gain |
|---|---|---|---|
| coating target | +0.048 ± 0.007 | +0.038 ± 0.007 | +0.098 ± 0.010 |
| molding yield | +0.053 ± 0.006 | +0.051 ± 0.007 | +0.052 ± 0.006 |
| electronics cooling | +0.035 ± 0.003 | +0.027 ± 0.003 | +0.012 ± 0.002 |
| dryer (affine control) | +0.000 ± 0.000 | +0.000 ± 0.000 | +0.001 ± 0.001 |

The gains shrink by about a fifth on the coating target and cooling, and remain clear.
In the final score, seeing h is worth +0.003 on the coating target and nothing on cooling: the gain is speed.

## Binding experiment (S9)

Seeing h, nAUC, errors over the 8 function draws (`three_arm/exact_bind_tables.py`):

| pass rate | constraint | stored | exact | exact, 3x effort |
|---|---|---|---|---|
| 20% | binds | +0.121 ± 0.015 | +0.090 ± 0.017 | +0.109 ± 0.037 |
| 20% | slack | +0.065 ± 0.025 | +0.015 ± 0.011 | +0.005 ± 0.019 |
| 50% | binds | +0.084 ± 0.024 | +0.021 ± 0.020 | +0.058 ± 0.017 |
| 50% | slack | +0.024 ± 0.009 | +0.024 ± 0.009 | +0.018 ± 0.012 |

Binding minus slack, averaging the two exact runs: +0.090 ± 0.025 at 20% (p = 0.010), and
+0.019 ± 0.018 at 50% (p = 0.33). The first is stronger than before (p = 0.07), the second is not established.
The never-failing gate could not reveal this: there y equals h0, so the hidden constraint does not matter.

## Checks

- `applications/check_exact.py`: with two designs, the sampler matches brute-force draws on the 11 problems tested
  (microgrid only for one passing and one failing design; warehouse not tested this way).
- With 45 designs brute force is impossible. Independent runs agree much better with each other than
  the stored sampler does, but not perfectly on barrier coating and cooling, hence the 3x-effort runs.
- Not rerun: the shampoo variants (loose, tight, other starts) and the other cooling variants.

    python applications/exact_bo.py          # about an hour on 4 cores, resumable
    python applications/exact_split.py; python applications/effort_check.py
