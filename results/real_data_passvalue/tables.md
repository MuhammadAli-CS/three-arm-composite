# Pass/fail baseline, added after the first results

Rule: `real_data/PROTOCOL_PASSVALUE.md`. ± is one standard error over 100 paired trials, which differ only in starting designs.

## agnw

| new baseline | compares | nAUC (primary) | nAUC among passing designs |
|---|---|---|---|
| Composite against it | Composite − PassValue | +0.018 ± 0.003 | +0.045 ± 0.008 |
| it against random | PassValue − Random | +0.002 ± 0.004 | +0.005 ± 0.009 |
| it against BlackBox-GP | PassValue − BlackBox-GP | +0.006 ± 0.003 | +0.015 ± 0.007 |

| rows that add up (fixed hyperparameters) | compares | nAUC (primary) | nAUC among passing designs |
|---|---|---|---|
| seeing h | Composite (fixed) − BlackBox-Induced | +0.012 ± 0.002 | +0.031 ± 0.005 |
| knowing g | BlackBox-Induced − BlackBox-GP (fixed) | +0.021 ± 0.003 | +0.050 ± 0.006 |
| sum of the two | Composite (fixed) − BlackBox-GP (fixed) | +0.033 ± 0.003 | +0.081 ± 0.008 |

| from fixed to refitted | compares | nAUC (primary) | nAUC among passing designs |
|---|---|---|---|
| total, fixed | Composite (fixed) − BlackBox-GP (fixed) | +0.033 ± 0.003 | +0.081 ± 0.008 |
| plus: refitting Composite | Composite − Composite (fixed) | -0.001 ± 0.002 | -0.003 ± 0.004 |
| minus: refitting BlackBox-GP | BlackBox-GP − BlackBox-GP (fixed) | +0.007 ± 0.003 | +0.019 ± 0.008 |
| total, refitted | Composite − BlackBox-GP | +0.024 ± 0.003 | +0.060 ± 0.008 |

| method | nAUC | nAUC among passing | found the best | mean experiments to first pass |
|---|---|---|---|---|
| Composite | 0.976 | 0.944 | 96% | 2.1 |
| BlackBox-GP | 0.952 | 0.885 | 47% | 2.0 |
| Composite (fixed) | 0.977 | 0.947 | 100% | 2.1 |
| BlackBox-Induced | 0.965 | 0.916 | 88% | 2.0 |
| BlackBox-GP (fixed) | 0.944 | 0.866 | 63% | 2.0 |
| Random | 0.956 | 0.894 | 30% | 2.0 |
| PassValue | 0.958 | 0.899 | 17% | 2.0 |

## concrete

| new baseline | compares | nAUC (primary) | nAUC among passing designs |
|---|---|---|---|
| Composite against it | Composite − PassValue | -0.079 ± 0.021 | -0.096 ± 0.023 |
| it against random | PassValue − Random | +0.099 ± 0.022 | +0.111 ± 0.023 |
| it against BlackBox-GP | PassValue − BlackBox-GP | -0.002 ± 0.008 | +0.008 ± 0.009 |

| rows that add up (fixed hyperparameters) | compares | nAUC (primary) | nAUC among passing designs |
|---|---|---|---|
| seeing h | Composite (fixed) − BlackBox-Induced | +0.014 ± 0.018 | +0.017 ± 0.019 |
| knowing g | BlackBox-Induced − BlackBox-GP (fixed) | -0.034 ± 0.015 | -0.025 ± 0.016 |
| sum of the two | Composite (fixed) − BlackBox-GP (fixed) | -0.020 ± 0.012 | -0.008 ± 0.014 |

| from fixed to refitted | compares | nAUC (primary) | nAUC among passing designs |
|---|---|---|---|
| total, fixed | Composite (fixed) − BlackBox-GP (fixed) | -0.020 ± 0.012 | -0.008 ± 0.014 |
| plus: refitting Composite | Composite − Composite (fixed) | -0.063 ± 0.015 | -0.094 ± 0.017 |
| minus: refitting BlackBox-GP | BlackBox-GP − BlackBox-GP (fixed) | -0.002 ± 0.011 | -0.015 ± 0.014 |
| total, refitted | Composite − BlackBox-GP | -0.081 ± 0.020 | -0.088 ± 0.022 |

| method | nAUC | nAUC among passing | found the best | mean experiments to first pass |
|---|---|---|---|---|
| Composite | 0.802 | 0.731 | 44% | 7.8 |
| BlackBox-GP | 0.883 | 0.819 | 17% | 5.6 |
| Composite (fixed) | 0.865 | 0.826 | 96% | 7.0 |
| BlackBox-Induced | 0.850 | 0.809 | 31% | 7.3 |
| BlackBox-GP (fixed) | 0.885 | 0.834 | 56% | 6.0 |
| Random | 0.782 | 0.716 | 33% | 8.6 |
| PassValue | 0.881 | 0.827 | 13% | 6.0 |
