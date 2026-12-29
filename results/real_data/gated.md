# Pass/fail problems on real data

Rule and metrics: `real_data/PROTOCOL_GATED.md`. ± is one standard error over paired trials, which differ only in starting designs.

## agnw (100 trials)

| difference | nAUC (primary) | nAUC among passing designs |
|---|---|---|
| seeing h | +0.012 ± 0.002 | +0.031 ± 0.005 |
| knowing g | +0.021 ± 0.003 | +0.050 ± 0.006 |
| total, refitted | +0.024 ± 0.003 | +0.060 ± 0.008 |
| Composite vs random | +0.020 ± 0.003 | +0.050 ± 0.007 |
| BlackBox-GP vs random | -0.004 ± 0.004 | -0.010 ± 0.009 |

| method | nAUC | nAUC among passing | found the best | mean experiments to first pass |
|---|---|---|---|---|
| Composite | 0.976 | 0.944 | 96% | 2.1 |
| BlackBox-GP | 0.952 | 0.885 | 47% | 2.0 |
| Composite (fixed) | 0.977 | 0.947 | 100% | 2.1 |
| BlackBox-Induced | 0.965 | 0.916 | 88% | 2.0 |
| BlackBox-GP (fixed) | 0.944 | 0.866 | 63% | 2.0 |
| Random | 0.956 | 0.894 | 30% | 2.0 |

## concrete (100 trials)

| difference | nAUC (primary) | nAUC among passing designs |
|---|---|---|
| seeing h | +0.014 ± 0.018 | +0.017 ± 0.019 |
| knowing g | -0.034 ± 0.015 | -0.025 ± 0.016 |
| total, refitted | -0.081 ± 0.020 | -0.088 ± 0.022 |
| Composite vs random | +0.019 ± 0.021 | +0.015 ± 0.023 |
| BlackBox-GP vs random | +0.101 ± 0.023 | +0.103 ± 0.024 |

| method | nAUC | nAUC among passing | found the best | mean experiments to first pass |
|---|---|---|---|---|
| Composite | 0.802 | 0.731 | 44% | 7.8 |
| BlackBox-GP | 0.883 | 0.819 | 17% | 5.6 |
| Composite (fixed) | 0.865 | 0.826 | 96% | 7.0 |
| BlackBox-Induced | 0.850 | 0.809 | 31% | 7.3 |
| BlackBox-GP (fixed) | 0.885 | 0.834 | 56% | 6.0 |
| Random | 0.782 | 0.716 | 33% | 8.6 |
