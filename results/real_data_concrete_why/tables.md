# Why Composite does badly on concrete

Rules: `real_data/PROTOCOL_CONCRETE.md`, a follow-up chosen after seeing the loss. nAUC, ± one standard error over 100 paired trials that differ only in starting designs.

## concrete

| method | nAUC | minus Composite | minus BlackBox-GP | first pass | found the best |
|---|---|---|---|---|---|
| Composite | 0.802 | +0.000 ± 0.000 | -0.081 ± 0.020 | 7.8 | 44% |
| BlackBox-GP | 0.883 | +0.081 ± 0.020 | +0.000 ± 0.000 | 5.6 | 17% |
| Composite (fixed) | 0.865 | +0.063 ± 0.015 | -0.018 ± 0.014 | 7.0 | 96% |
| BlackBox-Induced | 0.850 | +0.049 ± 0.022 | -0.032 ± 0.017 | 7.3 | 31% |
| BlackBox-GP (fixed) | 0.885 | +0.083 ± 0.017 | +0.002 ± 0.011 | 6.0 | 56% |
| Random | 0.782 | -0.019 ± 0.021 | -0.101 ± 0.023 | 8.6 | 33% |
| spread first | 0.854 | +0.053 ± 0.023 | -0.028 ± 0.008 | 5.6 | 38% |
| pass first | 0.802 | +0.000 ± 0.018 | -0.081 ± 0.016 | 6.9 | 39% |
| pass first (fixed) | 0.837 | +0.035 ± 0.020 | -0.046 ± 0.014 | 6.4 | 83% |
| gate fixed | 0.852 | +0.050 ± 0.018 | -0.031 ± 0.014 | 6.7 | 80% |
| value fixed | 0.786 | -0.015 ± 0.018 | -0.097 ± 0.020 | 8.6 | 56% |
| Composite + prior | 0.766 | -0.035 ± 0.017 | -0.116 ± 0.023 | 8.9 | 40% |
| BlackBox-GP + prior | 0.880 | +0.079 ± 0.021 | -0.003 ± 0.003 | 5.6 | 25% |

- pass first (fixed) minus Composite (fixed): -0.028 ± 0.013
- Composite + prior minus BlackBox-GP + prior: -0.114 ± 0.024

## agnw

| method | nAUC | minus Composite | minus BlackBox-GP | first pass | found the best |
|---|---|---|---|---|---|
| Composite | 0.976 | +0.000 ± 0.000 | +0.024 ± 0.003 | 2.1 | 96% |
| BlackBox-GP | 0.952 | -0.024 ± 0.003 | +0.000 ± 0.000 | 2.0 | 47% |
| Composite (fixed) | 0.977 | +0.001 ± 0.002 | +0.025 ± 0.003 | 2.1 | 100% |
| BlackBox-Induced | 0.965 | -0.011 ± 0.002 | +0.013 ± 0.003 | 2.0 | 88% |
| BlackBox-GP (fixed) | 0.944 | -0.032 ± 0.003 | -0.007 ± 0.003 | 2.0 | 63% |
| Random | 0.956 | -0.020 ± 0.003 | +0.004 ± 0.004 | 2.0 | 30% |
| spread first | 0.977 | +0.000 ± 0.001 | +0.025 ± 0.003 | 2.0 | 96% |
| pass first | 0.975 | -0.001 ± 0.001 | +0.023 ± 0.003 | 2.1 | 96% |
| pass first (fixed) | 0.977 | +0.001 ± 0.002 | +0.025 ± 0.003 | 2.1 | 100% |
| gate fixed | 0.974 | -0.002 ± 0.001 | +0.022 ± 0.003 | 2.1 | 99% |
| value fixed | 0.975 | -0.001 ± 0.002 | +0.023 ± 0.003 | 2.1 | 100% |
| Composite + prior | 0.976 | -0.000 ± 0.002 | +0.024 ± 0.003 | 2.1 | 98% |
| BlackBox-GP + prior | 0.953 | -0.023 ± 0.003 | +0.001 ± 0.002 | 2.0 | 58% |

- pass first (fixed) minus Composite (fixed): -0.000 ± 0.001
- Composite + prior minus BlackBox-GP + prior: +0.023 ± 0.003

## Made-up pools where the model is right (60 pools, 10 trials each; errors are over pools)

| difference | mean | real concrete | spread between pools (sd) | pools as low as concrete: observed | same, noise removed |
|---|---|---|---|---|---|
| seeing h | +0.099 ± 0.016 | +0.014 ± 0.018 | 0.100 | 17% | 20.5% |
| knowing g | -0.037 ± 0.014 | -0.034 ± 0.015 | 0.080 | 55% | 51.3% |
| total, fixed | +0.062 ± 0.018 | -0.020 ± 0.012 | 0.125 | 17% | 25.8% |
| refitting Composite | -0.030 ± 0.008 | -0.063 ± 0.015 | 0.021 | 32% | 11.8% |
| total, refitted | +0.073 ± 0.017 | -0.081 ± 0.020 | 0.111 | 8% | 8.6% |

| method | nAUC |
|---|---|
| Composite | 0.816 |
| BlackBox-GP | 0.743 |
| Composite (fixed) | 0.846 |
| BlackBox-Induced | 0.747 |
| BlackBox-GP (fixed) | 0.784 |
| Random | 0.741 |
