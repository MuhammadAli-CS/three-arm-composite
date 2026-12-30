# Follow-up: correlated intermediates

Chosen after seeing the main results. Rule: `real_data/PROTOCOL_CORRELATED.md`. nAUC differences ± one standard error, 50 paired trials.

## Fixed hyperparameters (decision rule)

| problem | original: observing h | effect of sharing the kernel | effect of correlation | observing h, correlated model |
|---|---|---|---|---|
| propeller | -0.122 ± 0.015 | -0.000 ± 0.016 | -0.002 ± 0.011 | -0.021 ± 0.015 |
| propeller_peak | -0.038 ± 0.013 | -0.013 ± 0.015 | +0.055 ± 0.017 | -0.018 ± 0.012 |
| agnp | +0.018 ± 0.003 | -0.006 ± 0.003 | +0.007 ± 0.002 | +0.013 ± 0.003 |
| perovskite | +0.012 ± 0.016 | -0.022 ± 0.016 | -0.027 ± 0.010 | -0.002 ± 0.008 |

## Refitted, against the original BlackBox-GP

| problem | separate GPs (original) | shared kernel | correlated |
|---|---|---|---|
| propeller | -0.004 ± 0.016 | +0.024 ± 0.012 | +0.032 ± 0.010 |
| propeller_peak | -0.042 ± 0.014 | -0.047 ± 0.013 | -0.012 ± 0.012 |
| agnp | -0.000 ± 0.009 | +0.027 ± 0.006 | +0.012 ± 0.007 |
| perovskite | +0.022 ± 0.021 | +0.014 ± 0.017 | +0.025 ± 0.019 |

## Leave-one-out error of the predicted score / its sd

| problem | BlackBox-GP | separate GPs | shared kernel | correlated |
|---|---|---|---|---|
| propeller | 0.31 | 0.36 | 0.35 | 0.33 |
| propeller_peak | 0.24 | 0.67 | 0.69 | 0.24 |
| agnp | 0.21 | 0.21 | 0.29 | 0.22 |
| perovskite | 0.83 | 0.78 | 0.84 | 0.85 |

## nAUC of every method

| problem | method | nAUC |
|---|---|---|
| propeller | Composite | 0.895 |
| propeller | BlackBox-GP | 0.899 |
| propeller | Composite (fixed) | 0.784 |
| propeller | BlackBox-Induced | 0.906 |
| propeller | BlackBox-GP (fixed) | 0.863 |
| propeller | Random | 0.736 |
| propeller | Composite, shared | 0.923 |
| propeller | Composite, shared (fixed) | 0.784 |
| propeller | Composite, correlated | 0.931 |
| propeller | Composite, correlated (fixed) | 0.782 |
| propeller | BlackBox-Induced, correlated | 0.803 |
| propeller_peak | Composite | 0.882 |
| propeller_peak | BlackBox-GP | 0.925 |
| propeller_peak | Composite (fixed) | 0.853 |
| propeller_peak | BlackBox-Induced | 0.892 |
| propeller_peak | BlackBox-GP (fixed) | 0.936 |
| propeller_peak | Random | 0.824 |
| propeller_peak | Composite, shared | 0.878 |
| propeller_peak | Composite, shared (fixed) | 0.840 |
| propeller_peak | Composite, correlated | 0.913 |
| propeller_peak | Composite, correlated (fixed) | 0.895 |
| propeller_peak | BlackBox-Induced, correlated | 0.913 |
| agnp | Composite | 0.929 |
| agnp | BlackBox-GP | 0.929 |
| agnp | Composite (fixed) | 0.977 |
| agnp | BlackBox-Induced | 0.959 |
| agnp | BlackBox-GP (fixed) | 0.960 |
| agnp | Random | 0.836 |
| agnp | Composite, shared | 0.957 |
| agnp | Composite, shared (fixed) | 0.971 |
| agnp | Composite, correlated | 0.941 |
| agnp | Composite, correlated (fixed) | 0.978 |
| agnp | BlackBox-Induced, correlated | 0.965 |
| perovskite | Composite | 0.806 |
| perovskite | BlackBox-GP | 0.784 |
| perovskite | Composite (fixed) | 0.837 |
| perovskite | BlackBox-Induced | 0.825 |
| perovskite | BlackBox-GP (fixed) | 0.785 |
| perovskite | Random | 0.810 |
| perovskite | Composite, shared | 0.798 |
| perovskite | Composite, shared (fixed) | 0.814 |
| perovskite | Composite, correlated | 0.809 |
| perovskite | Composite, correlated (fixed) | 0.787 |
| perovskite | BlackBox-Induced, correlated | 0.789 |
