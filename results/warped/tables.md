## Squares: final log10 regret

| g | warp | draws, runs | BB-GP | Warped | Induced | Composite | warping gains | knowing g beyond the warp | recovered share |
|---|---|---|---|---|---|---|---|---|---|

## Squares: log10 regret averaged over the run

| g | warp | draws, runs | BB-GP | Warped | Induced | Composite | warping gains | knowing g beyond the warp | recovered share |
|---|---|---|---|---|---|---|---|---|---|

## Squares: evaluations to regret 1e-4 (41 if never)

| g | warp | draws, runs | BB-GP | Warped | Induced | Composite | warping gains | knowing g beyond the warp | recovered share |
|---|---|---|---|---|---|---|---|---|---|

## Simulators: nAUC, tanh warp, paired over trials

| setting | n | BB-GP | Warped | Induced | Composite | warping gains | knowing g | knowing g beyond the warp | recovered share |
|---|---|---|---|---|---|---|---|---|---|
| shampoo | 30 | 0.868 | 0.893 | 0.918 | 0.943 | +0.025 ± 0.009 | +0.050 ± 0.011 | +0.025 ± 0.010 | 49% (14 to 80) |
| injection_molding | 30 | 0.814 | 0.824 | 0.858 | 0.928 | +0.010 ± 0.007 | +0.045 ± 0.008 | +0.034 ± 0.010 | 23% (-10 to 54) |
| barrier_coating | 30 | 0.672 | 0.695 | 0.727 | 0.858 | +0.023 ± 0.018 | +0.055 ± 0.020 | +0.032 ± 0.019 | 42% (-33 to 118) |
| wastewater | 30 | 0.719 | 0.743 | 0.799 | 0.906 | +0.024 ± 0.012 | +0.080 ± 0.015 | +0.055 ± 0.014 | 30% (2 to 59) |
| electronics_cooling | 30 | 0.659 | 0.675 | 0.709 | 0.889 | +0.016 ± 0.008 | +0.049 ± 0.014 | +0.034 ± 0.016 | 32% (-1 to 89) |
| microgrid_dispatch | 30 | 0.783 | 0.784 | 0.712 | 0.891 | +0.001 ± 0.001 | -0.071 ± 0.025 | -0.072 ± 0.025 | – |
| heat_treatment | 30 | 0.942 | 0.952 | 0.963 | 0.968 | +0.010 ± 0.010 | +0.021 ± 0.011 | +0.011 ± 0.006 | – |
| warehouse_dispatch | 30 | 0.834 | 0.878 | 0.861 | 0.870 | +0.044 ± 0.009 | +0.027 ± 0.008 | -0.017 ± 0.006 | 165% (114 to 288) |
| irrigation | 30 | 0.973 | 0.971 | 0.974 | 0.974 | -0.002 ± 0.001 | +0.001 ± 0.001 | +0.003 ± 0.002 | – |
| barrier_coating/target | 30 | 0.843 | 0.870 | 0.902 | 0.941 | +0.027 ± 0.011 | +0.059 ± 0.008 | +0.032 ± 0.007 | 46% (12 to 71) |
| electronics_cooling/ungated | 30 | 0.907 | 0.903 | 0.893 | 0.920 | -0.004 ± 0.001 | -0.014 ± 0.004 | -0.011 ± 0.004 | – |
| injection_molding/yield | 30 | 0.897 | 0.897 | 0.899 | 0.949 | +0.000 ± 0.006 | +0.002 ± 0.008 | +0.002 ± 0.009 | – |
| dryer_energy | 30 | 0.800 | 0.799 | 0.800 | 0.800 | -0.001 ± 0.001 | +0.001 ± 0.001 | +0.001 ± 0.001 | – |
| dryer_energy/nonseparable | 30 | 0.800 | 0.799 | 0.802 | 0.800 | -0.001 ± 0.001 | +0.003 ± 0.001 | +0.003 ± 0.002 | -22% (-324 to 76) |
| dryer_energy/separable-exponential | 30 | 0.768 | 0.769 | 0.769 | 0.769 | +0.001 ± 0.001 | +0.002 ± 0.002 | +0.001 ± 0.002 | – |
