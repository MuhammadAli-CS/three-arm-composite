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
| shampoo | 7 | 0.858 | 0.901 | 0.906 | 0.943 | +0.044 ± 0.016 | +0.048 ± 0.021 | +0.005 ± 0.010 | 90% (57 to 199) |
| injection_molding | 7 | 0.794 | 0.807 | 0.833 | 0.933 | +0.013 ± 0.018 | +0.039 ± 0.019 | +0.026 ± 0.018 | 33% (-140 to 148) |
| barrier_coating | 7 | 0.705 | 0.703 | 0.717 | 0.862 | -0.002 ± 0.047 | +0.012 ± 0.034 | +0.014 ± 0.026 | – |
| wastewater | 7 | 0.749 | 0.745 | 0.801 | 0.905 | -0.005 ± 0.024 | +0.051 ± 0.019 | +0.056 ± 0.020 | -9% (-232 to 57) |
| electronics_cooling | 7 | 0.681 | 0.700 | 0.726 | 0.907 | +0.019 ± 0.014 | +0.045 ± 0.042 | +0.026 ± 0.037 | – |
| microgrid_dispatch | 7 | 0.789 | 0.792 | 0.602 | 0.890 | +0.003 ± 0.002 | -0.187 ± 0.058 | -0.190 ± 0.057 | – |
| heat_treatment | 6 | 0.951 | 0.951 | 0.952 | 0.952 | +0.000 ± 0.000 | +0.001 ± 0.000 | +0.000 ± 0.000 | 21% (-35 to 55) |
| warehouse_dispatch | 6 | 0.820 | 0.860 | 0.839 | 0.867 | +0.040 ± 0.017 | +0.019 ± 0.020 | -0.021 ± 0.020 | – |
| irrigation | 6 | 0.988 | 0.988 | 0.986 | 0.988 | +0.000 ± 0.000 | -0.002 ± 0.002 | -0.002 ± 0.002 | – |
| barrier_coating/target | 6 | 0.891 | 0.875 | 0.933 | 0.953 | -0.016 ± 0.026 | +0.042 ± 0.014 | +0.058 ± 0.015 | -38% (-371 to 43) |
| electronics_cooling/ungated | 6 | 0.900 | 0.893 | 0.888 | 0.908 | -0.006 ± 0.003 | -0.011 ± 0.011 | -0.005 ± 0.011 | – |
| injection_molding/yield | 6 | 0.900 | 0.889 | 0.901 | 0.958 | -0.011 ± 0.021 | +0.001 ± 0.011 | +0.012 ± 0.023 | – |
| dryer_energy | 6 | 0.838 | 0.837 | 0.843 | 0.843 | -0.001 ± 0.001 | +0.004 ± 0.004 | +0.006 ± 0.006 | – |
| dryer_energy/nonseparable | 6 | 0.838 | 0.837 | 0.843 | 0.842 | -0.001 ± 0.001 | +0.005 ± 0.004 | +0.006 ± 0.006 | – |
| dryer_energy/separable-exponential | 6 | 0.815 | 0.816 | 0.820 | 0.820 | +0.000 ± 0.002 | +0.005 ± 0.005 | +0.005 ± 0.005 | – |
