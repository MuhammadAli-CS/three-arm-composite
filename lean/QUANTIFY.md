# Lean check of the quantitative note

Covers `note/quantify_v4.tex` and `note/near_data_onepage.tex` / `near_data_simple.tex`.
Build with `lake build` (the later files are `Hermite1`-`Hermite3`, `SizeGP`, `SumGP`, `GateGen`,
`GateLimits`, `NearGP`, `EvenPower`). No `sorry`; the main theorems
use only `propext`, `Classical.choice` and `Quot.sound`.

| Result in the note | Lean theorem | Status |
|---|---|---|
| Eq. (1), total variance given F | `total_condVar` | checked |
| Prop. 1, conditional ranges | `conditional_ranges` | checked |
| Example 2, z^m | `sign_odds`, `sign_prob`, `two_point_variance`, `square_gain`, `square_realised` | formulas checked for m = 2; every even power in `EvenPower`: `gauss_moments`, `moment_formula`, `condExp_abs`, `even_power`, taking h(x) = β + θZ + σN with N independent of Z (this is `gp_conditioning`) |
| Δ = E Var(M(H) given F) = Var M(H) − Var M_F | `gain_eq_condVar`, `gain_eq_variance` | checked |
| Theorem 3(a), Hermite series | `he_orth`, `he_avg`, `complete`, `parseval`, `explained`, `explained_formula` | checked from the GPs, for any number of components and any design. `explained_formula` is for E M(H)², so its sum includes the constant term |
| Theorem 3(b), two-sided bound | `two_sided`, `nonlinear_part`, `size_theorem` | checked from the GPs, for any data coarser than H |
| Prop. 4, sums | `sum_gain`, `sum_gain_eq_zero_iff`, `sum_formula` | checked from the GPs |
| Prop. 5, gates | `gate_exact`, `bit_explained`, `gate_composite`, `gate_formula`, `ratio_limit`, `mills`, `rare_limit` | checked from the GPs: Composite's part for any number of checks and observations, the gain for n = 1 with several checks and different pass probabilities, and both limits |
| Prop. 6(a), gain for smooth g | `smooth_gain` (`expand_pointwise`, `expand_L2`) | checked; `near_smooth` derives it from the GP |
| Prop. 6(a), remaining variance | `remaining_variance`, `near_remaining` | checked from the GP |
| Prop. 6(b), one gate | `gate_exact`, `q_tendsto`, `gate_end_to_end`, `near_gate` | checked from the GP with any mean, variance and threshold; the older `gate_end_to_end` is from the Gaussian model, in standardized units: ξ and N independent standard normals, h(x) standardized is ρξ + √(1−ρ²)N |
| Powers of the distance ε, squared-exponential kernel | `se_ratio`, `to_eps_four`, `to_eps_two`, `to_eps_one` | checked |
| Prop. 7, information minus modeling error | `information_minus_error` | checked |
| Example 8, loss of 2δ² | `shared_wrong_model` | checked |
| Prop. 9, one recommendation | `recommendation` | checked, including the equality case |

`smooth_limit` and `variance_limit` check the Hermite-series argument used in `quantify_v3.tex`.
The GP results use `gp_conditioning` from `Extensions4`.
