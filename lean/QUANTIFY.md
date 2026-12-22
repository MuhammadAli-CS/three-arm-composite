# Lean check of the quantitative note

Covers `note/quantify_v4.tex` and `note/near_data_onepage.tex` / `near_data_simple.tex`.
Build with `lake build Leanproj.QuantifyVar Leanproj.QuantifyGateExact`. No `sorry`; the main theorems
use only `propext`, `Classical.choice` and `Quot.sound`.

| Result in the note | Lean theorem | Status |
|---|---|---|
| Eq. (1), total variance given F | `total_condVar` | checked |
| Prop. 1, conditional ranges | `conditional_ranges` | checked |
| Example 2, z^m | `sign_odds`, `sign_prob`, `two_point_variance`, `square_gain`, `square_realised` | formulas checked for m = 2; the general-m moment sum is not |
| Δ = E Var(M(H) given F) = Var M(H) − Var M_F | `gain_eq_condVar`, `gain_eq_variance` | checked |
| Theorem 3(a), Hermite series | | **not checked** |
| Theorem 3(b), two-sided bound | `two_sided` | checked, given M(H) = c₀ + ℓ + η with η at most R²τ (which comes from the Hermite series) |
| Prop. 4, sums | `sum_gain`, `sum_gain_eq_zero_iff` | matrix identity and equality case checked; the step from the GPs to the matrices is not |
| Prop. 5, gates | `gate_exact`, `bit_explained` | checked for one gate, one observation and the same pass probability at both points; the general formula (several checks, any n) and the rare-pass limit are **not** |
| Prop. 6(a), gain for smooth g | `smooth_gain` (`expand_pointwise`, `expand_L2`) | checked, given E[f(x) given H] is the GP conditioning formula and the variables have finite second moments |
| Prop. 6(a), remaining variance | `remaining_variance` | checked |
| Prop. 6(b), one gate | `gate_exact`, `q_tendsto`, `gate_end_to_end` | checked end to end from the Gaussian model, in standardized units: ξ and N independent standard normals, h(x) standardized is ρξ + √(1−ρ²)N |
| Prop. 7, information minus modeling error | `information_minus_error` | checked |
| Example 8, loss of 2δ² | `shared_wrong_model` | checked |
| Prop. 9, one recommendation | `recommendation` | checked, including the equality case |

`smooth_limit` and `variance_limit` check the Hermite-series argument used in `quantify_v3.tex`.
GP conditioning itself is proved in PR 11 (`gp_conditioning`), but the two are not connected in Lean.
