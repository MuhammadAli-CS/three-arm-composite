# Lean check of the additions to Ricky's note

`Leanproj/Extensions*.lean` machine-check the results we added to the merged note
"When Does Composite Modeling Help?" (`/mnt/project-files/ricky/composite_modeling.pdf`).
`lake build` passes with no `sorry`; every `#print axioms` line shows only
`propext`, `Classical.choice`, `Quot.sound`.

| Note | Lean | Status |
|---|---|---|
| Lemma 2: `w_i(x_j) = δ_ij` | `krigW_at_design` | checked |
| Lemma 2: weights analytic if kernel is | `krigW_analytic` | checked |
| Lemma 2: weights nonzero a.e. (input dim 1) | `ae_ne_zero_of_analytic`, `krigW_ae_all_ne_zero` | checked |
| Corollary 2: SE kernel analytic; a.e. `x` off design with two nonzero weights (dim 1, `n ≥ 2`) | `se_analytic`, `se_two_weights` | checked |
| Corollary 2: combine with Theorem 1 | `cor2_of_thm1` | checked, Ricky's Theorem 1 taken as hypothesis |
| Prop 2(a): `σ(F) = σ(H)` for Borel injective `g`, so all conditional laws agree | `comap_F_eq_comap_H`, `prop2a` | checked (Lusin–Souslin is in Mathlib) |
| Prop 2(b): joint agreement ⇒ marginal agreement | `prop2b` | checked |
| Prop 2(c): identical BO runs | `run`, `prop2c`, `prop2c_locations` | checked (abstract deterministic policy) |
| Prop 3: separable covariance ⇒ `cov(w_b(x), z(x')) = 0` | `prop3_cov_zero` | checked |
| Prop 3: Gaussian + zero cross-covariance ⇒ independent | `prop3_indep` | checked (Mathlib's `HasGaussianLaw.indepFun_of_covariance_eval`) |
| Prop 3: `W ⊥ (Z, Y)` ⇒ `E[Y∣Z,W] = E[Y∣Z]` | `condExp_drop_indep` | checked (π–λ argument) |
| Prop 3: `σ(Z) ≤ σ(H) ≤ σ(Z,W)` ⇒ `P(Z'∈S∣H) = P(Z'∈S∣Z)` | `condExp_sandwich`, `prop3` | checked |
| Example 1: a.e. function of the sum ⇒ `ρ₁ = ρ₂` | `eq_of_ae_fun_of_sum`, `example1` | checked |
| Example 1: SE lengthscales differ ⇒ `ρ₁ ≠ ρ₂` | `se_ratio_ne` | checked |
| Prop 4(a): `N(0,σ_h²) + N(0,s²) = N(0,σ_h²+s²)` | `prop4a` | checked |
| Prop 4(b): `kᵀ(K+v I)⁻¹k` strictly decreasing in `v` | `prop4b` | checked |
| Prop 5: score gap = `∫ D`, positive iff forecasts differ with positive probability | `prop5` | checked (disintegration via Mathlib's `condDistrib`) |
| Thm 3 fix: `P_g = TZ` | `periods_eq` | checked |
| Thm 3 fix: a.e. at `H` and `H + T e_i` | `ae_and_translate` | checked |
| §4.2 fix: `|c+wu| = |c−wu| ∀u ⇔ c = 0 ∨ w = 0`; law of `(a+ε)²` fixes `a²` | `abs_add_eq_abs_sub_iff`, `sq_eq_of_map_sq_gaussian` | checked |
| Thm 1 fix: continuous injective ⇒ strictly monotone | `thm1_injective_monotone` | checked (Mathlib) |

## Assumed, not proved

* **GP conditioning formulas** (posterior mean/variance, `h(x) = μ(x;H) + ε` with `ε ⊥ H`).
  Prop 4(b) proves the matrix inequality; that this matrix expression *is* the posterior
  variance is the standard formula. Same for the kriging-weight form of the posterior mean
  used in Example 1.
* **Lemma 2 for input dimension `d > 1`**: that the zero set of a nonzero real-analytic
  function on a connected open set in `ℝ^d` is Lebesgue-null is not in Mathlib; only `d = 1`
  is checked.
* **Strict positive definiteness of the SE kernel** (positive posterior variance off the
  design): not proved here.
* **Ricky's Theorem 1** is used as a hypothesis in `cor2_of_thm1`.
* **Prop 4(a) Bayes-risk consequence** (garbling ⇒ risk ordering) and the Fisher-information
  remark: not formalised (standard).
* **Prop 3 modelling step**: that `H` is a measurable function of `(Z, W)` and `Z` of `H`
  enters `prop3` as the hypotheses `σ(Z) ≤ σ(H) ≤ σ(Z, W)`; the Gaussian joint law of
  `(W, Z, Z')` enters `prop3_indep` as `HasGaussianLaw`.
* **Lemma 1 continuity fix** (dominated convergence): not re-checked here; Lemma 1 is part of
  Ricky's own formalisation.
* The `K† → K⁻¹` notation fix needs no proof.
