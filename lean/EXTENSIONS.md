# Lean check of the merged note and the main paper

`Leanproj/Extensions*.lean` and `Leanproj/Props2.lean` machine-check the merged note
"When Does Composite Modeling Help?" (`/mnt/project-files/ricky/composite_modeling_v2.pdf`)
and the main paper's theory section. `lake build` passes with no `sorry`; every
`#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound`.

Result numbers below follow **v2 of the note** (Lemma 1 = kriging weights, Lemma 2 =
Gaussian averaging, Prop 1 = joint posteriors, Prop 2 = separable covariance, Prop 3 =
independent GPs, Prop 4 = noise, Prop 5 = threshold prediction, Prop 6 = proper scores).

| Note | Lean | Status |
|---|---|---|
| Lemma 1: `w_i(x_j) = δ_ij` | `krigW_at_design` | checked |
| Lemma 1: weights analytic if kernel is | `krigW_analytic` | checked |
| Lemma 1: weights nonzero a.e. (input dim 1) | `ae_ne_zero_of_analytic`, `krigW_ae_all_ne_zero` | checked |
| Corollary 2: SE kernel analytic; a.e. `x` off design with two nonzero weights (dim 1, `n ≥ 2`) | `se_analytic`, `se_two_weights` | checked |
| Corollary 2: combine with Theorem 1 | `cor2_of_thm1` | checked, Ricky's Theorem 1 taken as hypothesis (superseded by `cor2_full`) |
| Lemma 1, every input dimension: zero set of a nonzero analytic function on `ℝᵈ` is null; all weights nonzero a.e. | `analytic_zero_null`, `ae_ne_zero_of_analytic_pi`, `krigW_ae_all_ne_zero_pi` | checked (v3; induction on `d` + Fubini; stated on all of `ℝᵈ`, not an arbitrary open connected domain) |
| SE kernel strictly positive definite, every dimension | `se_strictPD`, `seK_quad_pos`, `seK_gram_posDef`, `seK_gram_isUnit` | checked (v3; Gaussian characteristic function + linear independence of characters) |
| Corollary 2 weight part, every dimension, no Gram hypothesis | `seK_analytic`, `seK_two_weights` | checked (v3) |
| **Lemma 2** (Gaussian averaging): `s ↦ P(s+ε ∈ S)` continuous; shift-invariance for all `s` and rational `t` ⇒ essential period | `continuous_gaussianReal_apply`, `ae_eq_of_gaussian_shift`, `essPeriod_of_shift` | checked (v3; MGF uniqueness via Mathlib's `complexMGF`) |
| **Ricky's Theorem 1**, factorised form: continuous `g` with Lusin (N), two nonzero weights; factorisation for every threshold ⇔ `g` injective or constant | `periods_isolated`, `no_fold`, `injective_of_local`, `thm1_necessity`, `thm1_sufficiency`, `thm1_iff`, `thm1_differentiable` (Lusin N from Mathlib's Jacobian lemma) | checked (v3) |
| **Ricky's Theorem 1, end to end**: jointly Gaussian `(H, h(x))`, `K ≻ 0`, positive posterior variance; `P(f(x)≤t∣F) = P(f(x)≤t∣H)` a.s. for every `t` ⇔ `g` injective or constant | `map_eq_multivariateGaussian`, `volume_ac_law`, `condExp_eq_iff_factor`, `ricky_thm1` | checked (v3) |
| **Corollary 2, end to end**: GP on `ℝᵈ` with SE covariance, `n ≥ 2` distinct points, differentiable `g`; for a.e. `x`, equivalence at every threshold ⇔ `g` injective or constant (posterior variance > 0 via Schur complement) | `cor2_full` | checked (v3; hypothesis: each `(H, h(x))` is jointly Gaussian, i.e. the GP's finite-dimensional laws) |
| **Theorem 2** (essential periods, any Borel `g`), factorised form | `essPer`, `add_mem_essPer`, `Mt_add_essPer`, `shift_step`, `thm2_necessity`, `factor_of_fiber_const` (Lusin separation), `thm2_sufficiency`, `thm2_iff` | checked (v4) |
| **Theorem 2, end to end** from the joint Gaussian law | `multivariateGaussian_ac_volume`, `law_ac_volume`, `ricky_thm2` | checked (v4) |
| **Corollary 3** (aperiodic `g`): equivalence ⇔ `g` injective on a full-measure set | `cor3` | checked (v4) |
| Prop 1(a): `σ(F) = σ(H)` for Borel injective `g`, so all conditional laws agree | `comap_F_eq_comap_H`, `prop2a` | checked (Lusin–Souslin is in Mathlib) |
| Prop 1(b): joint agreement ⇒ marginal agreement | `prop2b` | checked |
| Prop 1(c): identical BO runs | `run`, `prop2c`, `prop2c_locations` | checked (abstract deterministic policy) |
| Prop 2: separable covariance ⇒ `cov(w_b(x), z(x')) = 0` | `prop3_cov_zero` | checked |
| Prop 2: Gaussian + zero cross-covariance ⇒ independent | `prop3_indep` | checked (Mathlib's `HasGaussianLaw.indepFun_of_covariance_eval`) |
| Prop 2: `W ⊥ (Z, Y)` ⇒ `E[Y∣Z,W] = E[Y∣Z]` | `condExp_drop_indep` | checked (π–λ argument) |
| Prop 2: `σ(Z) ≤ σ(H) ≤ σ(Z,W)` ⇒ `P(Z'∈S∣H) = P(Z'∈S∣Z)` | `condExp_sandwich`, `prop3` | checked |
| Example 1: a.e. function of the sum ⇒ `ρ₁ = ρ₂` | `eq_of_ae_fun_of_sum`, `example1` | checked |
| Example 1: SE lengthscales differ ⇒ `ρ₁ ≠ ρ₂` | `se_ratio_ne` | checked |
| Prop 4 (noise): `N(0,σ_h²) + N(0,s²) = N(0,σ_h²+s²)` | `prop4a` | checked |
| Prop 4 (noise): garbled data cannot lower Bayes risk | `garbling_risk` | checked (v2) |
| GP conditioning: residual `h(x) − Σ wᵢ h(xᵢ)` uncorrelated with and independent of `H`, variance `k(x,x) − kᵀK⁻¹k`, Gaussian law, and `E[φ(h(x)) ∣ H] = ∫ φ(μ(H) + e) d law(ε)` | `gp_conditioning` | checked (v2) |
| Prop 3 (independent GPs): equivalence ⇔ `K₁⁻¹k₁ = K₂⁻¹k₂` | `eq_of_ae_fun_of_sum_vec`, `indep_gps_iff`, `indep_gps_iff_gaussian`, `indep_gps_iff_rv` | checked; v3 removes the Lebesgue ≪ law hypothesis (`volume_ac_multivariateGaussian`) |
| Prop 4 (noise): `kᵀ(K+v I)⁻¹k` strictly decreasing in `v` | `prop4b` | checked |
| Prop 6: score gap = `∫ D`, positive iff forecasts differ with positive probability | `prop5` | checked (disintegration via Mathlib's `condDistrib`) |
| Thm 3 fix: `P_g = TZ` | `periods_eq` | checked |
| Thm 3 fix: a.e. at `H` and `H + T e_i` | `ae_and_translate` | checked |
| §4.2 fix: `|c+wu| = |c−wu| ∀u ⇔ c = 0 ∨ w = 0`; law of `(a+ε)²` fixes `a²` | `abs_add_eq_abs_sub_iff`, `sq_eq_of_map_sq_gaussian` | checked |
| Thm 1 fix: continuous injective ⇒ strictly monotone | `thm1_injective_monotone` | checked (Mathlib) |

## Not yet formalised from the note

Theorem 3's main statement (phase observations, equivalence ⇔ integer weights) and
Corollary 4 (fractional part); Corollary 1 (differentiable periodic `g`); Proposition 5
(threshold prediction; Proposition 6's general proper-scoring result is checked); Lemma 1 on
an arbitrary open connected domain (checked on all of `ℝᵈ`). All have short written proofs.

## Assumed, not proved

As of v3 (Extensions5–7) none of the results added to the note rests on an unproved
hypothesis. What remains is modelling input, stated explicitly:

* `cor2_full` takes the GP as given by its finite-dimensional laws: for every `x`,
  `(h(x₁),…,h(xₙ),h(x))` is jointly Gaussian with SE covariances.
* `prop3` (note Prop 2) takes `σ(Z) ≤ σ(H) ≤ σ(Z, W)` as the modelling step.
* Lemma 1 in Lean is stated on all of `ℝᵈ` (enough for the SE kernel); the note allows an
  open connected domain.

Earlier gaps now closed: Gaussian conditioning (v2), Lemma 1 for `d > 1`, SE strict positive
definiteness, Gaussian ≡ Lebesgue, Lemma 2 (incl. the continuity fix) and Theorem 1
(all v3).

## Main paper (PR 8 leftovers), `Leanproj/Props2.lean`

| Paper | Lean | Status |
|---|---|---|
| Thm 1 Step 2: conditional independence `T' ⊥ H ∣ T(H)` ⇔ `P(T'∈B∣H) = P(T'∈B∣T(H))` (Kallenberg 6.6), for any `𝓖 ≤ 𝓗` | `condIndep_prod_iff` | checked (v3) |
| Thm 1 Step 1: `φ` injective on a full-measure Borel set ⇒ conditioning on `φ(T(H))` = on `T(H)` | `exists_leftInverse_on`, `condExp_comap_ae_inj` | checked (v3; Lusin–Souslin) |
| **Theorem 1 (sufficient statistic), both directions**, `φ, φ'` injective on full-measure sets | `thm1_iff` | checked (v3; was ⇐ only, `φ` injective everywhere) |
| Lemma B: events → laws (one null set) | `kernel_ae_eq_of_forall` | checked (v3) |
| **Global symmetry** | `canon`, `measurable_canon`, `canon_smul`, `global_symmetry` | checked (v3). **No Lusin–Novikov needed**: a Borel canonical orbit representative makes the objective map injective on a Borel set, so Lusin–Souslin suffices. Hypothesis (i)+(ii) enter as `(γH, Y) =ᵈ (H, Y)` |

| **Theorem 2(a), general Gaussian case**: `Law(z'∣H) = Law(z'∣AH)` ⇔ `Cov(z', R) = 0`, `R = vec H − P·AH` | `cov_mulVec`, `covMat_posSemidef`, `exists_regression`, `thm2a_mpr`, `thm2a`, and in the paper's form (C) `thm2a_condIndep` | checked (v4). The Moore–Penrose step is replaced by `exists_regression`: a matrix `P` with `Cov(vec H − P·AH, AH) = 0` always exists (kernel inclusion `ker Σ_U ⊆ ker Σ_{VU}`), so no pseudo-inverse identities are needed |

Still not formalised for the main paper: the identical-BO-runs corollary at the level of
regular conditional distributions on a countable candidate set (the deterministic induction
is `prop2c`), and the Fisher-information part of the noise proposition.
