/-
Main paper, mechanism (iii) (noise + saturation): Fisher information carried by a noisy score
`y ~ N(φ(h), σ²)` about `h` is `φ'(h)² / σ²`, and for the logistic soft constraint
`φ(z) = σ((a - z)/τ)` this is at most `e^{-2|a-h|/τ} / (τσ)²`.
Mathlib has no general Fisher information, so we prove the two facts the paper uses:
the score `∂_h log p(y; h)` is `(y - φ(h)) φ'(h)/σ²`, its second moment is `φ'(h)²/σ²`,
and the logistic bound.
-/
import Leanproj.Extensions5

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace CompositeExt

section Fisher

/-- The log-density of `N(m, v)` at `y`. -/
lemma log_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    Real.log (gaussianPDFReal m v y) = -Real.log (√(2 * π * v)) - (y - m) ^ 2 / (2 * v) := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [gaussianPDFReal, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
    Real.log_exp]
  ring

/-- The score of the location family `y ~ N(φ(h), v)`: `∂_h log p = (y - φ h) φ'(h) / v`. -/
theorem hasDerivAt_score {φ : ℝ → ℝ} {φ' h : ℝ} (hφ : HasDerivAt φ φ' h) {v : ℝ≥0}
    (hv : v ≠ 0) (y : ℝ) :
    HasDerivAt (fun h => Real.log (gaussianPDFReal (φ h) v y)) ((y - φ h) * φ' / v) h := by
  have hv' : (0 : ℝ) < v := by positivity
  have e : (fun h => Real.log (gaussianPDFReal (φ h) v y)) =
      fun h => -Real.log (√(2 * π * v)) - (y - φ h) ^ 2 / (2 * v) :=
    funext fun h => log_gaussianPDFReal _ hv y
  rw [e]
  have h1 : HasDerivAt (fun h => (y - φ h) ^ 2 / (2 * (v : ℝ)))
      (2 * (y - φ h) * (-φ') / (2 * v)) h := by
    have := ((hasDerivAt_const h y).sub hφ).pow 2
    simpa [mul_comm, mul_left_comm, mul_assoc] using this.div_const (2 * (v : ℝ))
  convert (hasDerivAt_const h (-Real.log (√(2 * π * v)))).sub h1 using 1
  field_simp
  ring

/-- **Fisher information** of `N(φ(h), v)` about `h`: the score has second moment `φ'(h)²/v`. -/
theorem fisher_gaussian_location {m φ' : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y, ((y - m) * φ' / v) ^ 2 ∂(gaussianReal m v) = φ' ^ 2 / v := by
  have hv' : (0 : ℝ) < v := by positivity
  have hvar : ∫ y, (y - m) ^ 2 ∂(gaussianReal m v) = v := by
    have := variance_eq_integral (X := id) (μ := gaussianReal m v) measurable_id.aemeasurable
    rw [variance_id_gaussianReal] at this
    simpa [integral_id_gaussianReal] using this.symm
  have e : (fun y => ((y - m) * φ' / v) ^ 2) = fun y => (φ' ^ 2 / (v : ℝ) ^ 2) * (y - m) ^ 2 := by
    funext y; field_simp
  rw [e, integral_const_mul, hvar]
  field_simp

/-- The logistic soft constraint and its derivative. -/
noncomputable def softGate (a τ : ℝ) (z : ℝ) : ℝ := 1 / (1 + Real.exp ((z - a) / τ))

theorem hasDerivAt_softGate (a : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    HasDerivAt (softGate a τ)
      (-(1 / τ) * (Real.exp ((z - a) / τ) / (1 + Real.exp ((z - a) / τ)) ^ 2)) z := by
  have hpos : 0 < 1 + Real.exp ((z - a) / τ) := by positivity
  have h1 : HasDerivAt (fun z => (z - a) / τ) (1 / τ) z := by
    simpa using ((hasDerivAt_id z).sub_const a).div_const τ
  have h2 := (h1.exp).const_add 1
  have h3 := h2.inv hpos.ne'
  unfold softGate
  simp only [one_div] at h3 ⊢
  convert h3 using 1
  field_simp

/-- `eᵘ/(1+eᵘ)² ≤ e^{-|u|}`. -/
lemma logistic_density_le (u : ℝ) : Real.exp u / (1 + Real.exp u) ^ 2 ≤ Real.exp (-|u|) := by
  have he := Real.exp_pos u
  rw [div_le_iff₀ (by positivity)]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have : Real.exp u * Real.exp u ≤ (1 + Real.exp u) ^ 2 := by nlinarith
    calc Real.exp u = Real.exp (-u) * (Real.exp u * Real.exp u) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-u) * (1 + Real.exp u) ^ 2 :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  · rw [abs_of_nonpos hu, neg_neg]
    have h1 : 1 ≤ (1 + Real.exp u) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 he.le
    linarith

/-- **Mechanism (iii).** For the logistic gate, the Fisher information of a noisy score
`N(φ(h), σ²)` about `h` is at most `e^{-2|a-h|/τ}/(τσ)²`. -/
theorem fisher_softGate_le (a : ℝ) {τ : ℝ} (hτ : 0 < τ) {v : ℝ≥0} (hv : v ≠ 0) (h : ℝ) :
    ∫ y, ((y - softGate a τ h) * deriv (softGate a τ) h / v) ^ 2
        ∂(gaussianReal (softGate a τ h) v) ≤
      Real.exp (-2 * |a - h| / τ) / (τ ^ 2 * v) := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [fisher_gaussian_location hv, (hasDerivAt_softGate a hτ.ne' h).deriv]
  set u := (h - a) / τ
  have hb := logistic_density_le u
  have hD : 0 ≤ Real.exp u / (1 + Real.exp u) ^ 2 := by positivity
  have hsq : (Real.exp u / (1 + Real.exp u) ^ 2) ^ 2 ≤ Real.exp (-|u|) ^ 2 :=
    pow_le_pow_left₀ hD hb 2
  have habs : |u| = |a - h| / τ := by
    simp only [u, abs_div, abs_of_pos hτ, abs_sub_comm]
  have hexp : Real.exp (-|u|) ^ 2 = Real.exp (-2 * |a - h| / τ) := by
    rw [← Real.exp_natCast_mul, habs]; congr 1; push_cast; ring
  rw [hexp] at hsq
  have : (-(1 / τ) * (Real.exp u / (1 + Real.exp u) ^ 2)) ^ 2 / v =
      (Real.exp u / (1 + Real.exp u) ^ 2) ^ 2 / (τ ^ 2 * v) := by
    field_simp
  rw [this]
  exact div_le_div_of_nonneg_right hsq (by positivity)

end Fisher

end CompositeExt

#print axioms CompositeExt.hasDerivAt_score
#print axioms CompositeExt.fisher_gaussian_location
#print axioms CompositeExt.fisher_softGate_le
