/-
Hermite polynomials under the standard normal law: Stein's identity for polynomials,
orthogonality, and the averaging rule `E he_n(r u + s ζ) = r^n he_n(u)` for `r² + s² = 1`.
-/
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open MeasureTheory ProbabilityTheory Filter Topology Polynomial

namespace Herm

/-- Standard normal law. -/
local notation "γ" => gaussianReal 0 1

lemma int_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) γ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ENNReal) (by simp)).integrable_norm_pow
    hn.ne'
  refine h.mono (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

lemma int_poly (p : ℝ[X]) : Integrable (fun x => p.eval x) γ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a => simpa using (int_pow n).const_mul a

lemma pdf_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

lemma hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have e : gaussianPDFReal 0 1 = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext pdf_eq
  rw [e]
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1
    simp; ring
  convert (h1.exp).const_mul ((√(2 * Real.pi))⁻¹) using 1
  ring

lemma int_poly_pdf (p : ℝ[X]) :
    Integrable (fun x => p.eval x * gaussianPDFReal 0 1 x) volume := by
  have h := int_poly p
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF] using h

lemma integral_poly (p : ℝ[X]) :
    ∫ x, p.eval x ∂γ = ∫ x, p.eval x * gaussianPDFReal 0 1 x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp [mul_comm]

/-- **Stein's identity** for polynomials. -/
lemma stein (p : ℝ[X]) : ∫ x, x * p.eval x ∂γ = ∫ x, (derivative p).eval x ∂γ := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => p.eval x)
    (u' := fun x => (derivative p).eval x) (v := gaussianPDFReal 0 1)
    (v' := fun x => -x * gaussianPDFReal 0 1 x) (fun x _ => Polynomial.hasDerivAt p x)
    (fun x _ => hasDerivAt_pdf x) ?_ (int_poly_pdf _) (int_poly_pdf p)
  · have e1 := integral_poly (X * p)
    simp only [eval_mul, eval_X] at e1
    rw [e1, integral_poly]
    have e2 : ∫ x, x * p.eval x * gaussianPDFReal 0 1 x
        = -∫ x, p.eval x * (-x * gaussianPDFReal 0 1 x) := by
      rw [← integral_neg]; congr 1; ext x; ring
    rw [e2, h, neg_neg]
  · have := int_poly_pdf (-(X * p))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp; ring

/-- Hermite polynomials with real coefficients (monic, not normalized). -/
noncomputable def he (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

@[simp] lemma he_zero : he 0 = 1 := by simp [he]

@[simp] lemma he_one : he 1 = X := by simp [he]

lemma he_succ (n : ℕ) : he (n + 1) = X * he n - derivative (he n) := by
  simp [he, hermite_succ, derivative_map]

lemma deriv_he (n : ℕ) : derivative (he n) = (n : ℝ[X]) * he (n - 1) := by
  rw [he, derivative_map, derivative_hermite]; simp [he]

lemma he_step (n : ℕ) (q : ℝ[X]) :
    ∫ x, (he (n + 1)).eval x * q.eval x ∂γ = ∫ x, (he n).eval x * (derivative q).eval x ∂γ := by
  have h := stein (he n * q)
  simp only [derivative_mul, eval_add, eval_mul] at h
  have i1 := int_poly (derivative (he n) * q)
  have i2 := int_poly (he n * derivative q)
  have i3 := int_poly (X * (he n * q))
  simp only [eval_mul, eval_X] at i1 i2 i3
  rw [integral_add i1 i2] at h
  have e : ∀ x, (he (n + 1)).eval x * q.eval x
      = x * ((he n).eval x * q.eval x) - (derivative (he n)).eval x * q.eval x := by
    intro x; rw [he_succ]; simp; ring
  simp_rw [e]
  rw [integral_sub i3 i1, h]; ring

lemma he_orth (m n : ℕ) :
    ∫ x, (he n).eval x * (he m).eval x ∂γ = if n = m then (n.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    rcases m with _ | m
    · simp
    · have h := he_step m 1
      simp only [he_zero, eval_one, one_mul]
      simp only [eval_one, mul_one, derivative_one, eval_zero, mul_zero, integral_zero] at h
      rw [h]; simp
  | succ n ih =>
    rw [he_step]
    rcases m with _ | m
    · simp
    · rw [deriv_he]
      have : ∀ x : ℝ, (he n).eval x * ((((m + 1 : ℕ) : ℝ[X]) * he (m + 1 - 1)).eval x)
          = (m + 1 : ℝ) * ((he n).eval x * (he m).eval x) := by
        intro x; simp; ring
      simp_rw [this]
      rw [integral_const_mul, ih]
      by_cases h : n = m
      · subst h; simp [Nat.factorial_succ]
      · simp [h]

/-- **Averaging shrinks Hermite polynomials**: `E he_n(r u + s ζ) = r^n he_n(u)`. -/
lemma he_avg {r s : ℝ} (h : r ^ 2 + s ^ 2 = 1) (n : ℕ) (u : ℝ) :
    ∫ z, (he n).eval (r * u + s * z) ∂γ = r ^ n * (he n).eval u := by
  have key : ∀ p : ℝ[X], ∀ z, p.eval (r * u + s * z) = (p.comp (C (r * u) + C s * X)).eval z := by
    intro p z; simp
  have step : ∀ n, ∫ z, (he (n + 1)).eval (r * u + s * z) ∂γ
      = r * u * ∫ z, (he n).eval (r * u + s * z) ∂γ
        - r ^ 2 * (n * ∫ z, (he (n - 1)).eval (r * u + s * z) ∂γ) := by
    intro n
    set q := (he n).comp (C (r * u) + C s * X) with hq
    have hst := stein q
    have hd : ∀ z, (derivative q).eval z = s * (n * (he (n - 1)).eval (r * u + s * z)) := by
      intro z
      rw [hq, derivative_comp, deriv_he]; simp
    simp_rw [hd] at hst
    rw [integral_const_mul, integral_const_mul] at hst
    have i1 : Integrable (fun z => (he n).eval (r * u + s * z)) γ := by
      simp_rw [key]; exact int_poly _
    have i2 : Integrable (fun z => (he (n - 1)).eval (r * u + s * z)) γ := by
      simp_rw [key]; exact int_poly _
    have i3 : Integrable (fun z => z * q.eval z) γ := by
      have := int_poly (X * q); simpa using this
    have e : ∀ z, (he (n + 1)).eval (r * u + s * z)
        = (r * u * (he n).eval (r * u + s * z) + s * (z * q.eval z))
          - n * (he (n - 1)).eval (r * u + s * z) := by
      intro z
      rw [he_succ, deriv_he, hq, ← key]; simp; ring
    simp_rw [e]
    have i4 : Integrable (fun z => r * u * (he n).eval (r * u + s * z) + s * (z * q.eval z)) γ :=
      (i1.const_mul _).add (i3.const_mul _)
    rw [integral_sub i4 (i2.const_mul _),
      integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hst]
    linear_combination (n * ∫ z, (he (n - 1)).eval (r * u + s * z) ∂γ) * h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp
    · rw [step, ih n (by omega)]
      rcases n with _ | n
      · simp
      · rw [ih (n + 1 - 1) (by omega), he_succ (n + 1), deriv_he]
        simp only [Nat.add_sub_cancel, eval_sub, eval_mul, eval_X, eval_natCast]
        ring

/-- Three-term recurrence `x he_n = he_{n+1} + n he_{n-1}`. -/
lemma he_rec (n : ℕ) (x : ℝ) :
    x * (he n).eval x = (he (n + 1)).eval x + n * (he (n - 1)).eval x := by
  rw [he_succ, deriv_he]; simp

end Herm
