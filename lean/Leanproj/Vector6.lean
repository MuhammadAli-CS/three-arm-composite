/-
Theorem 4 of note/vector/vector_theory.tex for Gaussian data: a nondegenerate normal density
satisfies the assumptions on the density used in Vector5.
-/
import Leanproj.Vector5

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace VectorH

variable {N : ℕ}

/-- The quadratic form of a matrix. -/
def qf {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℝ) : ℝ := v ⬝ᵥ (A *ᵥ v)

lemma continuous_qf {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : Continuous (qf A) := by
  unfold qf dotProduct mulVec dotProduct; fun_prop

/-- A positive definite form is bounded below by a multiple of the sum of squares. -/
lemma qf_lower (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : ∀ v, v ≠ 0 → 0 < qf A v) :
    ∃ c, 0 < c ∧ ∀ v, c * ∑ k, v k ^ 2 ≤ qf A v := by
  have hcomp : IsCompact (Metric.sphere (0 : Fin (N + 1) → ℝ) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : Fin (N + 1) → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨u, hu, hmin⟩ := hcomp.exists_isMinOn hne (continuous_qf A).continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl; simp at hu
  have hm := hA u hu0
  refine ⟨qf A u / (N + 1), by positivity, fun v => ?_⟩
  have h1 : qf A u * ‖v‖ ^ 2 ≤ qf A v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [qf]
    · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h := hmin (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin (N + 1) → ℝ) 1 by
        simp [norm_smul, hv'.ne'])
      have h2 : qf A (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * qf A v := by
        unfold qf
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      have h3 : qf A u ≤ qf A (‖v‖⁻¹ • v) := h
      rw [h2, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h3
      exact h3
  have h2 : ∑ k, v k ^ 2 ≤ (N + 1) * ‖v‖ ^ 2 := by
    calc ∑ k, v k ^ 2 ≤ ∑ _k : Fin (N + 1), ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := norm_le_pi_norm v k
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by simp
  calc qf A u / (N + 1) * ∑ k, v k ^ 2 ≤ qf A u / (N + 1) * ((N + 1) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = qf A u * ‖v‖ ^ 2 := by field_simp
    _ ≤ _ := h1

/-- `exp (-c ∑ (y_k - m_k)²)`. -/
noncomputable def bump {M : ℕ} (c : ℝ) (m : Fin M → ℝ) (y : Fin M → ℝ) : ℝ :=
  Real.exp (-c * ∑ k, (y k - m k) ^ 2)

lemma bump_prod {M : ℕ} (c : ℝ) (m y : Fin M → ℝ) :
    bump c m y = ∏ k, Real.exp (-c * (y k - m k) ^ 2) := by
  rw [bump, Finset.mul_sum, Real.exp_sum]

lemma int_one {c : ℝ} (hc : 0 < c) (m : ℝ) : Integrable fun t : ℝ => Real.exp (-c * (t - m) ^ 2) :=
  (integrable_exp_neg_mul_sq hc).comp_sub_right m

lemma int_abs {c : ℝ} (hc : 0 < c) (m : ℝ) :
    Integrable fun t : ℝ => |t| * Real.exp (-c * (t - m) ^ 2) := by
  have h1 : Integrable fun t : ℝ => (t - m) * Real.exp (-c * (t - m) ^ 2) :=
    (integrable_mul_exp_neg_mul_sq hc).comp_sub_right m
  have h2 := h1.add ((int_one hc m).const_mul m)
  refine h2.abs.congr (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply]
  rw [← add_mul, sub_add_cancel, abs_mul, Real.abs_exp]

lemma int_bump {M : ℕ} {c : ℝ} (hc : 0 < c) (m : Fin M → ℝ) : Integrable (bump c m) := by
  have h : bump c m = fun y => ∏ k, Real.exp (-c * (y k - m k) ^ 2) := funext (bump_prod c m)
  rw [h]
  exact Integrable.fintype_prod (f := fun k t => Real.exp (-c * (t - m k) ^ 2))
    fun k => int_one hc (m k)

lemma int_norm_bump {M : ℕ} {c : ℝ} (hc : 0 < c) (m : Fin M → ℝ) :
    Integrable fun y => ‖y‖ * bump c m y := by
  have h1 : ∀ k : Fin M, Integrable fun y : Fin M → ℝ => |y k| * bump c m y := by
    intro k
    have : (fun y : Fin M → ℝ => |y k| * bump c m y)
        = fun y => ∏ l, (if l = k then |y l| else 1) * Real.exp (-c * (y l - m l) ^ 2) := by
      funext y; rw [Finset.prod_mul_distrib, bump_prod]; simp
    rw [this]
    refine Integrable.fintype_prod
      (f := fun l t => (if l = k then |t| else 1) * Real.exp (-c * (t - m l) ^ 2)) fun l => ?_
    by_cases h : l = k
    · simpa [h] using int_abs hc (m k)
    · simpa [h] using int_one hc (m l)
  have hcb : Continuous (bump c m) := by unfold bump; fun_prop
  refine (integrable_finsetSum Finset.univ fun k _ => h1 k).mono'
    (continuous_norm.mul hcb).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hb : 0 ≤ bump c m y := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hb), ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hb
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)).2 fun k => ?_
  exact Finset.single_le_sum (f := fun k => |y k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)

/-- Normalizing constant. -/
noncomputable def nc (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (m : Fin (N + 1) → ℝ) : ℝ :=
  ∫ β, Real.exp (-(1 / 2) * qf A (β - m))

/-- The normal density with mean `m` and precision matrix `A`. -/
noncomputable def gd (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (m : Fin (N + 1) → ℝ)
    (β : Fin (N + 1) → ℝ) : ℝ := (nc A m)⁻¹ * Real.exp (-(1 / 2) * qf A (β - m))

theorem gd_ok (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : ∀ v, v ≠ 0 → 0 < qf A v)
    (m : Fin (N + 1) → ℝ) :
    (∃ P, Dens (gd A m) P) ∧ Integrable (gd A m) ∧ ∫ β, gd A m β = 1 ∧ ∀ β, 0 < gd A m β := by
  obtain ⟨c, hc, hq⟩ := qf_lower A hA
  have hc2 : 0 < c / 2 := by positivity
  have hcont : Continuous fun β : Fin (N + 1) → ℝ => Real.exp (-(1 / 2) * qf A (β - m)) := by
    have := (continuous_qf A).comp (continuous_id.sub continuous_const : Continuous fun β => β - m)
    exact Real.continuous_exp.comp (continuous_const.mul this)
  have hle : ∀ β, Real.exp (-(1 / 2) * qf A (β - m)) ≤ bump (c / 2) m β := by
    intro β
    refine Real.exp_le_exp.2 ?_
    have := hq (β - m)
    simp only [Pi.sub_apply] at this
    linarith
  have hint : Integrable fun β : Fin (N + 1) → ℝ => Real.exp (-(1 / 2) * qf A (β - m)) :=
    (int_bump hc2 m).mono' hcont.aestronglyMeasurable (ae_of_all _ fun β => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle β)
  have hZ : 0 < nc A m := integral_exp_pos hint
  refine ⟨⟨fun i y => (nc A m)⁻¹ * bump (c / 2) (fun k => m (i.succAbove k)) y, ?_⟩,
    hint.const_mul _, ?_, fun β => mul_pos (inv_pos.2 hZ) (Real.exp_pos _)⟩
  · refine ⟨continuous_const.mul hcont, fun β => (mul_pos (inv_pos.2 hZ) (Real.exp_pos _)).le,
      fun i t y => ?_, fun i => (int_bump hc2 _).const_mul _, fun i => ?_⟩
    · refine mul_le_mul_of_nonneg_left ((hle _).trans (Real.exp_le_exp.2 ?_)) (inv_pos.2 hZ).le
      rw [Fin.sum_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      nlinarith [sq_nonneg (t - m i)]
    · refine ((int_norm_bump hc2 (fun k => m (i.succAbove k))).const_mul (nc A m)⁻¹).congr
        (ae_of_all _ fun y => ?_)
      simp only; ring
  · simp only [gd]
    rw [integral_const_mul]; exact inv_mul_cancel₀ hZ.ne'

/-- **Theorem 4 for GP data.** The data (all observed coordinates of `h`) are normal with positive
definite precision matrix `A`; given the data, `h(x) = h(x₁) + τ (b_τ + D_τ β + S_τ ω)`. -/
theorem gate_near_data_gaussian {r : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : ∀ v, v ≠ 0 → 0 < qf A v)
    (m : Fin (N + 1) → ℝ) {e : J → Fin (N + 1)} (he : Function.Injective e) {a : J → ℝ}
    {b : ℝ → J → ℝ} {D : ℝ → J → Fin (N + 1) → ℝ} {S : ℝ → J → EuclideanSpace ℝ (Fin r)}
    {b0 : J → ℝ} {D0 : J → Fin (N + 1) → ℝ} {S0 : J → EuclideanSpace ℝ (Fin r)}
    (hb : ∀ j, Tendsto (fun τ => b τ j) (𝓝[>] 0) (𝓝 (b0 j)))
    (hD : ∀ j i, Tendsto (fun τ => D τ j i) (𝓝[>] 0) (𝓝 (D0 j i)))
    (hS : ∀ j, Tendsto (fun τ => S τ j) (𝓝[>] 0) (𝓝 (S0 j)))
    {F : (Fin (N + 1) → ℝ) → C} (hF : Measurable F)
    (hG : ∃ B : Set C, ∀ β, (∀ j, β (e j) ≤ a j) ↔ F β ∈ B) :
    Tendsto (fun τ => τ⁻¹ * (errF F (gd A m) (pass e a b D S τ) - errH (gd A m) (pass e a b D S τ)))
      (𝓝[>] 0)
      (𝓝 (∑ j, ∫ y, wgt (gd A m) e a j y * (absSlope e a b0 D0 S0 j y - ‖S0 j‖ / √Real.pi))) ∧
    ((∃ j, S0 j ≠ 0) →
      0 < ∑ j, ∫ y, wgt (gd A m) e a j y * (absSlope e a b0 D0 S0 j y - ‖S0 j‖ / √Real.pi) ∧
      ∃ ℓ, 1 - 1 / √2 ≤ ℓ ∧
        Tendsto (fun τ => (errF F (gd A m) (pass e a b D S τ) - errH (gd A m) (pass e a b D S τ))
          / errF F (gd A m) (pass e a b D S τ)) (𝓝[>] 0) (𝓝 ℓ)) := by
  obtain ⟨⟨P, hP⟩, hi, h1, hpos⟩ := gd_ok A hA m
  exact gate_near_data he hP hi h1 hpos hb hD hS hF hG

end VectorH
#print axioms VectorH.gate_near_data_gaussian
