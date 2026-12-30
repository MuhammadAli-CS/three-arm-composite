/-
The pass/fail gate near a measured point (note/vector/vector_theory.tex, Theorem 4).
Data `β` (all coordinates of all observations of `h`) have density `p`. Given the data,
`h(x) = h(x₁) + τ (b_τ + D_τ β + S_τ ω)` with `ω` standard normal, which is the GP conditioning
formula divided by the distance `τ`.
-/
import Leanproj.Vector3
import Leanproj.Quantify
import Leanproj.QuantifyGate
import Mathlib.MeasureTheory.Function.FactorsThrough

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace VectorH

/-! ## Two exact statements about a yes/no variable -/

section YesNo

variable {α Ω' : Type*} [MeasurableSpace α] [MeasurableSpace Ω']
  {ρ : Measure α} [IsProbabilityMeasure ρ] {γ : Measure Ω'} [IsProbabilityMeasure γ]

/-- Yes/no variable. -/
noncomputable def yn (s : Set (α × Ω')) : α × Ω' → ℝ := s.indicator 1

lemma measurable_yn {s : Set (α × Ω')} (hs : MeasurableSet s) : Measurable (yn s) :=
  measurable_const.indicator hs

lemma yn_bdd (s : Set (α × Ω')) (q : α × Ω') : ‖yn s q‖ ≤ 1 := by
  by_cases h : q ∈ s <;> simp [yn, h]

lemma memLp_yn {s : Set (α × Ω')} (hs : MeasurableSet s) : MemLp (yn s) 2 (ρ.prod γ) :=
  MemLp.of_bound (measurable_yn hs).aestronglyMeasurable 1 (ae_of_all _ (yn_bdd s))

/-- Composite's prediction. -/
noncomputable def pr (γ : Measure Ω') (s : Set (α × Ω')) (x : α) : ℝ := γ.real (Prod.mk x ⁻¹' s)

lemma measurable_pr {s : Set (α × Ω')} (hs : MeasurableSet s) : Measurable (pr γ s) :=
  (measurable_measure_prodMk_left hs).ennreal_toReal

lemma pr_nonneg (s : Set (α × Ω')) (x : α) : 0 ≤ pr γ s x := measureReal_nonneg
lemma pr_le_one (s : Set (α × Ω')) (x : α) : pr γ s x ≤ 1 := measureReal_le_one

lemma int_yn {s : Set (α × Ω')} (hs : MeasurableSet s) (x : α) :
    ∫ ω, yn s (x, ω) ∂γ = pr γ s x := by
  have : (fun ω => yn s (x, ω)) = (Prod.mk x ⁻¹' s).indicator 1 := rfl
  rw [this, integral_indicator_one (measurable_prodMk_left hs), pr]

lemma memLp_pr {s : Set (α × Ω')} (hs : MeasurableSet s) :
    MemLp (fun q : α × Ω' => pr γ s q.1) 2 (ρ.prod γ) :=
  MemLp.of_bound ((measurable_pr hs).comp measurable_fst).aestronglyMeasurable 1
    (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (pr_nonneg _ _)]; exact pr_le_one _ _)

lemma condExp_yn {s : Set (α × Ω')} (hs : MeasurableSet s) :
    (fun q : α × Ω' => pr γ s q.1) =ᵐ[ρ.prod γ]
      (ρ.prod γ)[yn s | MeasurableSpace.comap Prod.fst inferInstance] := by
  have iH := (memLp_pr (ρ := ρ) (γ := γ) hs).integrable one_le_two
  have iR := (memLp_yn (ρ := ρ) (γ := γ) hs).integrable one_le_two
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le iR
    (fun _ _ _ => iH.integrableOn) ?_ ?_
  · rintro U ⟨T, -, rfl⟩ -
    rw [← Set.prod_univ, setIntegral_prod _ iH.integrableOn, setIntegral_prod _ iR.integrableOn]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Measure.restrict_univ, int_yn hs, integral_const, probReal_univ, one_smul]
  · have : Measurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun q : α × Ω' => pr γ s q.1) := (measurable_pr hs).comp (comap_measurable Prod.fst)
    exact this.stronglyMeasurable.aestronglyMeasurable

/-- **Step 2 of the proof.** Composite's expected remaining variance is half the probability that
two independent draws given the data disagree. -/
theorem condVar_two_draws {s : Set (α × Ω')} (hs : MeasurableSet s) :
    ∫ q, (yn s q - ((ρ.prod γ)[yn s | MeasurableSpace.comap Prod.fst inferInstance]) q) ^ 2
        ∂(ρ.prod γ)
      = 2⁻¹ * ∫ q : α × (Ω' × Ω'), (yn s (q.1, q.2.1) - yn s (q.1, q.2.2)) ^ 2
        ∂(ρ.prod (γ.prod γ)) := by
  have h1 : ∫ q, (yn s q - ((ρ.prod γ)[yn s | MeasurableSpace.comap Prod.fst inferInstance]) q) ^ 2
        ∂(ρ.prod γ) = ∫ q, (yn s q - pr γ s q.1) ^ 2 ∂(ρ.prod γ) := by
    refine integral_congr_ae ?_
    filter_upwards [condExp_yn (ρ := ρ) (γ := γ) hs] with q hq
    rw [← hq]
  have hsq : ∀ q, yn s q ^ 2 = yn s q := fun q => by by_cases h : q ∈ s <;> simp [yn, h]
  have hiω : ∀ x, Integrable (fun ω => yn s (x, ω)) γ := fun x =>
    Integrable.of_bound ((measurable_yn hs).comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun ω => yn_bdd s _)
  have i1 : Integrable (fun q => (yn s q - pr γ s q.1) ^ 2) (ρ.prod γ) :=
    ((memLp_yn hs).sub (memLp_pr hs)).integrable_sq
  have m2 : Measurable fun q : α × (Ω' × Ω') => (yn s (q.1, q.2.1) - yn s (q.1, q.2.2)) ^ 2 :=
    (((measurable_yn hs).comp (by fun_prop : Measurable fun q : α × (Ω' × Ω') => (q.1, q.2.1))).sub
      ((measurable_yn hs).comp (by fun_prop :
        Measurable fun q : α × (Ω' × Ω') => (q.1, q.2.2)))).pow_const 2
  have i2 : Integrable (fun q : α × (Ω' × Ω') => (yn s (q.1, q.2.1) - yn s (q.1, q.2.2)) ^ 2)
      (ρ.prod (γ.prod γ)) := by
    refine Integrable.of_bound m2.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
    by_cases h : (q.1, q.2.1) ∈ s <;> by_cases h' : (q.1, q.2.2) ∈ s <;> simp [yn, h, h']
  rw [h1, integral_prod _ i1, integral_prod _ i2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e1 : ∫ ω, (yn s (x, ω) - pr γ s x) ^ 2 ∂γ = pr γ s x * (1 - pr γ s x) := by
    have e : ∀ ω, (yn s (x, ω) - pr γ s x) ^ 2
        = pr γ s x ^ 2 + (1 - 2 * pr γ s x) * yn s (x, ω) := fun ω => by
      have := hsq (x, ω); linear_combination this
    simp_rw [e]
    rw [integral_add (integrable_const _) ((hiω x).const_mul _), integral_const_mul, int_yn hs]
    simp; ring
  have e2 : ∫ w : Ω' × Ω', (yn s (x, w.1) - yn s (x, w.2)) ^ 2 ∂(γ.prod γ)
      = 2 * (pr γ s x * (1 - pr γ s x)) := by
    have e : ∀ w : Ω' × Ω', (yn s (x, w.1) - yn s (x, w.2)) ^ 2
        = yn s (x, w.1) * 1 + 1 * yn s (x, w.2) - 2 * (yn s (x, w.1) * yn s (x, w.2)) := fun w => by
      have h1 := hsq (x, w.1); have h2 := hsq (x, w.2); linear_combination h1 + h2
    simp_rw [e]
    have j1 := (hiω x).mul_prod (integrable_const (μ := γ) (1 : ℝ))
    have j2 := (integrable_const (μ := γ) (1 : ℝ)).mul_prod (hiω x)
    have j3 := (hiω x).mul_prod (hiω x)
    have k1 : Integrable (fun w : Ω' × Ω' => yn s (x, w.1) * 1 + 1 * yn s (x, w.2)) (γ.prod γ) :=
      j1.add j2
    rw [integral_sub k1 (j3.const_mul 2), integral_add j1 j2, integral_const_mul 2,
      integral_prod_mul (fun ω => yn s (x, ω)) (fun _ => (1 : ℝ)),
      integral_prod_mul (fun _ => (1 : ℝ)) (fun ω => yn s (x, ω)),
      integral_prod_mul (fun ω => yn s (x, ω)) (fun ω => yn s (x, ω)), int_yn hs]
    simp; ring
  simp only [e1, e2]; ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- **Step 1 of the proof.** If the scores `F` take finitely many values and `G` is one of them,
predicting `f` from `F` is as good as predicting `f = G`, up to the square of the probability
that they differ. -/
theorem condVar_finite {F : Ω → C} (hF : Measurable F) {f G : Ω → ℝ} (hf : MemLp f 2 μ)
    (hG : MemLp G 2 μ) (hGF : StronglyMeasurable[MeasurableSpace.comap F inferInstance] G) :
    |∫ ω, (f ω - (μ[f | MeasurableSpace.comap F inferInstance]) ω) ^ 2 ∂μ
      - ∫ ω, (f ω - G ω) ^ 2 ∂μ| ≤ (∑ c, ((μ.map F).real {c})⁻¹) * (∫ ω, |f ω - G ω| ∂μ) ^ 2 := by
  have hle : MeasurableSpace.comap F inferInstance ≤ mΩ := hF.comap_le
  have hpy := Quantify.pyth (μ := μ) hle hf hG hGF
  set R := ∫ ω, |f ω - G ω| ∂μ
  have hi : Integrable (fun ω => f ω - G ω) μ := (hf.sub hG).integrable one_le_two
  have hsm : StronglyMeasurable[MeasurableSpace.comap F inferInstance] fun ω => (μ[f | MeasurableSpace.comap F inferInstance]) ω - G ω :=
    stronglyMeasurable_condExp.sub hGF
  obtain ⟨ψ, -, hψF⟩ := StronglyMeasurable.exists_eq_measurable_comp hsm
  have key : ∫ ω, ((μ[f | MeasurableSpace.comap F inferInstance]) ω - G ω) ^ 2 ∂μ ≤ (∑ c, ((μ.map F).real {c})⁻¹) * R ^ 2 := by
    have h1 : ∫ ω, ((μ[f | MeasurableSpace.comap F inferInstance]) ω - G ω) ^ 2 ∂μ = ∑ c, (μ.map F).real {c} * ψ c ^ 2 := by
      have : (fun ω => ((μ[f | MeasurableSpace.comap F inferInstance]) ω - G ω) ^ 2) = fun ω => (fun c => ψ c ^ 2) (F ω) := by
        funext ω; have := congrFun hψF ω; simp only [Function.comp] at this; simp only [this]
      rw [this, ← integral_map (φ := F) (f := fun c => ψ c ^ 2) hF.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
      haveI : IsFiniteMeasure (μ.map F) := by infer_instance
      rw [integral_fintype Integrable.of_finite]
      simp
    rw [h1, Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    have hms : MeasurableSet[MeasurableSpace.comap F inferInstance] (F ⁻¹' {c}) := ⟨{c}, measurableSet_singleton c, rfl⟩
    have h2 : (μ.map F).real {c} = μ.real (F ⁻¹' {c}) :=
      map_measureReal_apply hF (measurableSet_singleton c)
    have h3 : ψ c * μ.real (F ⁻¹' {c}) = ∫ ω in F ⁻¹' {c}, (f ω - G ω) ∂μ := by
      have i1 : Integrable f μ := hf.integrable one_le_two
      have i2 : Integrable G μ := hG.integrable one_le_two
      rw [integral_sub i1.integrableOn i2.integrableOn, ← setIntegral_condExp hle i1 hms,
        ← integral_sub integrable_condExp.integrableOn i2.integrableOn]
      have : ∫ ω in F ⁻¹' {c}, ((μ[f | MeasurableSpace.comap F inferInstance]) ω - G ω) ∂μ = ∫ _ω in F ⁻¹' {c}, ψ c ∂μ := by
        refine setIntegral_congr_fun (hle _ hms) fun ω hω => ?_
        have h := congrFun hψF ω
        have hω' : F ω = c := hω
        simp only [Function.comp, hω'] at h
        exact h
      rw [this]; simp [mul_comm]
    have h4 : |ψ c * μ.real (F ⁻¹' {c})| ≤ R := by
      rw [h3]
      refine (abs_integral_le_integral_abs).trans ?_
      exact setIntegral_le_integral hi.abs (ae_of_all _ fun ω => abs_nonneg _)
    rw [h2]
    set r := μ.real (F ⁻¹' {c})
    have hr : 0 ≤ r := measureReal_nonneg
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h5 : (ψ c * r) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
      rw [inv_mul_eq_div, le_div_iff₀ h0]
      nlinarith
  have hnn : 0 ≤ ∫ ω, ((μ[f | MeasurableSpace.comap F inferInstance]) ω - G ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hpy' : ∫ ω, (f ω - G ω) ^ 2 ∂μ = ∫ ω, (f ω - (μ[f | MeasurableSpace.comap F inferInstance]) ω) ^ 2 ∂μ
      + ∫ ω, ((μ[f | MeasurableSpace.comap F inferInstance]) ω - G ω) ^ 2 ∂μ := by
    rw [hpy]; congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only; ring
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

end YesNo

/-! ## Mean absolute values of Gaussians -/

section AbsMean

variable {r : ℕ}
local notation "𝔼r" => EuclideanSpace ℝ (Fin r)

lemma abs_mean_std : ∫ x, |x| ∂(gaussianReal 0 1) = √(2 / Real.pi) := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 : (fun x : ℝ => |x|) = fun x => 2 * max x 0 - x := by
    funext x; rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hm : Integrable (fun x : ℝ => max x 0) (gaussianReal 0 1) := hi.pos_part
  have h0 : ∫ x, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [h1, integral_sub (hm.const_mul 2) hi, integral_const_mul, Quantify.mean_pos_part, h0,
    sub_zero, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
  have h2 : √2 ≠ 0 := by positivity
  have h3 : √Real.pi ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

lemma abs_mean_real (v : ℝ≥0) : ∫ x, |x| ∂(gaussianReal 0 v) = √v * √(2 / Real.pi) := by
  have h : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √v * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [h, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_const_mul, abs_mean_std]

lemma law_inner (S : 𝔼r) :
    (stdGaussian 𝔼r).map (fun ω => ⟪S, ω⟫) = gaussianReal 0 (‖S‖₊ ^ 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian 𝔼r) (innerSL ℝ S)
  have h1 : (fun ω : 𝔼r => ⟪S, ω⟫) = innerSL ℝ S := rfl
  rw [h1, h, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  congr 1
  ext; simp [innerSL_apply_norm]

lemma abs_mean_inner (S : 𝔼r) :
    ∫ ω, |⟪S, ω⟫| ∂(stdGaussian 𝔼r) = ‖S‖ * √(2 / Real.pi) := by
  rw [← integral_map (φ := fun ω : 𝔼r => ⟪S, ω⟫) (f := fun x => |x|) (by fun_prop) (by fun_prop),
    law_inner, abs_mean_real]
  simp

/-- Two independent draws: `E|⟪S, ω⟫ - ⟪S, ω'⟫| = 2‖S‖/√π`. -/
lemma abs_mean_diff (S : 𝔼r) :
    ∫ w : 𝔼r × 𝔼r, |⟪S, w.1⟫ - ⟪S, w.2⟫| ∂((stdGaussian 𝔼r).prod (stdGaussian 𝔼r))
      = 2 * (‖S‖ / √Real.pi) := by
  have hlaw : ((stdGaussian 𝔼r).prod (stdGaussian 𝔼r)).map (fun w : 𝔼r × 𝔼r => ⟪S, w.1⟫ - ⟪S, w.2⟫)
      = gaussianReal 0 (‖S‖₊ ^ 2 + ‖S‖₊ ^ 2) := by
    have h1 : (fun w : 𝔼r × 𝔼r => ⟪S, w.1⟫ - ⟪S, w.2⟫)
        = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (fun ω : 𝔼r => ⟪S, ω⟫) (fun ω : 𝔼r => ⟪-S, ω⟫) := by
      funext w; simp [sub_eq_add_neg]
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), law_inner, law_inner, nnNorm_neg]
    have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := ‖S‖₊ ^ 2) (v₂ := ‖S‖₊ ^ 2)
    rw [Measure.conv] at this
    rw [this]; simp
  rw [← integral_map (φ := fun w : 𝔼r × 𝔼r => ⟪S, w.1⟫ - ⟪S, w.2⟫) (f := fun x => |x|)
    (by fun_prop) (by fun_prop), hlaw, abs_mean_real]
  have h2 : ((‖S‖₊ ^ 2 + ‖S‖₊ ^ 2 : ℝ≥0) : ℝ) = 2 * ‖S‖ ^ 2 := by push_cast; ring
  rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by norm_num)]
  have h3 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc √2 * ‖S‖ * (√2 / √Real.pi) = (√2 * √2) * (‖S‖ / √Real.pi) := by ring
    _ = _ := by rw [h3]

lemma integrable_abs_inner (S : 𝔼r) : Integrable (fun ω => ⟪S, ω⟫) (stdGaussian 𝔼r) :=
  (IsGaussian.integrable_id (μ := stdGaussian 𝔼r)).const_inner S

/-- A shift never lowers the mean absolute value. -/
lemma abs_mean_shift (m : ℝ) (S : 𝔼r) :
    ‖S‖ * √(2 / Real.pi) ≤ ∫ ω, |m + ⟪S, ω⟫| ∂(stdGaussian 𝔼r) := by
  have hi := integrable_abs_inner S
  have hs : ∫ ω, |m + ⟪S, ω⟫| ∂(stdGaussian 𝔼r) = ∫ ω, |m - ⟪S, ω⟫| ∂(stdGaussian 𝔼r) := by
    have e1 := integral_map (μ := stdGaussian 𝔼r) (φ := fun ω : 𝔼r => ⟪S, ω⟫)
      (f := fun x => |m + x|) (by fun_prop) (by fun_prop)
    have e2 := integral_map (μ := stdGaussian 𝔼r) (φ := fun ω : 𝔼r => ⟪-S, ω⟫)
      (f := fun x => |m + x|) (by fun_prop) (by fun_prop)
    rw [law_inner] at e1 e2
    rw [nnNorm_neg, e1] at e2
    rw [e2]; simp [sub_eq_add_neg]
  have i1 : Integrable (fun ω => |m + ⟪S, ω⟫|) (stdGaussian 𝔼r) := ((integrable_const m).add hi).abs
  have i2 : Integrable (fun ω => |m - ⟪S, ω⟫|) (stdGaussian 𝔼r) := ((integrable_const m).sub hi).abs
  have h : 2 * ∫ ω, |⟪S, ω⟫| ∂(stdGaussian 𝔼r)
      ≤ ∫ ω, |m + ⟪S, ω⟫| ∂(stdGaussian 𝔼r) + ∫ ω, |m - ⟪S, ω⟫| ∂(stdGaussian 𝔼r) := by
    rw [← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono (hi.abs.const_mul 2) (i1.add i2) fun ω => ?_
    show 2 * |⟪S, ω⟫| ≤ |m + ⟪S, ω⟫| + |m - ⟪S, ω⟫|
    have := abs_sub (m + ⟪S, ω⟫) (m - ⟪S, ω⟫)
    rw [show m + ⟪S, ω⟫ - (m - ⟪S, ω⟫) = 2 * ⟪S, ω⟫ by ring, abs_mul, abs_two] at this
    exact this
  rw [← hs, abs_mean_inner] at h
  linarith

end AbsMean

end VectorH
#print axioms VectorH.condVar_two_draws
#print axioms VectorH.condVar_finite
#print axioms VectorH.abs_mean_diff
#print axioms VectorH.abs_mean_shift
