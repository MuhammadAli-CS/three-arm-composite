import Leanproj.Extensions2
import Leanproj.Extensions

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal

namespace CompositeExt

/-! ## Nondegenerate Gaussian laws are equivalent to Lebesgue measure -/

section Lebesgue

theorem pi_ac {n : ℕ} (μ ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty μ (Fin.elim0), Measure.pi_of_empty ν (Fin.elim0)]
  | succ n ih =>
    have e1 := (measurePreserving_piFinSuccAbove μ 0).symm
    have e2 := (measurePreserving_piFinSuccAbove ν 0).symm
    rw [← e1.map_eq, ← e2.map_eq]
    exact ((h 0).prod (ih _ _ fun j => h _)).map (MeasurableEquiv.measurable _)

theorem volume_ac_stdGaussian (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin n)).map_eq, volume_pi]
  exact (pi_ac _ _ fun _ => gaussianReal_absolutelyContinuous' 0 one_ne_zero).map
    (by fun_prop)


open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem volume_ac_multivariateGaussian {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ multivariateGaussian m S := by
  set A := CFC.sqrt S with hA
  have hS0 : 0 ≤ S := hS.posSemidef.nonneg
  have hAA : A * A = S := CFC.sqrt_mul_sqrt_self S hS0
  have hAu : IsUnit A := by
    have : IsUnit (A * A) := hAA ▸ hS.isUnit
    exact isUnit_of_mul_isUnit_left this
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    toEuclideanCLM (𝕜 := ℝ) A with hL
  have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    have hu : IsUnit (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      obtain ⟨B, hB⟩ := hAu.exists_right_inv
      obtain ⟨C, hC⟩ := hAu.exists_left_inv
      refine ⟨⟨_, (toEuclideanCLM (𝕜 := ℝ) B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _), ?_, ?_⟩, rfl⟩
      · ext x : 1
        have hBC : C = B := by
          calc C = C * (A * B) := by rw [hB, Matrix.mul_one]
            _ = B := by rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
        change toEuclideanCLM (𝕜 := ℝ) A (toEuclideanCLM (𝕜 := ℝ) B x) = x
        apply (WithLp.ofLp_injective 2)
        simp [Matrix.mulVec_mulVec, hB]
      · ext x : 1
        have hBC : C = B := by
          calc C = C * (A * B) := by rw [hB, Matrix.mul_one]
            _ = B := by rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
        change toEuclideanCLM (𝕜 := ℝ) B (toEuclideanCLM (𝕜 := ℝ) A x) = x
        apply (WithLp.ofLp_injective 2)
        simp [Matrix.mulVec_mulVec, ← hBC, hC]
    exact (LinearMap.isUnit_iff_isUnit_det _).1 hu |>.ne_zero
  have hmapL : Measure.map L (volume : Measure (EuclideanSpace ℝ (Fin n)))
      = ENNReal.ofReal |(LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hc : ENNReal.ofReal |(LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))⁻¹| ≠ 0 := by
    simpa using hdet
  have hT : (fun x => m + L x) = (fun y => m + y) ∘ L := rfl
  have hmapT : Measure.map (fun x => m + L x) (volume : Measure (EuclideanSpace ℝ (Fin n)))
      = ENNReal.ofReal |(LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))⁻¹| • volume := by
    rw [hT, ← Measure.map_map (measurable_const_add m) L.continuous.measurable, hmapL,
      Measure.map_smul, map_add_left_eq_self]
    exact (measurable_const_add m).aemeasurable
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪
      Measure.map (fun x => m + L x) volume := hmapT ▸ Measure.absolutelyContinuous_smul hc
  refine h1.trans ?_
  unfold multivariateGaussian
  exact (volume_ac_stdGaussian n).map (by fun_prop)

/-- Lebesgue measure on `ℝⁿ` (as plain functions) is absolutely continuous w.r.t. the
coordinate law of a nondegenerate Gaussian. -/
theorem volume_ac_mvGaussian_ofLp {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (volume : Measure (Fin n → ℝ)) ≪ (multivariateGaussian m S).map (WithLp.ofLp (p := 2)) := by
  rw [← (PiLp.volume_preserving_ofLp (ι := Fin n)).map_eq]
  exact (volume_ac_multivariateGaussian m hS).map (by fun_prop)

end Lebesgue

/-! ## The independent-GP proposition with no absolute-continuity hypothesis -/

section IndepGP

/-- The joint law of the design values of two independent GPs whose Gram matrices `K₁, K₂`
are positive definite. -/
noncomputable def indepGPLaw {n : ℕ} (m₁ m₂ : EuclideanSpace ℝ (Fin n))
    (K₁ K₂ : Matrix (Fin n) (Fin n) ℝ) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ((multivariateGaussian m₁ K₁).map (WithLp.ofLp (p := 2))).prod
    ((multivariateGaussian m₂ K₂).map (WithLp.ofLp (p := 2)))

theorem volume_ac_indepGPLaw {n : ℕ} (m₁ m₂ : EuclideanSpace ℝ (Fin n))
    {K₁ K₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : K₁.PosDef) (h₂ : K₂.PosDef) :
    (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) ≪ indepGPLaw m₁ m₂ K₁ K₂ := by
  rw [Measure.volume_eq_prod]
  exact (volume_ac_mvGaussian_ofLp m₁ h₁).prod (volume_ac_mvGaussian_ofLp m₂ h₂)

/-- **Independent GPs (Proposition 4 of the note), fully unconditional form.**
`H₁ ~ N(m₁, K₁)`, `H₂ ~ N(m₂, K₂)` independent with `K₁, K₂ ≻ 0`, objective `g = h₁ + h₂`.
The Composite mean `w₁ ⬝ H₁ + w₂ ⬝ H₂` is a.s. a function of the observed sum `H₁ + H₂`
iff `w₁ = w₂`. -/
theorem indep_gps_iff_gaussian {n : ℕ} (m₁ m₂ : EuclideanSpace ℝ (Fin n))
    {K₁ K₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : K₁.PosDef) (h₂ : K₂.PosDef)
    {w₁ w₂ : Fin n → ℝ} :
    (∃ q : (Fin n → ℝ) → ℝ, ∀ᵐ u ∂(indepGPLaw m₁ m₂ K₁ K₂),
        w₁ ⬝ᵥ u.1 + w₂ ⬝ᵥ u.2 = q (u.1 + u.2)) ↔ w₁ = w₂ :=
  indep_gps_iff (volume_ac_indepGPLaw m₁ m₂ h₁ h₂)

/-- Random-variable form: for independent random vectors with these Gaussian laws, their
joint law is `indepGPLaw`, so the statement holds `P`-a.s. -/
theorem indep_gps_iff_rv {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {H₁ H₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (m₁ m₂ : EuclideanSpace ℝ (Fin n)) {K₁ K₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : K₁.PosDef) (h₂ : K₂.PosDef) (hm₁ : Measurable H₁) (hm₂ : Measurable H₂)
    (hl₁ : P.map H₁ = multivariateGaussian m₁ K₁) (hl₂ : P.map H₂ = multivariateGaussian m₂ K₂)
    (hind : IndepFun H₁ H₂ P) {w₁ w₂ : Fin n → ℝ} :
    (∃ q : (Fin n → ℝ) → ℝ, Measurable q ∧ ∀ᵐ ω ∂P,
        w₁ ⬝ᵥ (H₁ ω).ofLp + w₂ ⬝ᵥ (H₂ ω).ofLp = q ((H₁ ω).ofLp + (H₂ ω).ofLp)) ↔ w₁ = w₂ := by
  have hO : Measurable (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) := by fun_prop
  have hind' : IndepFun (fun ω => (H₁ ω).ofLp) (fun ω => (H₂ ω).ofLp) P :=
    hind.comp hO hO
  have hjoint : P.map (fun ω => ((H₁ ω).ofLp, (H₂ ω).ofLp)) = indepGPLaw m₁ m₂ K₁ K₂ := by
    have := (indepFun_iff_map_prod_eq_prod_map_map (f := fun ω => (H₁ ω).ofLp)
      (g := fun ω => (H₂ ω).ofLp) (hO.comp hm₁).aemeasurable (hO.comp hm₂).aemeasurable).1 hind'
    rw [this, indepGPLaw, ← hl₁, ← hl₂,
      Measure.map_map hO hm₁, Measure.map_map hO hm₂]
    rfl
  have hJm : Measurable (fun ω => ((H₁ ω).ofLp, (H₂ ω).ofLp)) :=
    (hO.comp hm₁).prodMk (hO.comp hm₂)
  constructor
  · rintro ⟨q, hq, hae⟩
    refine (indep_gps_iff_gaussian m₁ m₂ h₁ h₂).1 ⟨q, ?_⟩
    rw [← hjoint]
    have hqm : MeasurableSet {u : (Fin n → ℝ) × (Fin n → ℝ) |
        w₁ ⬝ᵥ u.1 + w₂ ⬝ᵥ u.2 = q (u.1 + u.2)} :=
      measurableSet_eq_fun (by fun_prop) (hq.comp (by fun_prop))
    exact (ae_map_iff hJm.aemeasurable hqm).2 hae
  · rintro rfl
    exact ⟨fun s => w₁ ⬝ᵥ s, by fun_prop,
      ae_of_all _ fun ω => (dotProduct_add _ _ _).symm⟩

end IndepGP

/-! ## The squared-exponential kernel is strictly positive definite -/

section SEKernel

open Complex

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma integral_cos_inner_stdGaussian (t : E) :
    ∫ z, Real.cos (inner ℝ z t) ∂(stdGaussian E) = Real.exp (-‖t‖ ^ 2 / 2) := by
  have h := charFun_stdGaussian t
  rw [charFun_apply] at h
  have hint : Integrable (fun z : E => Complex.exp ((inner ℝ z t : ℝ) * I)) (stdGaussian E) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have h2 := integral_re hint
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h2
  rw [h2, h]
  rw [show (-(‖t‖ : ℂ) ^ 2 / 2) = ((-‖t‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    Complex.ofReal_re]

lemma sq_sum_cos_add_sq_sum_sin {n : ℕ} (c a : Fin n → ℝ) :
    (∑ j, c j * Real.cos (a j)) ^ 2 + (∑ j, c j * Real.sin (a j)) ^ 2
      = ∑ i, ∑ j, c i * c j * Real.cos (a i - a j) := by
  simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Real.cos_sub]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma se_quadratic_eq_integral {n : ℕ} (x : Fin n → E) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * Real.exp (-‖x i - x j‖ ^ 2 / 2)
      = ∫ z, ((∑ j, c j * Real.cos (inner ℝ z (x j))) ^ 2
          + (∑ j, c j * Real.sin (inner ℝ z (x j))) ^ 2) ∂(stdGaussian E) := by
  simp_rw [sq_sum_cos_add_sq_sum_sin, ← inner_sub_right]
  have hi : ∀ i j, Integrable (fun z : E => c i * c j * Real.cos (inner ℝ z (x i - x j)))
      (stdGaussian E) := fun i j =>
    Integrable.of_bound (by fun_prop) (|c i * c j|) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_cos_inner_stdGaussian]

/-- The character `z ↦ exp(i⟪z, v⟫)` as a monoid hom on `Multiplicative E`. -/
noncomputable def charHom (v : E) : Multiplicative E →* ℂ where
  toFun z := Complex.exp ((inner ℝ (Multiplicative.toAdd z) v : ℝ) * I)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma charHom_injective : Function.Injective (charHom (d := d)) := by
  intro v w h
  by_contra hne
  have hr : 0 < ‖v - w‖ ^ 2 := by
    have : v - w ≠ 0 := sub_ne_zero.2 hne
    positivity
  set s : ℝ := Real.pi / ‖v - w‖ ^ 2
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (s • (v - w)))
  simp only [charHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
  have h2 : Complex.exp ((inner ℝ (s • (v - w)) (v - w) : ℝ) * I) = 1 := by
    rw [inner_sub_right, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1, div_self]
    exact Complex.exp_ne_zero _
  have h3 : (inner ℝ (s • (v - w)) (v - w) : ℝ) = Real.pi := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [s]
    exact div_mul_cancel₀ _ hr.ne'
  rw [h3, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- **The squared-exponential kernel is strictly positive definite** on `ℝᵈ`, for every
dimension `d`: for distinct points and nonzero coefficients the quadratic form is positive.
(Any lengthscale reduces to this one by scaling the points.) -/
theorem se_strictPD {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) {c : Fin n → ℝ}
    (hc : c ≠ 0) : 0 < ∑ i, ∑ j, c i * c j * Real.exp (-‖x i - x j‖ ^ 2 / 2) := by
  set G : E → ℝ := fun z => (∑ j, c j * Real.cos (inner ℝ z (x j))) ^ 2
      + (∑ j, c j * Real.sin (inner ℝ z (x j))) ^ 2 with hG
  have hGc : Continuous G := by fun_prop
  have hG0 : ∀ z, 0 ≤ G z := fun z => by positivity
  rw [se_quadratic_eq_integral]
  refine lt_of_le_of_ne (integral_nonneg hG0) (Ne.symm fun h0 => hc ?_)
  have hGint : Integrable G (stdGaussian E) := by
    have hb : ∀ z, G z ≤ (∑ j, |c j|) ^ 2 + (∑ j, |c j|) ^ 2 := fun z => by
      have hcs : ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ 1) →
          (∑ j, c j * f (inner ℝ z (x j))) ^ 2 ≤ (∑ j, |c j|) ^ 2 := fun f hf => by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf _)
      exact add_le_add (hcs _ Real.abs_cos_le_one) (hcs _ Real.abs_sin_le_one)
    exact Integrable.of_bound hGc.aestronglyMeasurable _
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]; exact hb z)
  have hae : G =ᵐ[stdGaussian E] 0 :=
    (integral_eq_zero_iff_of_nonneg hG0 hGint).1 h0
  have haev : G =ᵐ[volume] 0 := (volume_ac_stdGaussian d).ae_le hae
  have hGz : G = 0 := (Continuous.ae_eq_iff_eq volume hGc continuous_const).1 haev
  -- both trigonometric sums vanish everywhere, hence the character combination does
  have hsum : ∑ j, (c j : ℂ) • ⇑(charHom (x j)) = 0 := by
    funext z
    have hz := congr_fun hGz (Multiplicative.toAdd z)
    simp only [hG, Pi.zero_apply] at hz
    have hcos : ∑ j, c j * Real.cos (inner ℝ (Multiplicative.toAdd z) (x j)) = 0 := by
      nlinarith [sq_nonneg (∑ j, c j * Real.cos (inner ℝ (Multiplicative.toAdd z) (x j))),
        sq_nonneg (∑ j, c j * Real.sin (inner ℝ (Multiplicative.toAdd z) (x j)))]
    have hsin : ∑ j, c j * Real.sin (inner ℝ (Multiplicative.toAdd z) (x j)) = 0 := by
      nlinarith [sq_nonneg (∑ j, c j * Real.cos (inner ℝ (Multiplicative.toAdd z) (x j))),
        sq_nonneg (∑ j, c j * Real.sin (inner ℝ (Multiplicative.toAdd z) (x j)))]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, charHom,
      MonoidHom.coe_mk, OneHom.coe_mk]
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.zero_re]
      exact hcos
    · simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
        Complex.zero_im]
      exact hsin
  have hli := (linearIndependent_monoidHom (Multiplicative E) ℂ).comp
    (fun j => charHom (x j)) (charHom_injective.comp hx)
  funext j
  have := Fintype.linearIndependent_iff.1 hli (fun j => (c j : ℂ)) hsum j
  simpa using this

end SEKernel

/-! ## Lemma 2 in every input dimension: zero sets of analytic functions are null -/

section AnalyticNull

lemma symm_piFinSuccAbove_zero {d : ℕ} (p : ℝ × (Fin d → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p
      = Fin.cons p.1 p.2 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]

lemma analyticOnNhd_cons {d : ℕ} :
    AnalyticOnNhd ℝ (fun p : ℝ × (Fin d → ℝ) => (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ))
      Set.univ := by
  intro p _
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using analyticAt_fst
  · simp only [Fin.cons_succ]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).analyticAt _ |>.comp
      analyticAt_snd

/-- **Zero sets of analytic functions are null** on `ℝᵈ`, every `d`: an analytic function on
`ℝᵈ` that is not identically zero vanishes only on a Lebesgue-null set. -/
theorem analytic_zero_null : ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ),
    AnalyticOnNhd ℝ f Set.univ → (∃ x₀, f x₀ ≠ 0) → volume {x | f x = 0} = 0
  | 0, f, _, ⟨x₀, h₀⟩ => by
    have : {x : Fin 0 → ℝ | f x = 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rwa [Subsingleton.elim x x₀]
    rw [this, measure_empty]
  | d + 1, f, hf, ⟨x₀, h₀⟩ => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0
    rw [← volume_pi, ← volume_pi] at hmp
    set g : ℝ × (Fin d → ℝ) → ℝ := fun p => f (Fin.cons p.1 p.2) with hg
    have hga : AnalyticOnNhd ℝ g Set.univ :=
      hf.comp analyticOnNhd_cons (Set.mapsTo_univ _ _)
    have hgc : Continuous g := by
      rw [← continuousOn_univ]; exact hga.continuousOn
    set S : Set (ℝ × (Fin d → ℝ)) := {p | g p = 0}
    have hS : MeasurableSet S := measurableSet_eq_fun hgc.measurable measurable_const
    have hpre : {x : Fin (d + 1) → ℝ | f x = 0} = e ⁻¹' S := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, hg]
      have := symm_piFinSuccAbove_zero (d := d) (e x)
      rw [MeasurableEquiv.symm_apply_apply] at this
      rw [← this]
    rw [hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.measure_prod_null hS]
    set t₀ := x₀ 0
    set y₀ := Fin.tail x₀
    have hφa : AnalyticOnNhd ℝ (fun t => g (t, y₀)) Set.univ :=
      hga.comp (fun t _ => analyticAt_id.prod analyticAt_const) (Set.mapsTo_univ _ _)
    have hφ0 : g (t₀, y₀) ≠ 0 := by simpa [hg, t₀, y₀, Fin.cons_self_tail] using h₀
    filter_upwards [ae_ne_zero_of_analytic hφa hφ0] with t ht
    have hψa : AnalyticOnNhd ℝ (fun y => g (t, y)) Set.univ :=
      hga.comp (fun y _ => analyticAt_const.prod analyticAt_id) (Set.mapsTo_univ _ _)
    exact analytic_zero_null d _ hψa ⟨y₀, ht⟩

/-- a.e. form of `analytic_zero_null`. -/
theorem ae_ne_zero_of_analytic_pi {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) {x₀ : Fin d → ℝ} (h₀ : f x₀ ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), f x ≠ 0 := by
  rw [ae_iff]; simpa using analytic_zero_null d f hf ⟨x₀, h₀⟩

end AnalyticNull

/-! ## Lemma 2 and Corollary 2 in every input dimension -/

section KrigingPi

variable {d n : ℕ}

/-- **Lemma 2 (every input dimension).** If each `x ↦ k(x_j, x)` is analytic on `ℝᵈ` and the
Gram matrix is invertible, then for Lebesgue-a.e. `x ∈ ℝᵈ` every kriging weight is nonzero. -/
theorem krigW_ae_all_ne_zero_pi (k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (xs : Fin n → Fin d → ℝ)
    (hK : IsUnit (gram k xs).det)
    (hk : ∀ j, AnalyticOnNhd ℝ (fun x => k (xs j) x) Set.univ) :
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ i, krigW k xs x i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  refine ae_ne_zero_of_analytic_pi (krigW_analytic k xs hk i) (x₀ := xs i) ?_
  rw [krigW_at_design k xs hK i]
  simp

/-- Squared-exponential kernel on `ℝᵈ` with signal variance `s` and lengthscale `l`. -/
noncomputable def seK (s l : ℝ) (c x : Fin d → ℝ) : ℝ :=
  s * Real.exp (-(∑ i, (x i - c i) ^ 2) / (2 * l ^ 2))

theorem seK_analytic (s l : ℝ) (c : Fin d → ℝ) :
    AnalyticOnNhd ℝ (fun x => seK s l c x) Set.univ := by
  intro x _
  have hp : ∀ i : Fin d, AnalyticAt ℝ (fun x : Fin d → ℝ => x i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).analyticAt _
  have h1 : AnalyticAt ℝ (fun x : Fin d → ℝ => -(∑ i, (x i - c i) ^ 2) / (2 * l ^ 2)) x := by
    have : (fun x : Fin d → ℝ => -(∑ i, (x i - c i) ^ 2) / (2 * l ^ 2)) =
        fun x => (-(1 / (2 * l ^ 2))) * ∑ i, ((x i - c i) * (x i - c i)) := by
      ext x; simp only [sq]; ring
    have h2 : AnalyticAt ℝ (fun x : Fin d → ℝ => ∑ i, (x i - c i) * (x i - c i)) x :=
      Finset.analyticAt_fun_sum _ fun i _ =>
        ((hp i).sub analyticAt_const).mul ((hp i).sub analyticAt_const)
    rw [this]
    exact analyticAt_const.mul h2
  exact analyticAt_const.mul ((analyticOnNhd_rexp _ (Set.mem_univ _)).comp h1)

/-- The squared-exponential Gram matrix of distinct points is invertible (from
`se_strictPD`), for any `s > 0` and `l ≠ 0`, in every dimension. -/
theorem seK_gram_isUnit {s l : ℝ} (hs : 0 < s) (hl : l ≠ 0) {xs : Fin n → Fin d → ℝ}
    (hx : Function.Injective xs) : IsUnit (gram (seK s l) xs).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set z : Fin n → EuclideanSpace ℝ (Fin d) := fun j => WithLp.toLp 2 (l⁻¹ • xs j)
  have hz : Function.Injective z := by
    intro a b hab
    have := congrArg (WithLp.ofLp (p := 2)) hab
    simp only [z] at this
    exact hx (smul_right_injective _ (inv_ne_zero hl) this)
  have hpos := se_strictPD hz hv
  have hq : v ⬝ᵥ (gram (seK s l) xs *ᵥ v)
      = s * ∑ i, ∑ j, v i * v j * Real.exp (-‖z i - z j‖ ^ 2 / 2) := by
    simp only [dotProduct, Matrix.mulVec, gram, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hn : ‖z i - z j‖ ^ 2 = (∑ k, (xs j k - xs i k) ^ 2) / l ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [z, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    rw [hn, seK]
    have : -((∑ k, (xs j k - xs i k) ^ 2) / l ^ 2) / 2
        = -(∑ k, (xs j k - xs i k) ^ 2) / (2 * l ^ 2) := by field_simp
    rw [this]; ring
  rw [hMv, dotProduct_zero] at hq
  have := mul_pos hs hpos
  linarith

/-- **Corollary 2 (every input dimension), weight part.** Squared-exponential kernel,
`s > 0`, `l ≠ 0`, distinct design points, `n ≥ 2`: for Lebesgue-a.e. `x ∈ ℝᵈ`, `x` is off the
design and at least two kriging weights are nonzero. No hypothesis on the Gram matrix. -/
theorem seK_two_weights {s l : ℝ} (hs : 0 < s) (hl : l ≠ 0) {xs : Fin n → Fin d → ℝ}
    (hx : Function.Injective xs) (hn : 2 ≤ n) :
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), x ∉ Set.range xs ∧
      ∃ i j, i ≠ j ∧ krigW (seK s l) xs x i ≠ 0 ∧ krigW (seK s l) xs x j ≠ 0 := by
  have hw := krigW_ae_all_ne_zero_pi (seK s l) xs (seK_gram_isUnit hs hl hx)
    (fun j => seK_analytic s l (xs j))
  have hd : Nonempty (Fin d) := by
    by_contra hd
    rw [not_nonempty_iff] at hd
    have := hx (Subsingleton.elim (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩))
    simp [Fin.ext_iff] at this
  have hr : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), x ∉ Set.range xs := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
    rw [volume_pi]
    exact (Set.finite_range xs).measure_zero _
  filter_upwards [hw, hr] with x hx hxr
  refine ⟨hxr, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, hx _, hx _⟩
  simp [Fin.ext_iff]

end KrigingPi

end CompositeExt

#print axioms CompositeExt.indep_gps_iff_gaussian
#print axioms CompositeExt.indep_gps_iff_rv
#print axioms CompositeExt.se_strictPD
#print axioms CompositeExt.analytic_zero_null
#print axioms CompositeExt.krigW_ae_all_ne_zero_pi
#print axioms CompositeExt.seK_two_weights
