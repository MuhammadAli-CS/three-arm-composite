/-
Theorem 3 of note/vector/vector_theory.tex, the limits: near a measured point the gain of a smooth
rule and Composite's remaining error are both of order `τ²`, `τ` the distance.
First some tools: errors of conditional means are continuous in mean square, and a dominated
convergence statement with a polynomial bound in Gaussian variables.
-/
import Leanproj.Vector8

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace VectorH

/-! ## Mean-square tools -/

section tools

variable {Ω : Type*} {𝓕 𝓗 m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} {l : Filter ι}

lemma cauchy_schwarz {A B : Ω → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    (∫ ω, A ω * B ω ∂μ) ^ 2 ≤ (∫ ω, A ω ^ 2 ∂μ) * ∫ ω, B ω ^ 2 ∂μ := by
  have key : ∀ {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ),
      inner ℝ (hX.toLp X) (hY.toLp Y) = ∫ ω, X ω * Y ω ∂μ := by
    intro X Y hX hY
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω h1 h2
    rw [h1, h2]; simp [mul_comm]
  have h := real_inner_mul_inner_self_le (hA.toLp A) (hB.toLp B)
  rw [key hA hB, key hA hA, key hB hB] at h
  simpa only [pow_two] using h

lemma sq_add_tendsto {A : Ω → ℝ} {B : ι → Ω → ℝ} (hA : MemLp A 2 μ)
    (hB : ∀ᶠ i in l, MemLp (B i) 2 μ) (h : Tendsto (fun i => ∫ ω, B i ω ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, (A ω + B i ω) ^ 2 ∂μ) l (𝓝 (∫ ω, A ω ^ 2 ∂μ)) := by
  have h1 : Tendsto (fun i => ∫ ω, A ω * B i ω ∂μ) l (𝓝 0) := by
    have h2 : Tendsto (fun i => √((∫ ω, A ω ^ 2 ∂μ) * ∫ ω, B i ω ^ 2 ∂μ)) l (𝓝 0) := by
      have := (h.const_mul (∫ ω, A ω ^ 2 ∂μ)).sqrt
      simpa using this
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hB] with i hi
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (cauchy_schwarz hA hi)
  have h3 := ((h1.const_mul 2).const_add (∫ ω, A ω ^ 2 ∂μ)).add h
  simp only [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hB] with i hi
  have i1 := hA.integrable_sq
  have i2 := hi.integrable_sq
  have i3 : Integrable (fun ω => A ω * B i ω) μ := hA.integrable_mul hi
  have e : ∀ ω, (A ω + B i ω) ^ 2 = (A ω ^ 2 + 2 * (A ω * B i ω)) + B i ω ^ 2 := fun ω => by ring
  have i4 : Integrable (fun ω => A ω ^ 2 + 2 * (A ω * B i ω)) μ := i1.add (i3.const_mul 2)
  simp_rw [e]
  rw [integral_add i4 i2, integral_add i1 (i3.const_mul 2), integral_const_mul]

/-- Mean squared error of the conditional mean given `𝓖`. -/
noncomputable def err (μ : Measure Ω) (𝓖 : MeasurableSpace Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - (μ[X | 𝓖]) ω) ^ 2 ∂μ

/-- Removing a conditional mean does not increase the mean square. -/
lemma err_le (hG : 𝓗 ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 μ) : err μ 𝓗 X ≤ ∫ ω, X ω ^ 2 ∂μ := by
  have h := Quantify.pyth (μ := μ) hG hX (memLp_const (0 : ℝ)) stronglyMeasurable_const
  simp only [sub_zero] at h
  have h2 : 0 ≤ ∫ ω, (0 - (μ[X | 𝓗]) ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  rw [h, err]; linarith

lemma err_tendsto (hG : 𝓗 ≤ m₀) {X : ι → Ω → ℝ} {X0 : Ω → ℝ} (h0 : MemLp X0 2 μ)
    (hX : ∀ᶠ i in l, MemLp (X i) 2 μ)
    (h : Tendsto (fun i => ∫ ω, (X i ω - X0 ω) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => err μ 𝓗 (X i)) l (𝓝 (err μ 𝓗 X0)) := by
  have hA : MemLp (fun ω => X0 ω - (μ[X0 | 𝓗]) ω) 2 μ := h0.sub (Quantify.memLp_ce h0 𝓗)
  have hD : ∀ᶠ i in l, MemLp (X i - X0) 2 μ := by
    filter_upwards [hX] with i hi using hi.sub h0
  have hB : ∀ᶠ i in l, MemLp (fun ω => (X i - X0) ω - (μ[X i - X0 | 𝓗]) ω) 2 μ := by
    filter_upwards [hD] with i hi using hi.sub (Quantify.memLp_ce hi 𝓗)
  have hz : Tendsto (fun i => ∫ ω, ((X i - X0) ω - (μ[X i - X0 | 𝓗]) ω) ^ 2 ∂μ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun i => integral_nonneg fun ω => sq_nonneg _) ?_
    filter_upwards [hD] with i hi using err_le hG hi
  refine (sq_add_tendsto hA hB hz).congr' ?_
  filter_upwards [hX] with i hi
  refine integral_congr_ae ?_
  filter_upwards [condExp_sub (hi.integrable one_le_two) (h0.integrable one_le_two) 𝓗] with ω hω
  simp only [Pi.sub_apply] at hω ⊢
  rw [hω]; ring

/-- Adding a term with conditional mean zero and a known term, and scaling. -/
lemma ce_affine (hG : 𝓗 ≤ m₀) {U Z X f : Ω → ℝ} {c : ℝ} (hf : f = fun ω => U ω + Z ω + c * X ω)
    (hU : MemLp U 2 μ) (hUm : StronglyMeasurable[𝓗] U) (hZ : MemLp Z 2 μ)
    (hZ0 : μ[Z | 𝓗] =ᵐ[μ] 0) (hX : MemLp X 2 μ) :
    μ[f | 𝓗] =ᵐ[μ] fun ω => U ω + c * (μ[X | 𝓗]) ω := by
  have iU := hU.integrable one_le_two
  have iZ := hZ.integrable one_le_two
  have iX := hX.integrable one_le_two
  have e : f = (U + Z) + c • X := by rw [hf]; rfl
  rw [e]
  filter_upwards [condExp_add (iU.add iZ) (iX.smul c) 𝓗, condExp_add iU iZ 𝓗,
    condExp_smul (μ := μ) c X 𝓗, hZ0] with ω h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, Pi.add_apply, h4, condExp_of_stronglyMeasurable hG hUm iU]
  simp

lemma gain_affine (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {U Z X f : Ω → ℝ} {c : ℝ}
    (hf : f = fun ω => U ω + Z ω + c * X ω) (hU : MemLp U 2 μ) (hUm : StronglyMeasurable[𝓕] U)
    (hZ : MemLp Z 2 μ) (hZ0 : μ[Z | 𝓗] =ᵐ[μ] 0) (hX : MemLp X 2 μ) :
    Quantify.gain μ 𝓕 𝓗 f = c ^ 2 * Quantify.gain μ 𝓕 𝓗 X := by
  have hfL : MemLp f 2 μ := by rw [hf]; exact (hU.add hZ).add (hX.const_mul c)
  have hZF : μ[Z | 𝓕] =ᵐ[μ] 0 := by
    refine (condExp_condExp_of_le hFH hH).symm.trans ((condExp_congr_ae hZ0).trans ?_)
    rw [condExp_zero]
  rw [Quantify.gain_eq hFH hH hfL, Quantify.gain_eq hFH hH hX, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ce_affine (hFH.trans hH) hf hU hUm hZ hZF hX,
    ce_affine hH hf hU (hUm.mono hFH) hZ hZ0 hX] with ω h1 h2
  rw [h1, h2]; ring

lemma err_affine (hH : 𝓗 ≤ m₀) {U X f : Ω → ℝ} {c : ℝ} (hf : f = fun ω => U ω + c * X ω)
    (hU : MemLp U 2 μ) (hUm : StronglyMeasurable[𝓗] U) (hX : MemLp X 2 μ) :
    err μ 𝓗 f = c ^ 2 * err μ 𝓗 X := by
  have hf' : f = fun ω => U ω + (0 : Ω → ℝ) ω + c * X ω := by rw [hf]; simp
  have hz : MemLp (0 : Ω → ℝ) 2 μ := MemLp.zero
  rw [err, err, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ce_affine hH hf' hU hUm hz (by rw [condExp_zero]) hX] with ω h1
  rw [h1, hf]; ring

/-- Dominated convergence in mean square. -/
lemma l2_dom {X : ℝ → Ω → ℝ} {X0 W : Ω → ℝ} (hm : ∀ τ, Measurable (X τ)) (hWm : Measurable W)
    (hW : Integrable (fun ω => W ω ^ 2) μ) (hb : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ ω, |X τ ω| ≤ W ω)
    (hl : ∀ ω, Tendsto (fun τ => X τ ω) (𝓝[>] 0) (𝓝 (X0 ω))) :
    (∀ᶠ τ in 𝓝[>] (0 : ℝ), MemLp (X τ) 2 μ) ∧ MemLp X0 2 μ ∧
      Tendsto (fun τ => ∫ ω, (X τ ω - X0 ω) ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hWL : MemLp W 2 μ := (memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).2 hW
  have h0m : Measurable X0 := measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ)) hm
    (tendsto_pi_nhds.2 hl)
  have h0b : ∀ ω, |X0 ω| ≤ W ω := fun ω =>
    le_of_tendsto (hl ω).abs (hb.mono fun τ h => h ω)
  refine ⟨hb.mono fun τ h => hWL.mono' (hm τ).aestronglyMeasurable (ae_of_all _ h),
    hWL.mono' h0m.aestronglyMeasurable (ae_of_all _ h0b), ?_⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun τ ω => (X τ ω - X0 ω) ^ 2) (f := fun _ => 0) (fun ω => 4 * W ω ^ 2)
    (Eventually.of_forall fun τ => (((hm τ).sub h0m).pow_const 2).aestronglyMeasurable)
    (hb.mono fun τ h => ae_of_all _ fun ω => ?_) (hW.const_mul 4) (ae_of_all _ fun ω => ?_)
  · simpa using h
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := abs_le.1 (h ω)
    have h2 := abs_le.1 (h0b ω)
    nlinarith
  · have := ((hl ω).sub_const (X0 ω)).pow 2
    simpa using this

end tools

/-! ## Polynomial envelopes -/

section envelope
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁]
  [BorelSpace E₁] [CompleteSpace E₁] [SecondCountableTopology E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] [CompleteSpace E₂] [SecondCountableTopology E₂]

/-- `1 + ‖z‖ + ‖ω‖`. -/
def ev (p : E₁ × E₂) : ℝ := 1 + ‖p.1‖ + ‖p.2‖

lemma one_le_ev (p : E₁ × E₂) : 1 ≤ ev p := by
  unfold ev; linarith [norm_nonneg p.1, norm_nonneg p.2]

lemma measurable_ev : Measurable (ev : E₁ × E₂ → ℝ) := by
  unfold ev; fun_prop

lemma integrable_ev (ρ : Measure E₁) (ν : Measure E₂) [IsGaussian ρ] [IsGaussian ν] (q : ℕ) :
    Integrable (fun p => ev p ^ q) (ρ.prod ν) := by
  have h1 : MemLp (fun p : E₁ × E₂ => ‖p.1‖) q (ρ.prod ν) :=
    ((IsGaussian.memLp_id ρ q (by simp)).norm).comp_fst ν
  have h2 : MemLp (fun p : E₁ × E₂ => ‖p.2‖) q (ρ.prod ν) :=
    ((IsGaussian.memLp_id ν q (by simp)).norm).comp_snd ρ
  have h : MemLp (ev : E₁ × E₂ → ℝ) q (ρ.prod ν) := ((memLp_const (1 : ℝ)).add h1).add h2
  refine h.integrable_norm_pow'.congr (ae_of_all _ fun p => ?_)
  simp only [Real.norm_of_nonneg (zero_le_one.trans (one_le_ev p))]

end envelope

/-! ## Taylor's formula along a segment -/

section taylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}

lemma line_deriv (y v : E) (t : ℝ) : HasDerivAt (fun t : ℝ => y + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add y

lemma clm_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {l : Filter ι}
    {L : ι → E →L[ℝ] F} {L0 : E →L[ℝ] F} {v : ι → E} {v0 : E} (hL : Tendsto L l (𝓝 L0))
    (hv : Tendsto v l (𝓝 v0)) : Tendsto (fun i => L i (v i)) l (𝓝 (L0 v0)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto (L0, v0)).comp
    (hL.prodMk_nhds hv)

lemma taylor_one (hg : ContDiff ℝ 1 g) (y v : E) :
    ∃ t ∈ Ioo (0 : ℝ) 1, g (y + v) - g y = fderiv ℝ g (y + t • v) v := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (y + t • v)) (fderiv ℝ g (y + t • v) v) t :=
    fun t => ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (line_deriv y v t)
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => g (y + t • v))
    (fun t => fderiv ℝ g (y + t • v) v) zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
  exact ⟨t, ht, by rw [h]; simp⟩

lemma taylor_two (hg : ContDiff ℝ 2 g) (y v : E) :
    ∃ t ∈ Ioo (0 : ℝ) 1, g (y + v) - g y - fderiv ℝ g y v
      = 2⁻¹ * fderiv ℝ (fderiv ℝ g) (y + t • v) v v := by
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (y + t • v)) (fderiv ℝ g (y + t • v) v) t :=
    fun t => ((hg.differentiable two_ne_zero _).hasFDerivAt).comp_hasDerivAt t (line_deriv y v t)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ g (y + t • v) v)
      (fderiv ℝ (fderiv ℝ g) (y + t • v) v v) t := fun t => by
    have h := ((hg1.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (line_deriv y v t)
    exact h.clm_apply (hasDerivAt_const t v) |>.congr_deriv (by simp)
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (y + t • v) - t * fderiv ℝ g y v)
      (fderiv ℝ g (y + t • v) v - fderiv ℝ g y v) t := fun t => by
    have h := (hd t).sub ((hasDerivAt_id t).mul_const (fderiv ℝ g y v))
    rw [one_mul] at h
    exact h
  have hS : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨c, hc, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t : ℝ => g (y + t • v) - t * fderiv ℝ g y v) _ zero_lt_one
    (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => hF t)
    (fun t : ℝ => t ^ 2) (fun t => 2 * t)
    (fun t _ => (hS t).continuousAt.continuousWithinAt) (fun t _ => hS t)
  obtain ⟨d, hd', h'⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => fderiv ℝ g (y + t • v) v) _ hc.1
    (fun t _ => (hd2 t).continuousAt.continuousWithinAt) fun t _ => hd2 t
  refine ⟨d, ⟨hd'.1, hd'.2.trans hc.2⟩, ?_⟩
  have hc0 : c ≠ 0 := hc.1.ne'
  simp only [zero_smul, add_zero, one_smul, sub_zero] at h h'
  rw [h']
  field_simp
  linarith

end taylor

/-! ## Theorem 3, limits -/

section limits

variable {m r k : ℕ}

/-- The scores `g(h(xᵢ))`. -/
def scr (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r)) :
    Fin (k + 1) → ℝ := fun l => g (q.1 l)

/-- Conditional mean of the slope given the data. -/
noncomputable def bz (b : EuclideanSpace ℝ (Fin m))
    (D : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  b + ∑ i, D i (z i)

/-- `(h(x) - h(x₁)) / τ` given the data: conditional mean plus normal remainder. -/
noncomputable def slope (b : EuclideanSpace ℝ (Fin m))
    (D : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (S : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin m) := bz b D q.1 + S q.2

lemma continuous_bz (b : EuclideanSpace ℝ (Fin m))
    (D : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Continuous (bz b D) := by unfold bz; fun_prop

lemma continuous_slope (b : EuclideanSpace ℝ (Fin m))
    (D : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (S : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Continuous (slope b D S) := by
  unfold slope; exact ((continuous_bz b D).comp continuous_fst).add (S.continuous.comp continuous_snd)

lemma slope_le (b : EuclideanSpace ℝ (Fin m))
    (D : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (S : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r)) :
    ‖slope b D S q‖ ≤ (‖b‖ + ∑ i, ‖D i‖ + ‖S‖) * ev q := by
  have h1 : ‖∑ i, D i (q.1 i)‖ ≤ (∑ i, ‖D i‖) * ‖q.1‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact ((D i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm q.1 i) (norm_nonneg _))
  have h2 := S.le_opNorm q.2
  have h3 : ‖slope b D S q‖ ≤ ‖b‖ + ‖∑ i, D i (q.1 i)‖ + ‖S q.2‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have h4 : 0 ≤ ∑ i, ‖D i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have n1 := norm_nonneg q.1
  have n2 := norm_nonneg q.2
  have n3 := norm_nonneg b
  have n4 := norm_nonneg S
  have := mul_nonneg n3 n1; have := mul_nonneg n3 n2; have := mul_nonneg h4 n2
  have := mul_nonneg n4 n1
  unfold ev
  nlinarith

variable {b : ℝ → EuclideanSpace ℝ (Fin m)} {b0 : EuclideanSpace ℝ (Fin m)}
  {D : ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {D0 : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {S : ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {S0 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)}

lemma slope_tendsto (hb : Tendsto b (𝓝[>] 0) (𝓝 b0))
    (hD : ∀ i, Tendsto (fun τ => D τ i) (𝓝[>] 0) (𝓝 (D0 i)))
    (hS : Tendsto S (𝓝[>] 0) (𝓝 S0))
    (q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r)) :
    Tendsto (fun τ => slope (b τ) (D τ) (S τ) q) (𝓝[>] 0) (𝓝 (slope b0 D0 S0 q)) := by
  unfold slope bz
  exact (hb.add (tendsto_finsetSum _ fun i _ => clm_tendsto (hD i) tendsto_const_nhds)).add
    (clm_tendsto hS tendsto_const_nhds)

lemma slope_bound (hb : Tendsto b (𝓝[>] 0) (𝓝 b0))
    (hD : ∀ i, Tendsto (fun τ => D τ i) (𝓝[>] 0) (𝓝 (D0 i)))
    (hS : Tendsto S (𝓝[>] 0) (𝓝 S0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q, ‖slope (b τ) (D τ) (S τ) q‖ ≤ K * ev q := by
  refine ⟨‖b0‖ + ∑ i, ‖D0 i‖ + ‖S0‖ + 1, by positivity, ?_⟩
  have h := ((hb.norm).add (tendsto_finsetSum Finset.univ fun i _ => (hD i).norm)).add hS.norm
  filter_upwards [h.eventually_lt_const (lt_add_one _)] with τ hτ q
  exact (slope_le _ _ _ q).trans
    (mul_le_mul_of_nonneg_right hτ.le (zero_le_one.trans (one_le_ev q)))

variable {g : EuclideanSpace ℝ (Fin m) → ℝ}

/-- The value at distance `τ`. -/
noncomputable def fnear (g : EuclideanSpace ℝ (Fin m) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin m))
    (D : ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (S : ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m)) (τ : ℝ)
    (q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r)) : ℝ :=
  g (q.1 0 + τ • slope (b τ) (D τ) (S τ) q)

/-- `∇g(h(x₁)) · E[slope | H]`. -/
noncomputable def Bg (g : EuclideanSpace ℝ (Fin m) → ℝ) (b0 : EuclideanSpace ℝ (Fin m))
    (D0 : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) : ℝ := fderiv ℝ g (z 0) (bz b0 D0 z)

/-- **Theorem 3, limits.** `g` is `C¹` with gradient of polynomial growth, the data are normal. -/
theorem smooth_rates (ρ : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) [IsGaussian ρ]
    (hg : ContDiff ℝ 1 g) {G : ℝ} {n : ℕ} (hG : ∀ y, ‖fderiv ℝ g y‖ ≤ G * (1 + ‖y‖) ^ n)
    (hb : Tendsto b (𝓝[>] 0) (𝓝 b0))
    (hD : ∀ i, Tendsto (fun τ => D τ i) (𝓝[>] 0) (𝓝 (D0 i)))
    (hS : Tendsto S (𝓝[>] 0) (𝓝 S0)) :
    MemLp (fun q : _ × EuclideanSpace ℝ (Fin r) => Bg g b0 D0 q.1) 2
      (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin r)))) ∧
    Tendsto (fun τ => (τ ^ 2)⁻¹ * Quantify.gain (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin r))))
        (MeasurableSpace.comap (scr g) inferInstance) (MeasurableSpace.comap Prod.fst inferInstance)
        (fnear g b D S τ)) (𝓝[>] 0)
      (𝓝 (err (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin r))))
        (MeasurableSpace.comap (scr g) inferInstance) fun q => Bg g b0 D0 q.1)) ∧
    Tendsto (fun τ => (τ ^ 2)⁻¹ * err (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin r))))
        (MeasurableSpace.comap Prod.fst inferInstance) (fnear g b D S τ)) (𝓝[>] 0)
      (𝓝 (∫ z, ‖(fderiv ℝ g (z 0)).comp S0‖ ^ 2 ∂ρ)) := by
  set ν := stdGaussian (EuclideanSpace ℝ (Fin r)) with hν
  set μ := ρ.prod ν with hμ
  have hgc : Continuous g := hg.continuous
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hG0 : 0 ≤ G := by
    have := (norm_nonneg _).trans (hG 0)
    simpa using this
  obtain ⟨K, hK, hKb⟩ := slope_bound hb hD hS
  let R : ℝ → (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r) → ℝ :=
    fun τ q => τ⁻¹ * (fnear g b D S τ q - g (q.1 0))
  let R0 : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r) → ℝ :=
    fun q => fderiv ℝ g (q.1 0) (slope b0 D0 S0 q)
  have hfc : ∀ τ, Continuous (fnear g b D S τ) := fun τ => by
    have := continuous_slope (b τ) (D τ) (S τ)
    unfold fnear; fun_prop
  have hgz : Continuous fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin r) => g (q.1 0) := by fun_prop
  have hRm : ∀ τ, Measurable (R τ) := fun τ =>
    (continuous_const.mul ((hfc τ).sub hgz)).measurable
  -- mean value theorem
  have hmv : ∀ τ : ℝ, 0 < τ → ∀ q, ∃ t ∈ Ioo (0 : ℝ) 1, R τ q
      = fderiv ℝ g (q.1 0 + t • (τ • slope (b τ) (D τ) (S τ) q)) (slope (b τ) (D τ) (S τ) q) := by
    intro τ hτ q
    obtain ⟨t, ht, h⟩ := taylor_one hg (q.1 0) (τ • slope (b τ) (D τ) (S τ) q)
    refine ⟨t, ht, ?_⟩
    simp only [R, fnear, h, map_smul, smul_eq_mul]
    rw [inv_mul_cancel_left₀ hτ.ne']
  let W : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r) → ℝ :=
    fun q => G * (2 + K) ^ n * K * ev q ^ (n + 1)
  have hle1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ using hτ.2.le
  have hdom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q, |R τ q| ≤ W q := by
    filter_upwards [hKb, hle1, self_mem_nhdsWithin] with τ h1 h2 h3 q
    have h3' : (0 : ℝ) < τ := h3
    obtain ⟨t, ht, h⟩ := hmv τ h3' q
    have hE := one_le_ev q
    have hE0 : 0 ≤ ev q := zero_le_one.trans hE
    set v := slope (b τ) (D τ) (S τ) q
    have hv : ‖v‖ ≤ K * ev q := h1 q
    have hy : ‖q.1 0‖ ≤ ev q := by
      have := norm_le_pi_norm q.1 0
      unfold ev; linarith [norm_nonneg q.2]
    have hx : 1 + ‖q.1 0 + t • (τ • v)‖ ≤ (2 + K) * ev q := by
      have h5 : ‖t • (τ • v)‖ ≤ ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg h3'.le]
        have h6 : t * τ ≤ 1 := by nlinarith [ht.1, ht.2]
        calc t * (τ * ‖v‖) = (t * τ) * ‖v‖ := by ring
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
      linarith [norm_add_le (q.1 0) (t • (τ • v))]
    rw [h, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ g (q.1 0 + t • (τ • v)) v‖
        ≤ ‖fderiv ℝ g (q.1 0 + t • (τ • v))‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (G * ((2 + K) * ev q) ^ n) * (K * ev q) := by
          refine mul_le_mul ((hG _).trans ?_) hv (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx n) hG0
      _ = W q := by simp only [W]; rw [mul_pow, pow_succ]; ring
  have hWi : Integrable (fun q => W q ^ 2) μ := by
    refine ((integrable_ev ρ ν ((n + 1) * 2)).const_mul ((G * (2 + K) ^ n * K) ^ 2)).congr
      (ae_of_all _ fun q => ?_)
    simp only [W]; rw [pow_mul, ← mul_pow]
  have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : ∀ q, Tendsto (fun τ => R τ q) (𝓝[>] 0) (𝓝 (R0 q)) := by
    intro q
    have hs := slope_tendsto hb hD hS q
    classical
    choose! t ht h using fun (τ : ℝ) (hτ : 0 < τ) => hmv τ hτ q
    have hsmall : Tendsto (fun τ => t τ • (τ • slope (b τ) (D τ) (S τ) q)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun τ => τ * ‖slope (b τ) (D τ) (S τ) q‖) (𝓝[>] 0) (𝓝 0) := by
        simpa using hid.mul hs.norm
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ' : (0 : ℝ) < τ := hτ
      have h2 := ht τ hτ'
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h2.1.le, Real.norm_of_nonneg hτ'.le]
      exact mul_le_of_le_one_left (by positivity) h2.2.le
    have hy : Tendsto (fun τ => q.1 0 + t τ • (τ • slope (b τ) (D τ) (S τ) q)) (𝓝[>] 0)
        (𝓝 (q.1 0)) := by simpa using hsmall.const_add (q.1 0)
    refine (clm_tendsto ((hg'.tendsto (q.1 0)).comp hy) hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (h τ hτ).symm
  obtain ⟨hRL, hR0L, hconv⟩ := l2_dom (μ := μ) hRm
    (measurable_const.mul (measurable_ev.pow_const _)) hWi hdom hlim
  -- the score at the measured point
  have hle : MeasurableSpace.comap (Prod.fst : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin r) → _) inferInstance ≤ (inferInstance : MeasurableSpace
      ((Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r))) := measurable_fst.comap_le
  have hFH : MeasurableSpace.comap (scr (k := k) (r := r) g) inferInstance
      ≤ MeasurableSpace.comap Prod.fst inferInstance := by
    have : scr (k := k) (r := r) g = (fun z l => g (z l)) ∘ Prod.fst := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.2 fun l => hgc.measurable.comp (measurable_pi_apply l)).comap_le
  have hUF : StronglyMeasurable[MeasurableSpace.comap (scr (k := k) (r := r) g) inferInstance]
      (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r) =>
        g (q.1 0)) := by
    have h1 : Measurable fun F : Fin (k + 1) → ℝ => F 0 := measurable_pi_apply 0
    exact (h1.comp (comap_measurable (scr (k := k) (r := r) g))).stronglyMeasurable
  have hUL : MemLp (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin r) => g (q.1 0)) 2 μ := by
    have h1 : Integrable (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin r) => ((|g 0| + G * 2 ^ n) * ev q ^ (n + 1)) ^ 2) μ := by
      refine ((integrable_ev ρ ν ((n + 1) * 2)).const_mul ((|g 0| + G * 2 ^ n) ^ 2)).congr
        (ae_of_all _ fun q => ?_)
      simp only; rw [pow_mul, ← mul_pow]
    refine MemLp.mono' ((memLp_two_iff_integrable_sq (measurable_const.mul
      (measurable_ev.pow_const _)).aestronglyMeasurable).2 h1) hgz.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    obtain ⟨t, ht, h⟩ := taylor_one hg 0 (q.1 0)
    have hE := one_le_ev q
    have hy : ‖q.1 0‖ ≤ ev q := by
      have := norm_le_pi_norm q.1 0
      unfold ev; linarith [norm_nonneg q.2]
    have h2 : ‖t • q.1 0‖ ≤ ‖q.1 0‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have h3 : |g (q.1 0) - g 0| ≤ (G * (2 * ev q) ^ n) * ev q := by
      rw [zero_add, zero_add] at h
      rw [h, ← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((hG _).trans ?_) hy (norm_nonneg _) (by positivity))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) hG0
    have h4 : |g (q.1 0)| ≤ |g 0| + |g (q.1 0) - g 0| := by
      have := abs_add_le (g 0) (g (q.1 0) - g 0); simpa using this
    have h5 : |g 0| ≤ |g 0| * ev q ^ (n + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hE)
    rw [Real.norm_eq_abs]
    calc |g (q.1 0)| ≤ |g 0| * ev q ^ (n + 1) + (G * (2 * ev q) ^ n) * ev q := by linarith
      _ = (|g 0| + G * 2 ^ n) * ev q ^ (n + 1) := by rw [mul_pow 2 (ev q)]; ring
  have hdecomp : ∀ τ : ℝ, 0 < τ → fnear g b D S τ = fun q => g (q.1 0) + τ * R τ q := by
    intro τ hτ; funext q
    simp only [R]; rw [mul_inv_cancel_left₀ hτ.ne']; ring
  -- conditional mean of the limit
  have hBc : Continuous (Bg g b0 D0) := by
    have := continuous_bz b0 D0
    unfold Bg; fun_prop
  have hR0c : Continuous R0 := by
    have := continuous_slope b0 D0 S0
    simp only [R0]; fun_prop
  have iL : ∀ L : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ, Integrable (fun w => L w) ν := fun L =>
    L.integrable_comp (IsGaussian.integrable_id (μ := ν))
  have hR0e : ∀ z w, R0 (z, w) = Bg g b0 D0 z + ((fderiv ℝ g (z 0)).comp S0) w := fun z w => by
    simp [R0, slope, Bg]
  have hCH : (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r) =>
      Bg g b0 D0 q.1) =ᵐ[μ] μ[R0 | MeasurableSpace.comap Prod.fst inferInstance] := by
    refine EventuallyEq.trans (ae_of_all _ fun q => ?_)
      (condExp_fst hR0c.measurable (hR0L.integrable one_le_two))
    simp only [hR0e]
    rw [integral_add (integrable_const _) (iL _), integral_strongDual_stdGaussian]
    simp
  have hBL : MemLp (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin r) => Bg g b0 D0 q.1) 2 μ :=
    (memLp_congr_ae hCH).2 (Quantify.memLp_ce hR0L _)
  have eF := err_tendsto (hFH.trans hle) hR0L hRL hconv
  have eH := err_tendsto hle hR0L hRL hconv
  have hH0 : err μ (MeasurableSpace.comap Prod.fst inferInstance) R0
      = ∫ z, ‖(fderiv ℝ g (z 0)).comp S0‖ ^ 2 ∂ρ := by
    have h1 : err μ (MeasurableSpace.comap Prod.fst inferInstance) R0
        = ∫ q, (R0 q - Bg g b0 D0 q.1) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hCH] with q hq
      rw [← hq]
    have hi : Integrable (fun q => (R0 q - Bg g b0 D0 q.1) ^ 2) μ := (hR0L.sub hBL).integrable_sq
    rw [h1, integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hR0e, add_sub_cancel_left]
    have h2 := variance_dual_stdGaussian ((fderiv ℝ g (z 0)).comp S0)
    rw [variance_eq_integral (by fun_prop)] at h2
    rw [← h2]
    simp only [integral_strongDual_stdGaussian, sub_zero]; rfl
  refine ⟨hBL, ?_, ?_⟩
  · have h1 := eF.sub eH
    have h2 : err μ (MeasurableSpace.comap (scr (k := k) (r := r) g) inferInstance) R0
        - err μ (MeasurableSpace.comap Prod.fst inferInstance) R0
        = err μ (MeasurableSpace.comap (scr (k := k) (r := r) g) inferInstance)
          fun q => Bg g b0 D0 q.1 := by
      have h3 := Quantify.gain_eq (μ := μ) hFH hle hR0L
      have h4 : μ[R0 | MeasurableSpace.comap (scr (k := k) (r := r) g) inferInstance] =ᵐ[μ]
          μ[fun q => Bg g b0 D0 q.1 | MeasurableSpace.comap (scr (k := k) (r := r) g)
            inferInstance] :=
        (condExp_condExp_of_le hFH hle).symm.trans (condExp_congr_ae hCH.symm)
      refine (show _ = Quantify.gain μ _ _ R0 from rfl).trans (h3.trans ?_)
      refine integral_congr_ae ?_
      filter_upwards [h4, hCH] with q h5 h6
      rw [h5, ← h6]; ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hRL, self_mem_nhdsWithin] with τ h3 hτ
    have hτ' : (0 : ℝ) < τ := hτ
    have h5 : fnear g b D S τ = fun q => g (q.1 0)
        + (0 : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r) → ℝ) q
        + τ * R τ q := by rw [hdecomp τ hτ']; simp
    rw [gain_affine hFH hle h5 hUL hUF MemLp.zero (by rw [condExp_zero]) h3,
      inv_mul_cancel_left₀ (by positivity)]
    rfl
  · rw [← hH0]
    refine eH.congr' ?_
    filter_upwards [hRL, self_mem_nhdsWithin] with τ h3 hτ
    have hτ' : (0 : ℝ) < τ := hτ
    rw [err_affine hle (hdecomp τ hτ') hUL (hUF.mono hFH) h3, inv_mul_cancel_left₀ (by positivity)]

end limits

end VectorH
#print axioms VectorH.smooth_rates
#print axioms VectorH.taylor_two
