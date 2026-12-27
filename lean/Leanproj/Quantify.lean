/-
Lean check of `note/quantify_v3.tex` ("How much does observing h help?"), probabilistic part.
`𝓗` is the σ-algebra of the intermediate data `H`, `𝓕 ≤ 𝓗` the σ-algebra of the scores `F`.
-/
import Leanproj.QImports

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Quantify

variable {Ω : Type*} {𝓕 𝓗 m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ## Orthogonality and the average gain -/

lemma memLp_ce {f : Ω → ℝ} (hf : MemLp f 2 μ) (𝓖 : MeasurableSpace Ω) : MemLp (μ[f | 𝓖]) 2 μ :=
  hf.condExp one_le_two

/-- `f - E[f|𝓗]` is orthogonal to every square-integrable `𝓗`-measurable `U`. -/
lemma orth (hH : 𝓗 ≤ m₀) {f U : Ω → ℝ} (hf : MemLp f 2 μ) (hU : MemLp U 2 μ)
    (hUm : StronglyMeasurable[𝓗] U) : ∫ ω, (f ω - (μ[f | 𝓗]) ω) * U ω ∂μ = 0 := by
  have hfi : Integrable f μ := hf.integrable one_le_two
  have i1 : Integrable (f * U) μ := hf.integrable_mul hU
  have i2 : Integrable (μ[f | 𝓗] * U) μ := (memLp_ce hf 𝓗).integrable_mul hU
  have h1 : ∫ ω, (f * U) ω ∂μ = ∫ ω, (μ[f | 𝓗] * U) ω ∂μ := by
    rw [← integral_condExp hH]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hUm i1 hfi)
  calc ∫ ω, (f ω - (μ[f | 𝓗]) ω) * U ω ∂μ
      = ∫ ω, ((f * U) ω - (μ[f | 𝓗] * U) ω) ∂μ := by
        congr 1; ext ω; simp only [Pi.mul_apply]; ring
    _ = 0 := by rw [integral_sub i1 i2, h1, sub_self]

/-- Pythagoras: the squared error of any `𝓗`-predictor is irreducible error plus its distance to
the posterior mean. -/
lemma pyth (hH : 𝓗 ≤ m₀) {f U : Ω → ℝ} (hf : MemLp f 2 μ) (hU : MemLp U 2 μ)
    (hUm : StronglyMeasurable[𝓗] U) :
    ∫ ω, (f ω - U ω) ^ 2 ∂μ
      = ∫ ω, (f ω - (μ[f | 𝓗]) ω) ^ 2 ∂μ + ∫ ω, (U ω - (μ[f | 𝓗]) ω) ^ 2 ∂μ := by
  have hM := memLp_ce hf 𝓗
  have i1 := (hf.sub hM).integrable_sq
  have i2 := (hU.sub hM).integrable_sq
  have hW : MemLp (μ[f | 𝓗] - U) 2 μ := hM.sub hU
  have i3 : Integrable ((f - μ[f | 𝓗]) * (μ[f | 𝓗] - U)) μ := (hf.sub hM).integrable_mul hW
  have h0 := orth hH hf hW (stronglyMeasurable_condExp.sub hUm)
  simp only [Pi.sub_apply] at i1 i2
  have e : ∀ ω, (f ω - U ω) ^ 2 = ((f ω - (μ[f | 𝓗]) ω) ^ 2 + (U ω - (μ[f | 𝓗]) ω) ^ 2)
      + 2 * ((f - μ[f | 𝓗]) * (μ[f | 𝓗] - U)) ω := by
    intro ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring
  simp_rw [e]
  have i12 : Integrable (fun ω => (f ω - (μ[f | 𝓗]) ω) ^ 2 + (U ω - (μ[f | 𝓗]) ω) ^ 2) μ :=
    i1.add i2
  rw [integral_add i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul]
  have : ∫ ω, ((f - μ[f | 𝓗]) * (μ[f | 𝓗] - U)) ω ∂μ = 0 := by
    simpa only [Pi.mul_apply, Pi.sub_apply] using h0
  rw [this]; ring

/-- The gain `Δ`: drop in expected squared error from predicting with `H` instead of `F`. -/
noncomputable def gain (μ : Measure Ω) (𝓕 𝓗 : MeasurableSpace Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, (f ω - (μ[f | 𝓕]) ω) ^ 2 ∂μ - ∫ ω, (f ω - (μ[f | 𝓗]) ω) ^ 2 ∂μ

/-- `Δ = E (M_F - M(H))²`. -/
theorem gain_eq (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    gain μ 𝓕 𝓗 f = ∫ ω, ((μ[f | 𝓕]) ω - (μ[f | 𝓗]) ω) ^ 2 ∂μ := by
  rw [gain, pyth hH hf (memLp_ce hf 𝓕) (stronglyMeasurable_condExp.mono hFH)]; ring

theorem gain_nonneg (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    0 ≤ gain μ 𝓕 𝓗 f := by
  rw [gain_eq hFH hH hf]; exact integral_nonneg fun ω => sq_nonneg _

/-- `Δ = E Var(M(H) | F)`. -/
theorem gain_eq_condVar (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    gain μ 𝓕 𝓗 f = ∫ ω, (Var[μ[f | 𝓗]; μ | 𝓕]) ω ∂μ := by
  rw [gain_eq hFH hH hf, condVar, integral_condExp (hFH.trans hH)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_condExp_of_le (f := f) (μ := μ) hFH hH] with ω h
  simp only [Pi.pow_apply, Pi.sub_apply, h]; ring

/-- `Δ = Var M(H) - Var M_F`. -/
theorem gain_eq_variance (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    gain μ 𝓕 𝓗 f = Var[μ[f | 𝓗]; μ] - Var[μ[f | 𝓕]; μ] := by
  have h := integral_condVar_add_variance_condExp (hFH.trans hH) (memLp_ce hf 𝓗)
  rw [variance_congr (condExp_condExp_of_le (f := f) (μ := μ) hFH hH)] at h
  rw [gain_eq_condVar hFH hH hf]; linarith

/-- **Information minus modeling error.** `Mhat` is any `H`-predictor, `D` any `F`-predictor. -/
theorem information_minus_error (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f Mhat D : Ω → ℝ}
    (hf : MemLp f 2 μ) (hM : MemLp Mhat 2 μ) (hD : MemLp D 2 μ)
    (hMm : StronglyMeasurable[𝓗] Mhat) (hDm : StronglyMeasurable[𝓕] D) :
    ∫ ω, (f ω - D ω) ^ 2 ∂μ - ∫ ω, (f ω - Mhat ω) ^ 2 ∂μ
      = gain μ 𝓕 𝓗 f + ∫ ω, (D ω - (μ[f | 𝓕]) ω) ^ 2 ∂μ
        - ∫ ω, (Mhat ω - (μ[f | 𝓗]) ω) ^ 2 ∂μ := by
  rw [pyth (hFH.trans hH) hf hD hDm, pyth hH hf hM hMm, gain]; ring

/-! ## Total variance and the bound for each data set -/

/-- `Var(f|F) = E[Var(f|H)|F] + Var(E[f|H]|F)`, equation (1) of the note. -/
theorem total_condVar (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Var[f; μ | 𝓕] =ᵐ[μ] μ[Var[f; μ | 𝓗] | 𝓕] + Var[μ[f | 𝓗]; μ | 𝓕] := by
  have hM := memLp_ce hf 𝓗
  have i2 : Integrable (μ[f | 𝓗] ^ 2) μ := hM.integrable_sq
  have e1 := condVar_ae_eq_condExp_sq_sub_sq_condExp (hFH.trans hH) hf
  have e2 := condVar_ae_eq_condExp_sq_sub_sq_condExp (hFH.trans hH) hM
  have e3 : μ[Var[f; μ | 𝓗] | 𝓕] =ᵐ[μ] μ[μ[f ^ 2 | 𝓗] - μ[f | 𝓗] ^ 2 | 𝓕] :=
    condExp_congr_ae (condVar_ae_eq_condExp_sq_sub_sq_condExp hH hf)
  have e4 := condExp_sub (integrable_condExp (μ := μ) (m := 𝓗) (f := f ^ 2)) i2 𝓕
  have e5 := condExp_condExp_of_le (f := f ^ 2) (μ := μ) hFH hH
  have e6 := condExp_condExp_of_le (f := f) (μ := μ) hFH hH
  filter_upwards [e1, e2, e3, e4, e5, e6] with ω h1 h2 h3 h4 h5 h6
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply] at *
  rw [h1, h2, h3, h4, h5, h6]; ring

section Ranges

/-- A finite `𝓕`-measurable lower bound passes to the conditional expectation, with no
integrability assumption on the bound. -/
lemma le_condExp_of_le (hF : 𝓕 ≤ m₀) {a X : Ω → ℝ} (ha : Measurable[𝓕] a) (hX : Integrable X μ)
    (h : ∀ᵐ ω ∂μ, a ω ≤ X ω) : ∀ᵐ ω ∂μ, a ω ≤ (μ[X | 𝓕]) ω := by
  have key : ∀ N : ℕ, ∀ᵐ ω ∂μ, |a ω| ≤ N → a ω ≤ (μ[X | 𝓕]) ω := by
    intro N
    set S : Set Ω := {ω | |a ω| ≤ N} with hS
    have hSm : MeasurableSet[𝓕] S := by
      have : Measurable[𝓕] fun ω => |a ω| := continuous_abs.measurable.comp ha
      exact this measurableSet_Iic
    have hsm : StronglyMeasurable[𝓕] (S.indicator a) := (ha.indicator hSm).stronglyMeasurable
    have hint : Integrable (S.indicator a) μ := by
      refine Integrable.of_bound (hsm.mono hF).aestronglyMeasurable (N : ℝ) (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω]; exact hω
      · rw [Set.indicator_of_notMem hω]; simp
    have hle : S.indicator a ≤ᵐ[μ] S.indicator X := by
      filter_upwards [h] with ω hω
      exact Set.indicator_le_indicator hω
    have h1 := condExp_mono (m := 𝓕) hint (hX.indicator (hF _ hSm)) hle
    rw [condExp_of_stronglyMeasurable hF hsm hint] at h1
    filter_upwards [h1, condExp_indicator hX hSm] with ω h2 h3 hω
    have hmem : ω ∈ S := hω
    rw [h3, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at h2
    exact h2
  filter_upwards [ae_all_iff.2 key] with ω hω
  obtain ⟨N, hN⟩ := exists_nat_ge |a ω|
  exact hω N hN

lemma condExp_le_of_le (hF : 𝓕 ≤ m₀) {b X : Ω → ℝ} (hb : Measurable[𝓕] b) (hX : Integrable X μ)
    (h : ∀ᵐ ω ∂μ, X ω ≤ b ω) : ∀ᵐ ω ∂μ, (μ[X | 𝓕]) ω ≤ b ω := by
  have h1 := le_condExp_of_le hF (a := -b) (X := -X) hb.neg hX.neg
    (by filter_upwards [h] with ω hω; simpa using hω)
  filter_upwards [h1, condExp_neg (μ := μ) X 𝓕] with ω h2 h3
  rw [h3] at h2; simpa using h2

/-- Bhatia–Davis / Popoviciu, conditionally, for bounded `𝓕`-measurable end points. -/
lemma condVar_le_bdd (hF : 𝓕 ≤ m₀) {a b X : Ω → ℝ} (ha : Measurable[𝓕] a) (hb : Measurable[𝓕] b)
    {N : ℝ} (haN : ∀ ω, |a ω| ≤ N) (hbN : ∀ ω, |b ω| ≤ N) (hX : MemLp X 2 μ)
    (h1 : ∀ᵐ ω ∂μ, a ω ≤ X ω) (h2 : ∀ᵐ ω ∂μ, X ω ≤ b ω) :
    ∀ᵐ ω ∂μ, (μ[X ^ 2 | 𝓕]) ω - (μ[X | 𝓕]) ω ^ 2 ≤ (b ω - a ω) ^ 2 / 4 := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hs : StronglyMeasurable[𝓕] (a + b) := (ha.add hb).stronglyMeasurable
  have hbd : ∀ᵐ ω ∂μ, ‖(a + b) ω‖ ≤ 2 * N := ae_of_all _ fun ω => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    calc |a ω + b ω| ≤ |a ω| + |b ω| := abs_add_le _ _
      _ ≤ 2 * N := by linarith [haN ω, hbN ω]
  have i1 : Integrable ((a + b) * X) μ :=
    hXi.bdd_mul (hs.mono hF).aestronglyMeasurable hbd
  have hle' : ∀ᵐ ω ∂μ, ((a + b) * X - X ^ 2) ω ≥ (a * b) ω := by
    filter_upwards [h1, h2] with ω p q
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply]
    nlinarith [mul_nonneg (sub_nonneg.2 p) (sub_nonneg.2 q)]
  have i2 : Integrable (X ^ 2) μ := hX.integrable_sq
  have h3 := le_condExp_of_le hF (ha.mul hb) (i1.sub i2) hle'
  have h4 := condExp_sub i1 i2 𝓕
  have h5 := condExp_mul_of_stronglyMeasurable_left hs i1 hXi
  filter_upwards [h3, h4, h5] with ω h3 h4 h5
  rw [h4] at h3
  simp only [Pi.sub_apply, h5, Pi.mul_apply, Pi.add_apply] at h3
  nlinarith [sq_nonneg (2 * (μ[X | 𝓕]) ω - (a ω + b ω))]

/-- **Popoviciu's inequality, conditionally**, for finite `𝓕`-measurable end points. -/
theorem condVar_le_range (hF : 𝓕 ≤ m₀) {a b X : Ω → ℝ} (ha : Measurable[𝓕] a)
    (hb : Measurable[𝓕] b) (hX : MemLp X 2 μ)
    (h1 : ∀ᵐ ω ∂μ, a ω ≤ X ω) (h2 : ∀ᵐ ω ∂μ, X ω ≤ b ω) :
    ∀ᵐ ω ∂μ, (Var[X; μ | 𝓕]) ω ≤ (b ω - a ω) ^ 2 / 4 := by
  have key : ∀ N : ℕ, ∀ᵐ ω ∂μ, |a ω| ≤ N ∧ |b ω| ≤ N →
      (μ[X ^ 2 | 𝓕]) ω - (μ[X | 𝓕]) ω ^ 2 ≤ (b ω - a ω) ^ 2 / 4 := by
    intro N
    set S : Set Ω := {ω | |a ω| ≤ N} ∩ {ω | |b ω| ≤ N} with hS
    have hSm : MeasurableSet[𝓕] S := by
      have h1 : Measurable[𝓕] fun ω => |a ω| := continuous_abs.measurable.comp ha
      have h2 : Measurable[𝓕] fun ω => |b ω| := continuous_abs.measurable.comp hb
      exact (h1 measurableSet_Iic).inter (h2 measurableSet_Iic)
    have hXi : Integrable X μ := hX.integrable one_le_two
    have hXs : Integrable (X ^ 2) μ := hX.integrable_sq
    have hB : ∀ {c : Ω → ℝ}, (∀ ω ∈ S, |c ω| ≤ N) → ∀ ω, |S.indicator c ω| ≤ N := by
      intro c hc ω
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω]; exact hc ω hω
      · rw [Set.indicator_of_notMem hω]; simp
    have hmain := condVar_le_bdd (μ := μ) hF (ha.indicator hSm) (hb.indicator hSm)
      (hB fun ω hω => hω.1) (hB fun ω hω => hω.2)
      (hX.indicator (hF _ hSm).nullMeasurableSet)
      (by filter_upwards [h1] with ω hω using Set.indicator_le_indicator hω)
      (by filter_upwards [h2] with ω hω using Set.indicator_le_indicator hω)
    have hsq : (S.indicator X) ^ 2 = S.indicator (X ^ 2) := by
      ext ω
      by_cases hω : ω ∈ S <;> simp [hω]
    rw [hsq] at hmain
    filter_upwards [hmain, condExp_indicator hXi hSm,
      condExp_indicator hXs hSm] with ω g1 g2 g3 hω
    have hmem : ω ∈ S := hω
    rw [g2, g3] at g1
    simpa only [Set.indicator_of_mem hmem] using g1
  filter_upwards [ae_all_iff.2 key, condVar_ae_eq_condExp_sq_sub_sq_condExp hF hX] with ω hω h3
  rw [h3]
  obtain ⟨N, hN⟩ := exists_nat_ge (max |a ω| |b ω|)
  exact hω N ⟨(le_max_left _ _).trans hN, (le_max_right _ _).trans hN⟩

/-- **Proposition 1 (conditional ranges).** -/
theorem conditional_ranges (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f aM bM aV bV : Ω → ℝ}
    (hf : MemLp f 2 μ) (haM : Measurable[𝓕] aM) (hbM : Measurable[𝓕] bM)
    (haV : Measurable[𝓕] aV) (hbV : Measurable[𝓕] bV)
    (hM : ∀ᵐ ω ∂μ, aM ω ≤ (μ[f | 𝓗]) ω ∧ (μ[f | 𝓗]) ω ≤ bM ω)
    (hV : ∀ᵐ ω ∂μ, aV ω ≤ (Var[f; μ | 𝓗]) ω ∧ (Var[f; μ | 𝓗]) ω ≤ bV ω) :
    ∀ᵐ ω ∂μ, -(bV ω - aV ω) ≤ (Var[f; μ | 𝓕]) ω - (Var[f; μ | 𝓗]) ω ∧
      (Var[f; μ | 𝓕]) ω - (Var[f; μ | 𝓗]) ω ≤ (bM ω - aM ω) ^ 2 / 4 + (bV ω - aV ω) := by
  have hF := hFH.trans hH
  have hnn : 0 ≤ᵐ[μ] Var[μ[f | 𝓗]; μ | 𝓕] :=
    condExp_nonneg (ae_of_all _ fun ω => by simp only [Pi.zero_apply, Pi.pow_apply]; positivity)
  filter_upwards [total_condVar hFH hH hf, hnn,
    condVar_le_range hF haM hbM (memLp_ce hf 𝓗) (hM.mono fun _ h => h.1) (hM.mono fun _ h => h.2),
    le_condExp_of_le hF haV integrable_condVar (hV.mono fun _ h => h.1),
    condExp_le_of_le hF hbV integrable_condVar (hV.mono fun _ h => h.2), hV] with ω t n p l u v
  rw [t]
  simp only [Pi.add_apply, Pi.zero_apply] at *
  constructor <;> linarith [v.1, v.2]

end Ranges

/-! ## Two-sided bound, abstract form (Theorem 3(b)) -/

/-- Root mean square. -/
noncomputable def rms (μ : Measure Ω) (U : Ω → ℝ) : ℝ := √(∫ ω, U ω ^ 2 ∂μ)

lemma rms_eq_norm {U : Ω → ℝ} (hU : MemLp U 2 μ) : rms μ U = ‖hU.toLp U‖ := by
  rw [rms, eq_comm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hU.coeFn_toLp] with ω h
  rw [h]; simp [pow_two]

lemma rms_congr {U V : Ω → ℝ} (h : U =ᵐ[μ] V) : rms μ U = rms μ V := by
  unfold rms; congr 1
  exact integral_congr_ae (by filter_upwards [h] with ω hω; rw [hω])

lemma abs_rms_add_sub_le {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    |rms μ (U + V) - rms μ U| ≤ rms μ V := by
  rw [rms_eq_norm (hU.add hV), rms_eq_norm hU, rms_eq_norm hV, MemLp.toLp_add hU hV]
  calc |‖hU.toLp U + hV.toLp V‖ - ‖hU.toLp U‖|
      ≤ ‖hU.toLp U + hV.toLp V - hU.toLp U‖ := abs_norm_sub_norm_le _ _
    _ = ‖hV.toLp V‖ := by rw [add_sub_cancel_left]

/-- Removing the conditional mean contracts the root mean square. -/
lemma rms_sub_condExp_le (hF : 𝓕 ≤ m₀) {U : Ω → ℝ} (hU : MemLp U 2 μ) :
    rms μ (U - μ[U | 𝓕]) ≤ rms μ U := by
  refine Real.sqrt_le_sqrt ?_
  have h := pyth hF hU (MemLp.zero (p := 2) (μ := μ) (ε := ℝ)) stronglyMeasurable_zero
  simp only [Pi.zero_apply, sub_zero, zero_sub, neg_sq, Pi.sub_apply] at h ⊢
  rw [h]
  linarith [integral_nonneg (μ := μ) fun ω => sq_nonneg ((μ[U | 𝓕]) ω)]

/-- If `M(H) = c₀ + ℓ + η` with `‖η‖₂ ≤ B`, then `√Δ` is within `B` of
`A = (E Var(ℓ|F))^{1/2}`. In the note `B = R² τ`. -/
theorem sqrt_gain_sub_le (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f l e : Ω → ℝ} {c₀ B : ℝ}
    (hf : MemLp f 2 μ) (hl : MemLp l 2 μ) (he : MemLp e 2 μ)
    (hM : μ[f | 𝓗] =ᵐ[μ] (fun _ => c₀) + l + e) (hB : rms μ e ≤ B) :
    |√(gain μ 𝓕 𝓗 f) - rms μ (l - μ[l | 𝓕])| ≤ B := by
  have hF := hFH.trans hH
  have hc : MemLp (fun _ : Ω => c₀) 2 μ := memLp_const c₀
  have ic := hc.integrable one_le_two
  have il := hl.integrable one_le_two
  have ie := he.integrable one_le_two
  have h1 : √(gain μ 𝓕 𝓗 f) = rms μ ((l - μ[l | 𝓕]) + (e - μ[e | 𝓕])) := by
    rw [gain_eq hFH hH hf, rms]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hM, condExp_condExp_of_le (f := f) (μ := μ) hFH hH,
      condExp_congr_ae (m := 𝓕) hM, condExp_add (ic.add il) ie 𝓕, condExp_add ic il 𝓕]
      with ω a1 a2 a3 a4 a5
    rw [← a2, a3, a4, a1]
    simp only [Pi.add_apply, Pi.sub_apply, a5, condExp_const hF c₀]
    ring
  rw [h1]
  exact ((abs_rms_add_sub_le (hl.sub (memLp_ce hl 𝓕)) (he.sub (memLp_ce he 𝓕))).trans
    (rms_sub_condExp_le hF he)).trans hB

/-- The two-sided bound as stated in the note. -/
theorem two_sided (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f l e : Ω → ℝ} {c₀ B : ℝ}
    (hf : MemLp f 2 μ) (hl : MemLp l 2 μ) (he : MemLp e 2 μ)
    (hM : μ[f | 𝓗] =ᵐ[μ] (fun _ => c₀) + l + e) (hB : rms μ e ≤ B) :
    (max (rms μ (l - μ[l | 𝓕]) - B) 0) ^ 2 ≤ gain μ 𝓕 𝓗 f ∧
      gain μ 𝓕 𝓗 f ≤ (rms μ (l - μ[l | 𝓕]) + B) ^ 2 := by
  have h := abs_le.1 (sqrt_gain_sub_le hFH hH hf hl he hM hB)
  have hg := gain_nonneg hFH hH hf
  have hs := Real.sqrt_nonneg (gain μ 𝓕 𝓗 f)
  have hq := Real.sq_sqrt hg
  constructor
  · rw [← hq]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith [h.1]) hs) 2
  · rw [← hq]
    exact pow_le_pow_left₀ hs (by linarith [h.2]) 2

/-! ## One recommendation (Proposition 9) -/

section Decision

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]

lemma select_eq (g : C → Ω → ℝ) (s : Ω → C) :
    (fun ω => g (s ω) ω) = ∑ x, (s ⁻¹' {x}).indicator (g x) := by
  ext ω
  rw [Finset.sum_apply, Finset.sum_eq_single (s ω)]
  · simp
  · intro x _ hx
    exact Set.indicator_of_notMem (by simpa using fun h => hx h.symm) _
  · simp

lemma integrable_select {𝓖 : MeasurableSpace Ω} (hG : 𝓖 ≤ m₀) {g : C → Ω → ℝ}
    (hg : ∀ x, Integrable (g x) μ) {s : Ω → C} (hs : Measurable[𝓖] s) :
    Integrable (fun ω => g (s ω) ω) μ := by
  rw [select_eq]
  exact integrable_finsetSum' _ fun x _ =>
    (hg x).indicator (hG _ (hs (measurableSet_singleton x)))

/-- The value of a data-dependent choice is the mean of its posterior mean. -/
lemma integral_select {𝓖 : MeasurableSpace Ω} (hG : 𝓖 ≤ m₀) {f : C → Ω → ℝ}
    (hf : ∀ x, Integrable (f x) μ) {s : Ω → C} (hs : Measurable[𝓖] s) :
    ∫ ω, f (s ω) ω ∂μ = ∫ ω, (μ[f (s ω) | 𝓖]) ω ∂μ := by
  have hm : ∀ x, MeasurableSet[𝓖] (s ⁻¹' {x}) := fun x => hs (measurableSet_singleton x)
  have e1 := select_eq f s
  have e2 := select_eq (fun x => μ[f x | 𝓖]) s
  have d : ∀ {G : C → Ω → ℝ}, (∀ x, Integrable (G x) μ) →
      ∫ ω, (∑ x, G x) ω ∂μ = ∑ x, ∫ ω, G x ω ∂μ := fun hG' => by
    simp_rw [Finset.sum_apply]; exact integral_finsetSum _ fun x _ => hG' x
  rw [e1, e2]
  refine (d fun x => (hf x).indicator (hG _ (hm x))).trans (Eq.trans ?_
    (d fun x => integrable_condExp.indicator (hG _ (hm x))).symm)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator (hG _ (hm x)), integral_indicator (hG _ (hm x)),
    setIntegral_condExp hG (hf x) (hm x)]

/-- Seeing `h` never hurts the recommendation on average, and it helps by at most
`(∑ₓ Δ(x))^{1/2}`; it does not help iff the `F`-choice is a.s. also optimal given `H`. -/
theorem recommendation (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f : C → Ω → ℝ} (hf : ∀ x, MemLp (f x) 2 μ)
    {xH xF : Ω → C} (hxH : Measurable[𝓗] xH) (hxF : Measurable[𝓕] xF)
    (oH : ∀ ω x, (μ[f x | 𝓗]) ω ≤ (μ[f (xH ω) | 𝓗]) ω)
    (oF : ∀ ω x, (μ[f x | 𝓕]) ω ≤ (μ[f (xF ω) | 𝓕]) ω) :
    0 ≤ ∫ ω, f (xH ω) ω ∂μ - ∫ ω, f (xF ω) ω ∂μ ∧
    ∫ ω, f (xH ω) ω ∂μ - ∫ ω, f (xF ω) ω ∂μ ≤ √(∑ x, gain μ 𝓕 𝓗 (f x)) ∧
    (∫ ω, f (xH ω) ω ∂μ - ∫ ω, f (xF ω) ω ∂μ = 0 ↔
      ∀ᵐ ω ∂μ, (μ[f (xF ω) | 𝓗]) ω = (μ[f (xH ω) | 𝓗]) ω) := by
  have hF := hFH.trans hH
  have hi : ∀ x, Integrable (f x) μ := fun x => (hf x).integrable one_le_two
  have hxF' : Measurable[𝓗] xF := hxF.mono hFH le_rfl
  have iHH := integrable_select hH (fun x => integrable_condExp (μ := μ) (m := 𝓗) (f := f x)) hxH
  have iHF := integrable_select hH (fun x => integrable_condExp (μ := μ) (m := 𝓗) (f := f x)) hxF'
  have iFF := integrable_select hF (fun x => integrable_condExp (μ := μ) (m := 𝓕) (f := f x)) hxF
  have e : ∫ ω, f (xH ω) ω ∂μ - ∫ ω, f (xF ω) ω ∂μ
      = ∫ ω, ((μ[f (xH ω) | 𝓗]) ω - (μ[f (xF ω) | 𝓗]) ω) ∂μ := by
    rw [integral_select hH hi hxH, integral_select hH hi hxF', integral_sub iHH iHF]
  have nn : 0 ≤ fun ω => (μ[f (xH ω) | 𝓗]) ω - (μ[f (xF ω) | 𝓗]) ω :=
    fun ω => sub_nonneg.2 (oH ω (xF ω))
  refine ⟨by rw [e]; exact integral_nonneg nn, ?_, ?_⟩
  · set G : Ω → ℝ := fun ω => ∑ x, ((μ[f x | 𝓕]) ω - (μ[f x | 𝓗]) ω) ^ 2 with hG
    have hd : ∀ x, MemLp (μ[f x | 𝓕] - μ[f x | 𝓗]) 2 μ := fun x =>
      (memLp_ce (hf x) 𝓕).sub (memLp_ce (hf x) 𝓗)
    have iG : Integrable G μ := integrable_finsetSum _ fun x _ => (hd x).integrable_sq
    have hGn : ∀ ω, 0 ≤ G ω := fun ω => Finset.sum_nonneg fun x _ => sq_nonneg _
    have hr : MemLp (fun ω => √(G ω)) 2 μ := by
      rw [memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable iG.aestronglyMeasurable)]
      exact iG.congr (ae_of_all _ fun ω => (Real.sq_sqrt (hGn ω)).symm)
    have hGint : ∫ ω, G ω ∂μ = ∑ x, gain μ 𝓕 𝓗 (f x) := by
      have hdi : ∀ x, Integrable (fun ω => ((μ[f x | 𝓕]) ω - (μ[f x | 𝓗]) ω) ^ 2) μ :=
        fun x => (hd x).integrable_sq
      simp only [hG]
      rw [integral_finsetSum _ fun x _ => hdi x]
      exact Finset.sum_congr rfl fun x _ => (gain_eq hFH hH (hf x)).symm
    have step1 : ∫ ω, f (xH ω) ω ∂μ - ∫ ω, f (xF ω) ω ∂μ ≤ ∫ ω, √(G ω) ∂μ := by
      rw [integral_select hH hi hxH, integral_select hF hi hxF, ← integral_sub iHH iFF]
      refine integral_mono (iHH.sub iFF) (hr.integrable one_le_two) fun ω => ?_
      have h1 : (μ[f (xH ω) | 𝓗]) ω - (μ[f (xF ω) | 𝓕]) ω
          ≤ (μ[f (xH ω) | 𝓗]) ω - (μ[f (xH ω) | 𝓕]) ω := by linarith [oF ω (xH ω)]
      refine h1.trans (Real.le_sqrt_of_sq_le ?_)
      have := Finset.single_le_sum (f := fun x => ((μ[f x | 𝓕]) ω - (μ[f x | 𝓗]) ω) ^ 2)
        (fun x _ => sq_nonneg _) (Finset.mem_univ (xH ω))
      calc _ = ((μ[f (xH ω) | 𝓕]) ω - (μ[f (xH ω) | 𝓗]) ω) ^ 2 := by ring
        _ ≤ _ := this
    refine step1.trans (Real.le_sqrt_of_sq_le ?_)
    have hv := variance_nonneg (fun ω => √(G ω)) μ
    rw [variance_eq_sub hr] at hv
    have hs : ∫ ω, ((fun ω => √(G ω)) ^ 2) ω ∂μ = ∫ ω, G ω ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω => Real.sq_sqrt (hGn ω))
    rw [hs, hGint] at hv
    linarith
  · rw [e, integral_eq_zero_iff_of_nonneg nn (iHH.sub iHF)]
    constructor
    · intro h; filter_upwards [h] with ω hω
      simp only [Pi.zero_apply] at hω; linarith
    · intro h; filter_upwards [h] with ω hω
      simp only [Pi.zero_apply]; linarith

end Decision

end Quantify
