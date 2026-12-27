/-
One gate close to a measured point: `q(r)/√(1-r) → φ(c)/√π`, by the direct argument of
`note/near_data_onepage.tex`, Part (b), Step 2, and the resulting limit of the gain.
-/
import Leanproj.QuantifyAlg
import Mathlib.MeasureTheory.Integral.Gamma

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Quantify

/-- Standard normal density. -/
noncomputable def phi : ℝ → ℝ := gaussianPDFReal 0 1

lemma phi_eq (x : ℝ) : phi x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

lemma continuous_phi : Continuous phi := by
  have : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [this]; fun_prop

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := gaussianPDFReal_nonneg 0 1 x

lemma phi_le_one (x : ℝ) : phi x ≤ 1 := by
  rw [phi_eq]
  have h1 : 1 ≤ √(2 * Real.pi) := by
    rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  calc _ ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ h1) h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- The probability of an interval is its length times the density somewhere inside. -/
lemma gauss_Ioc {a b : ℝ} (hab : a < b) :
    ∃ ξ ∈ Set.Ioo a b, (gaussianReal 0 1).real (Set.Ioc a b) = phi ξ * (b - a) := by
  have e : (gaussianReal 0 1).real (Set.Ioc a b) = ∫ x in a..b, phi x := by
    rw [intervalIntegral.integral_of_le hab.le, measureReal_def,
      gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
    rfl
  have hd : ∀ x, HasDerivAt (fun u => ∫ t in a..u, phi t) (phi x) x := fun x =>
    (continuous_phi.integral_hasStrictDerivAt a x).hasDerivAt
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope _ _ hab
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  refine ⟨ξ, hξ, ?_⟩
  have h0 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [h, e, intervalIntegral.integral_same, sub_zero, div_mul_cancel₀ _ h0]

/-- `P(A ≤ c < B)` for `A = αX - βY`, `B = αX + βY` with `X, Y` independent standard normals,
`α = √(1-β²)`; then `Corr(A,B) = α² - β² = 1 - 2β²`. -/
noncomputable def qb (c β : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
    {p : ℝ × ℝ | √(1 - β ^ 2) * p.1 - β * p.2 ≤ c ∧ c < √(1 - β ^ 2) * p.1 + β * p.2}

/-- The same probability, given `Y = y`. -/
noncomputable def slice (c β y : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Ioc ((c - β * y) / √(1 - β ^ 2)) ((c + β * y) / √(1 - β ^ 2)))

lemma alpha_pos {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) : 1 / 2 ≤ √(1 - β ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith)

lemma qb_eq {c β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) :
    qb c β = ∫ y, slice c β y ∂(gaussianReal 0 1) := by
  have ha : 0 < √(1 - β ^ 2) := by linarith [alpha_pos h0 h1]
  set S : Set (ℝ × ℝ) :=
    {p | √(1 - β ^ 2) * p.1 - β * p.2 ≤ c ∧ c < √(1 - β ^ 2) * p.1 + β * p.2} with hS
  have hm : MeasurableSet S :=
    (measurableSet_le ((measurable_fst.const_mul _).sub (measurable_snd.const_mul _))
      measurable_const).inter
      (measurableSet_lt measurable_const
        ((measurable_fst.const_mul _).add (measurable_snd.const_mul _)))
  have hsl : ∀ y, (fun x => (x, y)) ⁻¹' S
      = Set.Ioc ((c - β * y) / √(1 - β ^ 2)) ((c + β * y) / √(1 - β ^ 2)) := by
    intro y; ext x
    simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, div_lt_iff₀ ha, le_div_iff₀ ha]
    constructor
    · rintro ⟨p, q⟩; constructor <;> linarith
    · rintro ⟨p, q⟩; constructor <;> linarith
  rw [qb, ← hS, measureReal_def, Measure.prod_apply_symm hm]
  simp_rw [hsl]
  rw [← integral_toReal]
  · rfl
  · have := measurable_measure_prodMk_right (μ := gaussianReal 0 1) hm
    simp_rw [hsl] at this
    exact this.aemeasurable
  · exact ae_of_all _ fun y => measure_lt_top _ _

lemma slice_nonpos {c β y : ℝ} (h0 : 0 < β) (hy : y ≤ 0) : slice c β y = 0 := by
  rw [slice, Set.Ioc_eq_empty, measureReal_empty]
  rw [not_lt]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg h0.le (neg_nonneg.2 hy)])
    (Real.sqrt_nonneg _)

lemma slice_bound {c β y : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) : |slice c β y / β| ≤ 4 * |y| := by
  rcases le_or_gt y 0 with hy | hy
  · rw [slice_nonpos h0 hy]; simp
  have ha := alpha_pos h0 h1
  have ha' : 0 < √(1 - β ^ 2) := by linarith
  have hby := mul_pos h0 hy
  obtain ⟨ξ, -, e⟩ := gauss_Ioc
    (show (c - β * y) / √(1 - β ^ 2) < (c + β * y) / √(1 - β ^ 2) by gcongr; linarith)
  have e2 : slice c β y / β = phi ξ * (2 * y / √(1 - β ^ 2)) := by
    rw [slice, e]; field_simp; ring
  rw [e2, abs_of_nonneg (mul_nonneg (phi_nonneg ξ) (by positivity)), abs_of_pos hy]
  calc _ ≤ 1 * (2 * y / (1 / 2)) := by
        have := phi_le_one ξ
        gcongr
    _ = 4 * y := by ring

lemma slice_tendsto (c y : ℝ) :
    Tendsto (fun β => slice c β y / β) (𝓝[>] 0) (𝓝 (phi c * (2 * max y 0))) := by
  have hev : ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < β ∧ β ≤ 1 / 2 :=
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
  rcases le_or_gt y 0 with hy | hy
  · rw [max_eq_right hy, mul_zero, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with β hβ
    rw [slice_nonpos hβ.1 hy, zero_div]
  rw [max_eq_left hy.le]
  have H : ∀ β : ℝ, ∃ ξ, (0 < β ∧ β ≤ 1 / 2) →
      (ξ ∈ Set.Ioo ((c - β * y) / √(1 - β ^ 2)) ((c + β * y) / √(1 - β ^ 2)) ∧
        slice c β y / β = phi ξ * (2 * y / √(1 - β ^ 2))) := by
    intro β
    by_cases hβ : 0 < β ∧ β ≤ 1 / 2
    · have ha' : 0 < √(1 - β ^ 2) := by linarith [alpha_pos hβ.1 hβ.2]
      have hby := mul_pos hβ.1 hy
      have hb0 : β ≠ 0 := hβ.1.ne'
      obtain ⟨ξ, hξ, e⟩ := gauss_Ioc
        (show (c - β * y) / √(1 - β ^ 2) < (c + β * y) / √(1 - β ^ 2) by gcongr; linarith)
      exact ⟨ξ, fun _ => ⟨hξ, by rw [slice, e]; field_simp; ring⟩⟩
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ξ hξ using H
  have hs : Tendsto (fun β : ℝ => √(1 - β ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous fun β : ℝ => √(1 - β ^ 2) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hl : Tendsto (fun β : ℝ => (c - β * y) / √(1 - β ^ 2)) (𝓝[>] 0) (𝓝 c) := by
    have k : Continuous fun β : ℝ => c - β * y := by fun_prop
    have h := ((k.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).div hs one_ne_zero
    simp only [zero_mul, sub_zero, add_zero, div_one] at h
    exact h
  have hu : Tendsto (fun β : ℝ => (c + β * y) / √(1 - β ^ 2)) (𝓝[>] 0) (𝓝 c) := by
    have k : Continuous fun β : ℝ => c + β * y := by fun_prop
    have h := ((k.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).div hs one_ne_zero
    simp only [zero_mul, sub_zero, add_zero, div_one] at h
    exact h
  have hx : Tendsto ξ (𝓝[>] 0) (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (by filter_upwards [hev] with β hβ using (hξ β hβ).1.1.le)
      (by filter_upwards [hev] with β hβ using (hξ β hβ).1.2.le)
  have h2 : Tendsto (fun β : ℝ => 2 * y / √(1 - β ^ 2)) (𝓝[>] 0) (𝓝 (2 * y)) := by
    have h := (tendsto_const_nhds (x := 2 * y)).div hs one_ne_zero
    rw [div_one] at h
    exact h
  refine (((continuous_phi.tendsto c).comp hx).mul h2).congr' ?_
  filter_upwards [hev] with β hβ
  exact (hξ β hβ).2.symm

/-- `E max(Y, 0) = 1/√(2π)`. -/
lemma mean_pos_part : ∫ y, max y 0 ∂(gaussianReal 0 1) = (√(2 * Real.pi))⁻¹ := by
  have h1 : ∫ y in Set.Ioi (0 : ℝ), y ^ (1 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ)) = 1 := by
    rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun y : ℝ => gaussianPDFReal 0 1 y • max y 0)
      = (Set.Ioi (0 : ℝ)).indicator
        fun y => (√(2 * Real.pi))⁻¹ * (y ^ (1 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ))) := by
    ext y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hy), max_eq_left hy.le, Real.rpow_one,
        Real.rpow_two, smul_eq_mul, show gaussianPDFReal 0 1 y = phi y from rfl, phi_eq,
        show -y ^ 2 / 2 = -(1 / 2) * y ^ 2 by ring]
      ring
    · rw [Set.indicator_of_notMem (by simpa using hy), max_eq_right (not_lt.1 hy), smul_zero]
  rw [e, integral_indicator measurableSet_Ioi, integral_const_mul, h1, mul_one]

/-- `q/β → 2φ(c)/√(2π)`. -/
lemma qb_tendsto (c : ℝ) :
    Tendsto (fun β => qb c β / β) (𝓝[>] 0) (𝓝 (phi c * (2 * (√(2 * Real.pi))⁻¹))) := by
  have hev : ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < β ∧ β ≤ 1 / 2 :=
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlim : ∫ y, phi c * (2 * max y 0) ∂(gaussianReal 0 1)
      = phi c * (2 * (√(2 * Real.pi))⁻¹) := by
    rw [integral_const_mul, integral_const_mul, mean_pos_part]
  rw [← hlim]
  have hm : ∀ β, AEStronglyMeasurable (fun y => slice c β y / β) (gaussianReal 0 1) := by
    intro β
    have hS : MeasurableSet {p : ℝ × ℝ | (c - β * p.2) / √(1 - β ^ 2) < p.1 ∧
        p.1 ≤ (c + β * p.2) / √(1 - β ^ 2)} :=
      (measurableSet_lt ((measurable_const.sub (measurable_snd.const_mul _)).div_const _)
        measurable_fst).inter
        (measurableSet_le measurable_fst
          ((measurable_const.add (measurable_snd.const_mul _)).div_const _))
    have := (measurable_measure_prodMk_right (μ := gaussianReal 0 1) hS).ennreal_toReal
    exact (this.div_const β).aestronglyMeasurable
  have hb : Integrable (fun y : ℝ => 4 * |y|) (gaussianReal 0 1) :=
    (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs).const_mul 4
  refine (tendsto_integral_filter_of_dominated_convergence (fun y => 4 * |y|)
    (Eventually.of_forall hm) ?_ hb (ae_of_all _ fun y => slice_tendsto c y)).congr' ?_
  · filter_upwards [hev] with β hβ
    exact ae_of_all _ fun y => slice_bound hβ.1 hβ.2
  · filter_upwards [hev] with β hβ
    rw [integral_div, qb_eq hβ.1 hβ.2]

/-- `P(A ≤ c < B)` for standard normals with correlation `r`. -/
noncomputable def q (c r : ℝ) : ℝ := qb c √((1 - r) / 2)

/-- **Step 2**: `q(r)/√(1-r) → φ(c)/√π`. -/
theorem q_tendsto (c : ℝ) :
    Tendsto (fun r => q c r / √(1 - r)) (𝓝[<] 1) (𝓝 (phi c / √Real.pi)) := by
  have hβ : Tendsto (fun r : ℝ => √((1 - r) / 2)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have k : Continuous fun r : ℝ => √((1 - r) / 2) := by fun_prop
      simpa using (k.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : r < 1 := hr
      exact Real.sqrt_pos.2 (by linarith)
  have h := ((qb_tendsto c).comp hβ).div_const √2
  have e : phi c * (2 * (√(2 * Real.pi))⁻¹) / √2 = phi c / √Real.pi := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have h3 : √2 ≠ (0 : ℝ) := by positivity
    have h4 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have : r < 1 := hr
  simp only [Function.comp, q]
  rw [div_div, ← Real.sqrt_mul (by linarith), div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **One gate, assembled**: with pass probability `p`, the gain
`2q(ρ) - q(ρ²) - q(ρ)²/(p(1-p))` over `√(1-ρ)` tends to `(2-√2) φ(c)/√π`. -/
theorem gate_gain (c : ℝ) {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    Tendsto (fun ρ => (2 * q c ρ - q c (ρ ^ 2) - q c ρ ^ 2 / (p * (1 - p))) / √(1 - ρ))
      (𝓝[<] 1) (𝓝 ((2 - √2) * (phi c / √Real.pi))) := by
  have h := gate_limit (B := fun r => p - q c r) (κ := phi c / √Real.pi) hp0 hp1
    (by simpa using q_tendsto c)
  refine h.congr fun ρ => ?_
  have : 1 - p ≠ 0 := sub_ne_zero.2 (Ne.symm hp1)
  congr 1
  field_simp
  ring

end Quantify
