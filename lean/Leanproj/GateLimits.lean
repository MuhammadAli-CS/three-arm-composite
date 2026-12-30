/-
The two limits in the gate proposition: weak correlation (`θ → 0`), then rare passes (`p → 0`).
-/
import Leanproj.GateGen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace SizeGP

open Herm Quantify

local notation "γ" => gaussianReal 0 1

/-! ## Weak correlation -/

lemma phi_deriv (x : ℝ) : HasDerivAt phi (-x * phi x) x := hasDerivAt_pdf x

lemma sq_bot : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
  have h := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
  exact h.congr fun x => neg_sq x

lemma int_mul_phi : Integrable (fun x => x * phi x) volume := by
  have h := int_poly_pdf Polynomial.X
  simp only [Polynomial.eval_X] at h
  exact h

lemma phi_bot : Tendsto phi atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => -x ^ 2 / 2) atBot atBot := by
    have h1 : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := sq_bot
    exact (tendsto_neg_atTop_atBot.comp h1).atBot_div_const (by norm_num)
  have := (Real.tendsto_exp_atBot.comp h).const_mul ((√(2 * Real.pi))⁻¹)
  rw [mul_zero] at this
  exact this.congr fun x => (phi_eq x).symm

lemma phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos 0 1 x one_ne_zero

/-- `E[ξ 1{ξ ≤ c}] = -φ(c)`. -/
lemma int_id_Iic (c : ℝ) : ∫ x, (Set.Iic c).indicator (1 : ℝ → ℝ) x * x ∂γ = -phi c := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun x => gaussianPDFReal 0 1 x • ((Set.Iic c).indicator (1 : ℝ → ℝ) x * x))
      = (Set.Iic c).indicator fun x => x * phi x := by
    ext x; by_cases h : x ≤ c <;> simp [Set.indicator, h, phi, mul_comm]
  rw [e, integral_indicator measurableSet_Iic]
  have hi := int_mul_phi
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := c) (f := fun x => -phi x)
    (f' := fun x => x * phi x) (m := 0)
    (fun x _ => by have := (phi_deriv x).neg; convert this using 1; ring) hi.integrableOn
    (by simpa using phi_bot.neg)
  rw [h, sub_zero]

/-- The indicator of a pass, as a function on `ℝ^Unit`. -/
noncomputable def ind (c : ℝ) : (Unit → ℝ) → ℝ := gate fun _ => c

lemma memLp_ind (c : ℝ) : MemLp (ind c) 2 (G Unit) := by
  refine MemLp.of_bound (measurable_gate _).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [ind, gate]; unfold Set.indicator; split_ifs <;> simp

lemma toUnit (f : ℝ → ℝ) (hf : Measurable f) : ∫ z, f (z ()) ∂(G Unit) = ∫ x, f x ∂γ := by
  have h := measurePreserving_eval (fun _ : Unit => γ) ()
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

lemma ind_eq (c : ℝ) (z : Unit → ℝ) : ind c z = (Set.Iic c).indicator 1 (z ()) := by
  rw [ind, gate_prod]; simp

lemma P_ind (c r : ℝ) (u : Unit → ℝ) : P (fun _ => r) (ind c) u = predH c r (u ()) := by
  rw [ind, P_gate]; simp

lemma c0_ind (c : ℝ) : c0 (ind c) = pp c := by
  simp only [c0, ind_eq]
  rw [toUnit _ (measurable_one.indicator measurableSet_Iic), integral_indicator_one measurableSet_Iic]
  rfl

lemma c1_ind (c : ℝ) : c1 (ind c) () = -phi c := by
  simp only [c1, ind_eq]
  rw [toUnit (fun x => (Set.Iic c).indicator (1 : ℝ → ℝ) x * x)
    ((measurable_one.indicator measurableSet_Iic).mul measurable_id), int_id_Iic]

lemma cov_ind (c r : ℝ) : ∫ u, ind c u * P (fun _ => r) (ind c) u ∂(G Unit) = Phi2 c c r := by
  simp only [ind_eq, P_ind]
  rw [toUnit (fun x => (Set.Iic c).indicator (1 : ℝ → ℝ) x * predH c r x)
    ((measurable_one.indicator measurableSet_Iic).mul (measurable_predH c r)), Phi2_eq]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : x ≤ c <;> simp [Set.indicator, h]

/-- `Φ₂(c,c;r) = Φ(c)² + r φ(c)² + O(r²)`, for either sign of `r`. -/
lemma Phi2_expand (c : ℝ) {r : ℝ} (h : |r| ≤ 1) :
    |Phi2 c c r - pp c ^ 2 - r * phi c ^ 2| ≤ r ^ 2 := by
  have hφ := memLp_ind c
  have hr : ∀ _ : Unit, |r| ≤ 1 := fun _ => h
  have hP := memLp_P hr hφ
  have hrest := memLp_rest hφ
  have hb := shrink_cov (r := fun _ : Unit => r) (R := |r|) (fun _ => le_rfl) (abs_nonneg r) h
    hrest (rest_low hφ)
  have coef : ∀ α, ∫ u, P (fun _ => r) (ind c) u * HH α u ∂(G Unit)
      = wt (fun _ => r) α * ∫ z, ind c z * HH α z ∂(G Unit) := by
    intro α
    have := co_P hr hφ α
    rw [co, co, mul_left_comm] at this
    exact mul_left_cancel₀ (inv_ne_zero (sf_pos α).ne') this
  have m0 : ∫ u, P (fun _ => r) (ind c) u ∂(G Unit) = pp c := by
    have := coef 0
    simp only [HH_zero, mul_one] at this
    rw [this, ← c0_ind c]; simp [wt, c0]
  have m1 : ∫ u, P (fun _ => r) (ind c) u * u () ∂(G Unit) = r * -phi c := by
    have := coef (Pi.single () 1)
    simp only [HH_single] at this
    rw [this, ← c1_ind c]; simp [wt, c1]
  have z0 : ∫ z, rest (ind c) z ∂(G Unit) = 0 := by
    have := rest_low hφ 0 (by simp); simpa [HH_zero] using this
  have z1 : ∫ z, rest (ind c) z * z () ∂(G Unit) = 0 := by
    have := rest_low hφ (Pi.single () 1) (by simp); simpa [HH_single] using this
  have main : ∫ u, rest (ind c) u * P (fun _ => r) (rest (ind c)) u ∂(G Unit)
      = Phi2 c c r - pp c ^ 2 - r * phi c ^ 2 := by
    have e1 : ∫ u, rest (ind c) u * P (fun _ => r) (rest (ind c)) u ∂(G Unit)
        = ∫ u, (rest (ind c) u * P (fun _ => r) (ind c) u
          - (pp c * rest (ind c) u + (-phi c * r) * (rest (ind c) u * u ()))) ∂(G Unit) := by
      refine integral_congr_ae ?_
      filter_upwards [P_rest hr hφ] with u hu
      rw [hu, c0_ind]; simp [c1_ind]; ring
    have i1 : Integrable (fun u => rest (ind c) u * P (fun _ => r) (ind c) u) (G Unit) :=
      hrest.integrable_mul hP
    have i2 := (hrest.integrable one_le_two).const_mul (pp c)
    have i3 : Integrable (fun u => (-phi c * r) * (rest (ind c) u * u ())) (G Unit) :=
      (hrest.integrable_mul (memLp_coord ())).const_mul (-phi c * r)
    have i23 : Integrable (fun u => pp c * rest (ind c) u
      + (-phi c * r) * (rest (ind c) u * u ())) (G Unit) := i2.add i3
    rw [e1, integral_sub i1 i23, integral_add i2 i3, integral_const_mul, integral_const_mul,
      z0, z1]
    have e2 : ∀ u, rest (ind c) u * P (fun _ => r) (ind c) u
        = ind c u * P (fun _ => r) (ind c) u
          - (pp c * P (fun _ => r) (ind c) u
            + (-phi c) * (P (fun _ => r) (ind c) u * u ())) := by
      intro u; rw [rest, c0_ind]; simp [c1_ind]; ring
    simp_rw [e2]
    have j1 : Integrable (fun u => ind c u * P (fun _ => r) (ind c) u) (G Unit) :=
      hφ.integrable_mul hP
    have j2 := (hP.integrable one_le_two).const_mul (pp c)
    have j3 : Integrable (fun u => (-phi c) * (P (fun _ => r) (ind c) u * u ())) (G Unit) :=
      (hP.integrable_mul (memLp_coord ())).const_mul (-phi c)
    have j23 : Integrable (fun u => pp c * P (fun _ => r) (ind c) u
      + (-phi c) * (P (fun _ => r) (ind c) u * u ())) (G Unit) := j2.add j3
    rw [integral_sub j1 j23, integral_add j2 j3, integral_const_mul, integral_const_mul,
      m0, m1, cov_ind]
    ring
  rw [main, sq_abs] at hb
  have hle : ∫ z, rest (ind c) z ^ 2 ∂(G Unit) ≤ 1 := by
    rw [rest_sq hφ]
    have : ∫ z, ind c z ^ 2 ∂(G Unit) ≤ 1 := by
      have e : ∀ z, ind c z ^ 2 = ind c z := by
        intro z; rw [ind, gate]; unfold Set.indicator; split_ifs <;> simp
      simp_rw [e]
      change c0 (ind c) ≤ 1
      rw [c0_ind]; exact (pp_lt_one c).le
    have h2 : 0 ≤ ∑ j, c1 (ind c) j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (c0 (ind c))]
  exact hb.trans (by nlinarith [sq_nonneg r])

lemma Phi2_slope (c : ℝ) :
    Tendsto (fun r => (Phi2 c c r - pp c ^ 2) / r) (𝓝[≠] 0) (𝓝 (phi c ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun r : ℝ => |r|) (𝓝[≠] 0) (𝓝 0) := by
    have := (continuous_abs (G := ℝ)).tendsto 0
    rw [abs_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  have h1 : ∀ᶠ r : ℝ in 𝓝[≠] 0, |r| ≤ 1 := (hz.eventually (ge_mem_nhds one_pos))
  filter_upwards [h1, self_mem_nhdsWithin] with r hr h0
  have h0 : r ≠ 0 := h0
  have e : (Phi2 c c r - pp c ^ 2) / r - phi c ^ 2
      = (Phi2 c c r - pp c ^ 2 - r * phi c ^ 2) / r := by field_simp
  rw [e, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, div_le_iff₀ (abs_pos.2 h0), ← pow_two,
    sq_abs]
  exact Phi2_expand c hr

/-- **Weak correlation.** One check, the same threshold at both points: the ratio of explained
variances tends to `p(1-p)/φ(Φ⁻¹(p))²` as `θ → 0`. -/
theorem ratio_limit (c : ℝ) :
    Tendsto (fun θ => (Phi2 c c (θ ^ 2) - pp c ^ 2)
        / ((Phi2 c c θ - pp c * pp c) ^ 2 / (pp c * (1 - pp c))))
      (𝓝[≠] 0) (𝓝 (pp c * (1 - pp c) / phi c ^ 2)) := by
  have hφ := (phi_pos c).ne'
  have p0 := (pp_pos c).ne'
  have p1 : 1 - pp c ≠ 0 := by have := pp_lt_one c; linarith
  have hs : Tendsto (fun θ : ℝ => θ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_pow (M := ℝ) 2).tendsto 0
      rw [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ h; exact pow_ne_zero 2 h
  have a := (Phi2_slope c).comp hs
  have b := ((Phi2_slope c).pow 2).div_const (pp c * (1 - pp c))
  have h := a.div b (by positivity)
  have e : phi c ^ 2 / ((phi c ^ 2) ^ 2 / (pp c * (1 - pp c))) = pp c * (1 - pp c) / phi c ^ 2 := by
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ h0
  have h0 : θ ≠ 0 := h0
  simp only [Function.comp, Pi.div_apply]
  rw [div_pow, div_div_eq_mul_div, div_div_eq_mul_div, div_div_eq_mul_div, ← pow_two]
  field_simp

/-! ## Rare passes -/

lemma pp_eq (c : ℝ) : pp c = ∫ x in Set.Iic c, phi x := by
  rw [pp, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
  rfl

lemma int_phi : Integrable phi volume := integrable_gaussianPDFReal 0 1

/-- Mills' ratio bounds. -/
lemma mills {c : ℝ} (hc : c < 0) :
    pp c ≤ phi c / (-c) ∧ phi c / (-c) ≤ (1 + 1 / c ^ 2) * pp c := by
  have hi := int_mul_phi
  have hx : ∫ x in Set.Iic c, x * phi x = -phi c := by
    have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := c) (f := fun x => -phi x)
      (f' := fun x => x * phi x) (m := 0)
      (fun x _ => by have := (phi_deriv x).neg; convert this using 1; ring) hi.integrableOn
      (by simpa using phi_bot.neg)
    rw [h, sub_zero]
  constructor
  · rw [le_div_iff₀ (by linarith), pp_eq, ← integral_mul_const]
    have : phi c = ∫ x in Set.Iic c, -(x * phi x) := by rw [integral_neg, hx, neg_neg]
    rw [this]
    refine setIntegral_mono_on (int_phi.integrableOn.mul_const _) hi.neg.integrableOn
      measurableSet_Iic fun x h => ?_
    have := phi_pos x
    have h : x ≤ c := h
    nlinarith
  · have bd : ∀ x ∈ Set.Iic c, phi x + phi x / x ^ 2 ≤ (1 + 1 / c ^ 2) * phi x := by
      intro x h
      have h : x ≤ c := h
      have h1 : 1 / x ^ 2 ≤ 1 / c ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_neg hc) (by nlinarith)
      have := phi_pos x
      calc _ = (1 + 1 / x ^ 2) * phi x := by ring
        _ ≤ _ := by gcongr
    have i1 : IntegrableOn (fun x => phi x + phi x / x ^ 2) (Set.Iic c) := by
      refine Integrable.mono' (g := fun x => (1 + 1 / c ^ 2) * phi x)
        (int_phi.integrableOn.const_mul _)
        (Measurable.aestronglyMeasurable (by have := continuous_phi.measurable; fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x h
      have := phi_pos x
      rw [Real.norm_of_nonneg (by positivity)]; exact bd x h
    have ht : Tendsto (fun x : ℝ => phi x * (-x)⁻¹) atBot (𝓝 0) := by
      have := phi_bot.mul (tendsto_neg_atBot_atTop.inv_tendsto_atTop (α := ℝ))
      simpa using this
    have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := c) (f := fun x => phi x * (-x)⁻¹)
      (f' := fun x => phi x + phi x / x ^ 2) (m := 0) (fun x hx => by
        have hx0 : x ≠ 0 := by have : x ≤ c := hx; linarith
        have d := (phi_deriv x).mul ((hasDerivAt_neg x).inv (neg_ne_zero.2 hx0))
        convert d using 1
        rw [show (Neg.neg⁻¹ : ℝ → ℝ) x = (-x)⁻¹ from rfl]
        field_simp) i1 ht
    rw [sub_zero] at h
    rw [div_eq_mul_inv, ← h, pp_eq, ← integral_const_mul]
    exact setIntegral_mono_on i1 (int_phi.integrableOn.const_mul _) measurableSet_Iic bd

lemma mills_tendsto : Tendsto (fun c => pp c * (-c) / phi c) atBot (𝓝 1) := by
  have hl : Tendsto (fun c : ℝ => (1 + 1 / c ^ 2)⁻¹) atBot (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => x ^ 2) atBot atTop :=
      sq_bot
    have := (h1.inv_tendsto_atTop.const_add 1).inv₀ (by norm_num)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_lt_atBot 0] with c hc
    have h := (mills hc).2
    have := phi_pos c
    have hc' : 0 < -c := by linarith
    rw [div_le_iff₀ hc'] at h
    rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div this]
    linarith
  · filter_upwards [eventually_lt_atBot 0] with c hc
    have h := (mills hc).1
    rw [le_div_iff₀ (by linarith)] at h
    exact (div_le_one (phi_pos c)).2 h

lemma log_tendsto : Tendsto (fun c => 2 * Real.log (1 / pp c) / c ^ 2) atBot (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2) atBot atTop :=
    sq_bot
  have hi := h1.inv_tendsto_atTop
  have a := ((Real.continuousAt_log one_ne_zero).tendsto.comp mills_tendsto)
  rw [Real.log_one] at a
  have b : Tendsto (fun c : ℝ => Real.log (-c) / c ^ 2) atBot (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_neg_atBot_atTop
    have h2 := this.mul (tendsto_neg_atBot_atTop.inv_tendsto_atTop (α := ℝ))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with c hc
    have : c ≠ 0 := hc.ne
    simp only [Function.comp, id, Pi.inv_apply]; field_simp
  have t := (((tendsto_const_nhds (x := (1 : ℝ))).add (b.const_mul 2)).sub
    ((a.mul hi).const_mul 2)).add ((hi.const_mul (2 * Real.log (√(2 * Real.pi)))))
  simp only [mul_zero, add_zero, sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with c hc
  have hc' : 0 < -c := by linarith
  have hp := pp_pos c
  have hφ := phi_pos c
  have hc0 : c ≠ 0 := hc.ne
  have e1 : Real.log (pp c * (-c) / phi c) = Real.log (pp c) + Real.log (-c) - Real.log (phi c) := by
    rw [Real.log_div (by positivity) hφ.ne', Real.log_mul hp.ne' hc'.ne']
  have e2 : Real.log (phi c) = -Real.log (√(2 * Real.pi)) - c ^ 2 / 2 := by
    rw [phi_eq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring
  simp only [Function.comp, Pi.inv_apply]
  rw [e1, e2, one_div, Real.log_inv]
  field_simp
  ring

lemma pp_bot : Tendsto pp atBot (𝓝 0) := by
  have h := phi_bot.mul (tendsto_neg_atBot_atTop.inv_tendsto_atTop (α := ℝ))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun c => (pp_pos c).le) ?_
  filter_upwards [eventually_lt_atBot 0] with c hc
  simpa [div_eq_mul_inv] using (mills hc).1

/-- **Rare passes**: `p(1-p)/φ(Φ⁻¹(p))² ~ 1/(2 p log(1/p))` as `p → 0`; here `p = Φ(c)`,
`c → -∞`. -/
theorem rare_limit :
    Tendsto (fun c => (pp c * (1 - pp c) / phi c ^ 2) / (1 / (2 * pp c * Real.log (1 / pp c))))
      atBot (𝓝 1) := by
  have h := ((mills_tendsto.pow 2).mul log_tendsto).mul (pp_bot.const_sub 1)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with c hc
  have hc0 : c ≠ 0 := hc.ne
  have hφ := (phi_pos c).ne'
  simp only [one_div, Real.log_inv]
  field_simp

end SizeGP

#print axioms SizeGP.gate_composite
#print axioms SizeGP.gate_formula
#print axioms SizeGP.ratio_limit
#print axioms SizeGP.rare_limit
