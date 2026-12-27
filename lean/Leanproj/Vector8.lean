/-
Theorem 5(b) of note/vector/vector_theory.tex, stated for squared errors: a GP on `f` with fixed
hyperparameters predicts `α + ∑ βᵢ Fᵢ`, and it matches Composite only for aligned affine rules.
-/
import Leanproj.Vector7

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace VectorH

variable {m k : ℕ}

/-- Conditional expectation given the first factor. -/
lemma condExp_fst {α Ω' : Type*} [MeasurableSpace α] [MeasurableSpace Ω'] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {ν : Measure Ω'} [IsProbabilityMeasure ν] {f : α × Ω' → ℝ}
    (hfm : Measurable f) (hf : Integrable f (ρ.prod ν)) :
    (fun q : α × Ω' => ∫ ω, f (q.1, ω) ∂ν) =ᵐ[ρ.prod ν]
      (ρ.prod ν)[f | MeasurableSpace.comap Prod.fst inferInstance] := by
  have hm : StronglyMeasurable fun x => ∫ ω, f (x, ω) ∂ν :=
    hfm.stronglyMeasurable.integral_prod_right'
  have iH : Integrable (fun q : α × Ω' => ∫ ω, f (q.1, ω) ∂ν) (ρ.prod ν) :=
    hf.integral_prod_left.comp_fst ν
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hf
    (fun _ _ _ => iH.integrableOn) ?_ ?_
  · rintro U ⟨T, -, rfl⟩ -
    rw [← Set.prod_univ, setIntegral_prod _ iH.integrableOn, setIntegral_prod _ hf.integrableOn]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul]
  · have : Measurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun q : α × Ω' => ∫ ω, f (q.1, ω) ∂ν) := hm.measurable.comp (comap_measurable Prod.fst)
    exact this.stronglyMeasurable.aestronglyMeasurable

/-! ## Consequences of a finite second moment -/

section moments

variable {g : EuclideanSpace ℝ (Fin m) → ℝ}

/-- `½ (x² u + v² / u)` bounds `|x| v`. -/
lemma young {x v u : ℝ} (hu : 0 < u) (hv : 0 ≤ v) : |x| * v ≤ x ^ 2 * u + v ^ 2 / u := by
  have h1 : 0 ≤ (|x| * u - v) ^ 2 / u := by positivity
  have h2 : (|x| * u - v) ^ 2 / u = x ^ 2 * u - 2 * (|x| * v) + v ^ 2 / u := by
    field_simp; rw [← sq_abs x]; ring
  have h3 : 0 ≤ |x| * v := by positivity
  linarith

lemma ratio (s s0 y : EuclideanSpace ℝ (Fin m)) : (Real.exp ⟪s, y⟫ * Real.exp (‖y‖ / 2) * w0 y) ^ 2 / w0 (y - s0)
    = Real.exp (‖s0‖ ^ 2 / 2) * (Real.exp ⟪(2 : ℝ) • s - s0, y⟫ * Real.exp ‖y‖ * w0 y) := by
  rw [w0_shift, div_eq_iff (by have := w0_pos y; positivity)]
  simp only [w0, ← Real.exp_add, ← Real.exp_natCast_mul]
  congr 1
  rw [inner_sub_left, inner_smul_left]
  simp only [conj_trivial, Nat.cast_ofNat]
  ring

lemma env_of_sq (hg : Measurable g) {s0 : EuclideanSpace ℝ (Fin m)}
    (h : Integrable fun y => g y ^ 2 * w0 (y - s0)) (s : EuclideanSpace ℝ (Fin m)) :
    Integrable fun y => Real.exp ⟪s, y⟫ * Real.exp (‖y‖ / 2) * (|g y| * w0 y) := by
  have hE := (integrable_env ((2 : ℝ) • s - s0)).const_mul (Real.exp (‖s0‖ ^ 2 / 2))
  refine (h.add hE).mono' (by unfold w0; fun_prop) (ae_of_all _ fun y => ?_)
  have hv : 0 ≤ Real.exp ⟪s, y⟫ * Real.exp (‖y‖ / 2) * w0 y := by
    have := w0_pos y; positivity
  have hy := young (x := g y) (w0_pos (y - s0)) hv
  rw [ratio] at hy
  rw [Real.norm_of_nonneg (by have := w0_pos y; positivity)]
  simp only [Pi.add_apply]
  calc _ = |g y| * (Real.exp ⟪s, y⟫ * Real.exp (‖y‖ / 2) * w0 y) := by ring
    _ ≤ _ := hy

lemma hint_of_sq (hg : Measurable g) {s0 : EuclideanSpace ℝ (Fin m)}
    (h : Integrable fun y => g y ^ 2 * w0 (y - s0)) (s : EuclideanSpace ℝ (Fin m)) :
    Integrable fun y => Real.exp ⟪s, y⟫ * (g y * w0 y) := by
  refine (env_of_sq hg h s).mono' (by unfold w0; fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_of_pos (w0_pos y)]
  have h1 : 1 ≤ Real.exp (‖y‖ / 2) := Real.one_le_exp (by positivity)
  have h2 : 0 ≤ Real.exp ⟪s, y⟫ * (|g y| * w0 y) := by have := w0_pos y; positivity
  nlinarith

lemma continuous_smooth_of_sq (hg : Measurable g) {s0 : EuclideanSpace ℝ (Fin m)}
    (h : Integrable fun y => g y ^ 2 * w0 (y - s0)) : Continuous (smooth g) := by
  have h1 : smooth g = fun s => Real.exp (-‖s‖ ^ 2 / 2) * ∫ z, Real.exp ⟪s, z⟫ * (g z * w0 z) :=
    funext (smooth_eq g)
  rw [h1]
  refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.2 fun s₀ => ?_)
  refine continuousAt_of_dominated
    (Eventually.of_forall fun s => (hint_of_sq hg h s).1) ?_ (env_of_sq hg h s₀)
    (ae_of_all _ fun z => by fun_prop)
  filter_upwards [Metric.closedBall_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  refine ae_of_all _ fun z => ?_
  have hs' : ‖s - s₀‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_of_pos (w0_pos z)]
  refine mul_le_mul_of_nonneg_right ?_ (by have := w0_pos z; positivity)
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : ⟪s, z⟫ = ⟪s₀, z⟫ + ⟪s - s₀, z⟫ := by rw [inner_sub_left]; ring
  have h2 := real_inner_le_norm (s - s₀) z
  nlinarith [norm_nonneg z]

end moments

/-- Gaussian average of an affine function. -/
lemma smooth_affine (a : EuclideanSpace ℝ (Fin m)) (b : ℝ) (s : EuclideanSpace ℝ (Fin m)) :
    smooth (fun y => ⟪a, y⟫ + b) s = κ₀ m * (⟪a, s⟫ + b) := by
  have hl0 : Integrable fun z : EuclideanSpace ℝ (Fin m) => ⟪a, z⟫ * w0 z := by
    refine ((integrable_env (0 : EuclideanSpace ℝ (Fin m))).const_mul ‖a‖).mono' (by unfold w0; fun_prop)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (w0_pos z), inner_zero_left, Real.exp_zero, one_mul]
    have h1 := abs_real_inner_le_norm a z
    have h2 : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
    have h3 : |⟪a, z⟫| ≤ ‖a‖ * Real.exp ‖z‖ :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    calc _ ≤ (‖a‖ * Real.exp ‖z‖) * w0 z := mul_le_mul_of_nonneg_right h3 (w0_pos z).le
      _ = _ := by ring
  have hodd : ∫ z : EuclideanSpace ℝ (Fin m), ⟪a, z⟫ * w0 z = 0 := by
    have h1 := integral_neg_eq_self (fun z : EuclideanSpace ℝ (Fin m) => ⟪a, z⟫ * w0 z) volume
    simp only [inner_neg_right, w0, norm_neg, neg_mul, integral_neg] at h1
    simp only [w0]; linarith
  have e : ∀ z : EuclideanSpace ℝ (Fin m), (⟪a, s + z⟫ + b) * w0 z = (⟪a, s⟫ + b) * w0 z + ⟪a, z⟫ * w0 z := fun z => by
    rw [inner_add_right]; ring
  simp only [smooth, e]
  rw [integral_add (integrable_w0.const_mul _) hl0, hodd, integral_const_mul, κ₀]; ring

variable {ρ : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure ρ]

/-- Composite's prediction is the Gaussian average of `g` around its posterior mean. -/
lemma pred_eq {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g) (c : EuclideanSpace ℝ (Fin m)) (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hf : MemLp (fx g c W) 2 (ρ.prod (γ₀ m))) :
    (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => (κ₀ m)⁻¹ * smooth g (pm c W q.1)) =ᵐ[ρ.prod (γ₀ m)]
      (ρ.prod (γ₀ m))[fx g c W | MeasurableSpace.comap Prod.fst inferInstance] := by
  refine EventuallyEq.trans (ae_of_all _ fun q => ?_)
    (condExp_fst (measurable_fx hg c W) (hf.integrable one_le_two))
  simp only [integral_γ₀]; rfl

/-- The prediction of a GP on `f` with fixed hyperparameters. -/
def lp (g : EuclideanSpace ℝ (Fin m) → ℝ) (α : ℝ) (β : Fin (k + 1) → ℝ) (q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  α + ∑ l, β l * g (q.1 l)

variable {g : EuclideanSpace ℝ (Fin m) → ℝ}

lemma memLp_lp (hs : ∀ l, MemLp (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => g (q.1 l)) 2 (ρ.prod (γ₀ m)))
    (α : ℝ) (β : Fin (k + 1) → ℝ) : MemLp (lp g α β) 2 (ρ.prod (γ₀ m)) :=
  (memLp_const α).add (memLp_finsetSum _ fun l _ => (hs l).const_mul (β l))

/-- The advantage of Composite over a fixed GP on `f`, in expected squared error. -/
theorem advantage_eq (hg : Measurable g) (c : EuclideanSpace ℝ (Fin m)) (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hf : MemLp (fx g c W) 2 (ρ.prod (γ₀ m)))
    (hs : ∀ l, MemLp (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => g (q.1 l)) 2 (ρ.prod (γ₀ m)))
    (α : ℝ) (β : Fin (k + 1) → ℝ) :
    ∫ q, (fx g c W q - lp g α β q) ^ 2 ∂(ρ.prod (γ₀ m))
      = ∫ q, (fx g c W q - ((ρ.prod (γ₀ m))[fx g c W |
          MeasurableSpace.comap Prod.fst inferInstance]) q) ^ 2 ∂(ρ.prod (γ₀ m))
        + ∫ q, (lp g α β q - ((ρ.prod (γ₀ m))[fx g c W |
          MeasurableSpace.comap Prod.fst inferInstance]) q) ^ 2 ∂(ρ.prod (γ₀ m)) := by
  refine Quantify.pyth (μ := ρ.prod (γ₀ m)) measurable_fst.comap_le hf (memLp_lp hs α β) ?_
  have h1 : Measurable fun z : Fin (k + 1) → EuclideanSpace ℝ (Fin m) => α + ∑ l, β l * g (z l) := by fun_prop
  exact (h1.comp (comap_measurable Prod.fst)).stronglyMeasurable

/-- **Theorem 5(b).** If some fixed GP on `f` is as good as Composite, then `g` is affine up to a
null set, `g = a · y + b`, with `a` aligned with every weight matrix. So for every other rule
Composite is strictly better than every such predictor. -/
theorem std_strict (hac : (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) ≪ ρ) (hg : Measurable g) (c : EuclideanSpace ℝ (Fin m))
    (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) {i j : Fin (k + 1)} (hij : i ≠ j)
    (hi : Function.Surjective (W i)) (hj : Function.Surjective (W j))
    (hf : MemLp (fx g c W) 2 (ρ.prod (γ₀ m)))
    (hs : ∀ l, MemLp (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => g (q.1 l)) 2 (ρ.prod (γ₀ m)))
    (α : ℝ) (β : Fin (k + 1) → ℝ)
    (heq : ∫ q, (fx g c W q - lp g α β q) ^ 2 ∂(ρ.prod (γ₀ m))
      ≤ ∫ q, (fx g c W q - ((ρ.prod (γ₀ m))[fx g c W |
          MeasurableSpace.comap Prod.fst inferInstance]) q) ^ 2 ∂(ρ.prod (γ₀ m))) :
    ∃ (a : EuclideanSpace ℝ (Fin m)) (b : ℝ), (∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g y = ⟪a, y⟫ + b) ∧
      ∀ l y, ⟪a, W l y⟫ = β l * ⟪a, y⟫ := by
  set μ := ρ.prod (γ₀ m) with hμ
  -- equality of the predictions
  have hL := memLp_lp hs α β
  have hint2 : Integrable (fun q => (lp g α β q - (μ[fx g c W |
      MeasurableSpace.comap Prod.fst inferInstance]) q) ^ 2) μ :=
    (hL.sub (Quantify.memLp_ce hf _)).integrable_sq
  have h0 : ∫ q, (lp g α β q - (μ[fx g c W |
      MeasurableSpace.comap Prod.fst inferInstance]) q) ^ 2 ∂μ = 0 := by
    have h1 := advantage_eq hg c W hf hs α β
    exact le_antisymm (by linarith) (integral_nonneg fun q => sq_nonneg _)
  have h1 : ∀ᵐ q ∂μ, (κ₀ m)⁻¹ * smooth g (pm c W q.1) = lp g α β q := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) hint2).1 h0,
      pred_eq hg c W hf] with q h1 h2
    have h3 : lp g α β q - (μ[fx g c W | MeasurableSpace.comap Prod.fst inferInstance]) q = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 h1
    rw [h2]; linarith
  have h2 : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))),
      smooth g (pm c W z) = κ₀ m * α + ∑ l, (κ₀ m * β l) * g (z l) := by
    refine hac.ae_le ?_
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with z hz
    obtain ⟨_, hz'⟩ := hz.exists
    have : (κ₀ m)⁻¹ * smooth g (pm c W z) = α + ∑ l, β l * g (z l) := hz'
    rw [inv_mul_eq_iff_eq_mul₀ κ₀_pos.ne'] at this
    rw [this, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  -- a finite second moment at one data point gives all exponential moments
  obtain ⟨s0, hs0⟩ : ∃ s0 : EuclideanSpace ℝ (Fin m), Integrable fun y => g y ^ 2 * w0 (y - s0) := by
    have hsq := hf.integrable_sq
    obtain ⟨z, hz⟩ := hsq.prod_right_ae.exists
    refine ⟨pm c W z, ?_⟩
    rw [γ₀, integrable_withDensity_iff_integrable_smul' measurable_dens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hz
    have hz2 := (hz.const_mul (κ₀ m)).comp_sub_right (pm c W z)
    refine hz2.congr (ae_of_all _ fun y => ?_)
    simp only [fx, ENNReal.toReal_ofReal (mul_nonneg (inv_pos.2 κ₀_pos).le (w0_pos _).le),
      smul_eq_mul, add_sub_cancel]
    have := (κ₀_pos (m := m)).ne'
    field_simp
  have hMc := continuous_smooth_of_sq hg hs0
  obtain ⟨a, b, hab⟩ := affine_rule hg (hint_of_sq hg hs0) hMc c W hij hi hj _ _ h2
  refine ⟨a, b, hab, ?_⟩
  -- alignment
  have hsm : ∀ s, smooth g s = κ₀ m * (⟪a, s⟫ + b) := by
    intro s
    rw [← smooth_affine a b s, smooth, smooth]
    refine integral_congr_ae ?_
    filter_upwards [(quasiMeasurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin m))) s).ae hab] with z hz
    rw [hz]
  have h3 : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))),
      ⟪a, pm c W z⟫ + b = α + ∑ l, β l * (⟪a, z l⟫ + b) := by
    have hall : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))), ∀ l, g (z l) = ⟪a, z l⟫ + b :=
      by
      refine ae_all_iff.2 fun l => ?_
      have hq := Measure.quasiMeasurePreserving_eval
        (fun _ : Fin (k + 1) => (volume : Measure (EuclideanSpace ℝ (Fin m)))) l
      exact hq.ae (p := fun y => g y = ⟪a, y⟫ + b) hab
    filter_upwards [h2, hall] with z hz hz'
    rw [hsm] at hz
    simp only [hz', mul_assoc] at hz
    rw [← Finset.mul_sum, ← mul_add] at hz
    exact mul_left_cancel₀ κ₀_pos.ne' hz
  have h4 := (Continuous.ae_eq_iff_eq volume
    (by have := continuous_pm c W; fun_prop) (by fun_prop)).1 h3
  intro l y
  have e0 := congrFun h4 0
  have e1 := congrFun h4 (Pi.single l y)
  have p1 : pm c W (Pi.single l y) = c + W l y := by
    rw [pm, Finset.sum_eq_single l (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
  have p0 : pm c W 0 = c := by simp [pm]
  have s1 : ∑ r, β r * (⟪a, (Pi.single l y : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) r⟫ + b)
      = β l * ⟪a, y⟫ + ∑ r, β r * b := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single l (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
  simp only [p0, Pi.zero_apply, inner_zero_right, zero_add] at e0
  simp only [p1, s1, inner_add_right] at e1
  linarith

/-- **Theorem 5(b), converse.** For an aligned affine rule Composite's prediction is itself of the
form `α + ∑ βᵢ Fᵢ`. -/
theorem std_converse (a : EuclideanSpace ℝ (Fin m)) (b : ℝ) (c : EuclideanSpace ℝ (Fin m)) (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (w : Fin (k + 1) → ℝ) (hal : ∀ l y, ⟪a, W l y⟫ = w l * ⟪a, y⟫)
    (hf : MemLp (fx (fun y => ⟪a, y⟫ + b) c W) 2 (ρ.prod (γ₀ m))) :
    (ρ.prod (γ₀ m))[fx (fun y => ⟪a, y⟫ + b) c W | MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[ρ.prod (γ₀ m)] lp (fun y => ⟪a, y⟫ + b) (⟪a, c⟫ + b - ∑ l, w l * b) w := by
  have hg : Measurable fun y : EuclideanSpace ℝ (Fin m) => ⟪a, y⟫ + b := by fun_prop
  refine (pred_eq hg c W hf).symm.trans (ae_of_all _ fun q => ?_)
  simp only [smooth_affine, lp]
  rw [inv_mul_cancel_left₀ κ₀_pos.ne', pm, inner_add_right, inner_sum]
  simp only [hal, mul_add, Finset.sum_add_distrib]
  ring

end VectorH
#print axioms VectorH.std_strict
#print axioms VectorH.std_converse
