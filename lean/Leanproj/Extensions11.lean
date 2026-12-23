/-
Lemma 1 of the note on an arbitrary open connected domain: the zero set of a real-analytic
function that is not identically zero on an open connected `U ⊆ ℝᵈ` is Lebesgue-null in `U`,
so all kriging weights are nonzero at almost every `x ∈ U`.
-/
import Leanproj.Extensions5
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option linter.unusedSectionVars false

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace CompositeExt

section OpenDomain

variable {d : ℕ}

/-- An analytic map of `ℝᵈ` onto the open sup-norm ball (cube) `B(x, ρ)`. -/
noncomputable def cubeMap (x : Fin d → ℝ) (ρ : ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x i + (2 * ρ / Real.pi) * Real.arctan (y i)

lemma cubeMap_contDiff (x : Fin d → ℝ) (ρ : ℝ) : ContDiff ℝ ω (cubeMap x ρ) := by
  refine contDiff_pi.2 fun i => ?_
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)))

lemma cubeMap_mem {x : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (y : Fin d → ℝ) :
    cubeMap x ρ y ∈ Metric.ball x ρ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hρ]
  intro i
  have hπ := Real.pi_pos
  have ha : |Real.arctan (y i)| < Real.pi / 2 :=
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  rw [Real.dist_eq]
  simp only [cubeMap, add_sub_cancel_left]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ρ / Real.pi)]
  calc 2 * ρ / Real.pi * |Real.arctan (y i)| < 2 * ρ / Real.pi * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left ha (by positivity)
    _ = ρ := by field_simp

lemma cubeMap_surj {x : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {z : Fin d → ℝ}
    (hz : z ∈ Metric.ball x ρ) : ∃ y, cubeMap x ρ y = z := by
  rw [Metric.mem_ball, dist_pi_lt_iff hρ] at hz
  have hπ := Real.pi_pos
  refine ⟨fun i => Real.tan ((z i - x i) * Real.pi / (2 * ρ)), funext fun i => ?_⟩
  have hi := hz i
  rw [Real.dist_eq, abs_lt] at hi
  have h1 : -(Real.pi / 2) < (z i - x i) * Real.pi / (2 * ρ) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have h2 : (z i - x i) * Real.pi / (2 * ρ) < Real.pi / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  simp only [cubeMap, Real.arctan_tan h1 h2]
  field_simp
  ring

/-- **Lemma 1, open connected domain.** -/
theorem analytic_zero_null_on {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : (Fin d → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ U)
    (h₀ : f x₀ ≠ 0) : volume ({x | f x = 0} ∩ U) = 0 := by
  have hloc : ∀ x ∈ U, ∀ ρ > 0, Metric.ball x ρ ⊆ U →
      volume ({y | f y = 0} ∩ Metric.ball x ρ) = 0 := by
    intro x hx ρ hρ hball
    have hfφ : AnalyticOnNhd ℝ (f ∘ cubeMap x ρ) univ := fun y _ =>
      (hf _ (hball (cubeMap_mem hρ y))).comp (cubeMap_contDiff x ρ).contDiffAt.analyticAt
    have hne : ∃ y, (f ∘ cubeMap x ρ) y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hz : ∀ z ∈ Metric.ball x ρ, f z = 0 := fun z hz => by
        obtain ⟨y, rfl⟩ := cubeMap_surj hρ hz; exact hcon y
      have hev : f =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (Metric.ball_mem_nhds x hρ) hz
      exact h₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hx hev hx₀)
    have hnull := analytic_zero_null d (f ∘ cubeMap x ρ) hfφ hne
    have hsub : {y | f y = 0} ∩ Metric.ball x ρ ⊆
        cubeMap x ρ '' {y | (f ∘ cubeMap x ρ) y = 0} := by
      rintro z ⟨hz, hzb⟩
      obtain ⟨y, rfl⟩ := cubeMap_surj hρ hzb
      exact ⟨y, hz, rfl⟩
    exact measure_mono_null hsub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((cubeMap_contDiff x ρ).differentiable (by simp)).differentiableOn hnull)
  have hex : ∀ x : U, ∃ ρ > 0, Metric.ball (x : Fin d → ℝ) ρ ⊆ U :=
    fun x => Metric.isOpen_iff.1 hU x x.2
  choose ρ hρ hball using hex
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => Metric.ball (x : Fin d → ℝ) (ρ x)) (fun _ => Metric.isOpen_ball)
  have hcover : U ⊆ ⋃ x ∈ T, Metric.ball (x : Fin d → ℝ) (ρ x) := by
    rw [hTU]
    intro y hy
    exact mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hρ _)⟩
  refine measure_mono_null (fun z hz => ?_) ((measure_biUnion_null_iff hTc).2
    fun x _ => hloc x x.2 (ρ x) (hρ x) (hball x))
  obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.1 (hcover hz.2)
  exact mem_iUnion₂.2 ⟨x, hxT, hz.1, hzx⟩

/-- **Lemma 1 (note, v2), as stated:** on an open connected `U` containing the design, with a
kernel analytic on `U` and an invertible Gram matrix, every kriging weight is nonzero at
almost every `x ∈ U`. -/
theorem krigW_ae_all_ne_zero_on {n : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected U) (k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (xs : Fin n → Fin d → ℝ)
    (hxs : ∀ i, xs i ∈ U) (hK : IsUnit (gram k xs).det)
    (hk : ∀ j, AnalyticOnNhd ℝ (fun x => k (xs j) x) U) :
    ∀ᵐ x ∂(volume.restrict U), ∀ i, krigW k xs x i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  rw [ae_restrict_iff' hU.measurableSet]
  have h := analytic_zero_null_on hU hUc (krigW_analytic k xs hk i) (hxs i)
    (x₀ := xs i) (by rw [krigW_at_design k xs hK i]; simp)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h
  simp only [Classical.not_imp, mem_ofPred_eq, not_not] at hx
  exact ⟨hx.2, hx.1⟩

end OpenDomain

end CompositeExt

#print axioms CompositeExt.analytic_zero_null_on
#print axioms CompositeExt.krigW_ae_all_ne_zero_on
