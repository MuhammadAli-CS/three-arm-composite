/-
Two remaining analytic steps of the main text and appendix:
* "The channel lives on the boundary", part (iii): given that every history point passes,
  Composite's failure probability `q_H` is not almost surely constant, whereas BlackBox-Induced's
  `q_F` is a constant there;
* "Strict improvement", part (a): two different posterior laws differ at a rational threshold with
  positive probability.
-/
import Leanproj.Extensions7
import Mathlib.Probability.CDF

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped ENNReal NNReal

namespace CompositeExt

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Proposition (boundary), part (iii).** `H` are the constraint values at the design, `Y` the
constraint at the query, `q_H = P(Y > a | H)`. If the Gram matrix is positive definite, some
covariance `Cov(H_j, Y)` is nonzero and the posterior variance is positive, then `q_H` differs from
any constant `c` with positive probability on the event that every design point passes. -/
theorem boundary_iii {n : ℕ} {H : Fin n → Ω → ℝ} {Y : Ω → ℝ} (hHm : ∀ i, Measurable (H i))
    (hYm : Measurable Y) (hG : HasGaussianLaw (fun ω => (fun i => H i ω, Y ω)) μ)
    (hK : (Matrix.of fun i j => cov[H i, H j; μ]).PosDef)
    (hk : ∃ j, cov[H j, Y; μ] ≠ 0)
    (hv : 0 < Var[fun ω => Y ω - ∑ i, ((Matrix.of fun i j => cov[H i, H j; μ])⁻¹ *ᵥ
      fun j => cov[H j, Y; μ]) i * H i ω; μ]) (a c : ℝ) :
    μ {ω | (∀ i, H i ω ≤ a) ∧
      (μ[(Y ⁻¹' Ioi a).indicator (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω i => H i ω) inferInstance]) ω ≠ c} ≠ 0 := by
  have hu : IsUnit (Matrix.of fun i j => cov[H i, H j; μ]).det := hK.det_pos.ne'.isUnit
  obtain ⟨-, -, -, hlaw, hcond⟩ := gp_conditioning hHm hYm hG hu
  set K := Matrix.of fun i j => cov[H i, H j; μ] with hKdef
  set w := K⁻¹ *ᵥ fun j => cov[H j, Y; μ] with hw
  set e := fun ω => Y ω - ∑ i, w i * H i ω
  set v := (Var[e; μ]).toNNReal
  have hv0 : v ≠ 0 := by simpa [v] using hv
  have hφ := hcond ((Ioi a).indicator fun _ => (1 : ℝ)) (measurable_const.indicator measurableSet_Ioi)
    1 (fun x => by unfold Set.indicator; split_ifs <;> simp)
  -- `q_H = Q(w ⬝ H)` with `Q` strictly increasing
  let Q : ℝ → ℝ := fun s => (gaussianReal (μ[e]) v).real (Ioi (a - s))
  have hQ : ∀ s, ∫ x, (Ioi a).indicator (fun _ => (1 : ℝ)) (s + x) ∂(μ.map e) = Q s := by
    intro s
    have : (fun x => (Ioi a).indicator (fun _ => (1 : ℝ)) (s + x))
        = (Ioi (a - s)).indicator (1 : ℝ → ℝ) := by
      ext x; simp only [Set.indicator, mem_Ioi, Pi.one_apply, sub_lt_iff_lt_add']
    rw [this, integral_indicator_one measurableSet_Ioi, hlaw]
  have hQinj : StrictMono Q := by
    intro s s' h
    have hsub : Ioi (a - s) ⊆ Ioi (a - s') := Ioi_subset_Ioi (by linarith)
    have hd := measureReal_sdiff (μ := gaussianReal (μ[e]) v) hsub measurableSet_Ioi
    have hpos : 0 < (gaussianReal (μ[e]) v).real (Ioi (a - s') \ Ioi (a - s)) := by
      have hO : 0 < (volume : Measure ℝ) (Ioo (a - s') (a - s)) := by
        rw [Real.volume_Ioo]; simpa using h
      have h1 : gaussianReal (μ[e]) v (Ioo (a - s') (a - s)) ≠ 0 := fun h0 =>
        hO.ne' (gaussianReal_absolutelyContinuous' (μ[e]) hv0 h0)
      have h2 : Ioo (a - s') (a - s) ⊆ Ioi (a - s') \ Ioi (a - s) := fun x hx =>
        ⟨hx.1, not_lt.2 hx.2.le⟩
      exact ENNReal.toReal_pos (fun h0 => h1 (measure_mono_null h2 h0)) (measure_ne_top _ _)
    rw [hd] at hpos
    simp only [Q]; linarith
  intro hcon
  have hae : ∀ᵐ ω ∂μ, (∀ i, H i ω ≤ a) → Q (∑ i, w i * H i ω) = c := by
    have h1 : ∀ᵐ ω ∂μ, ¬((∀ i, H i ω ≤ a) ∧
      (μ[(Y ⁻¹' Ioi a).indicator (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω i => H i ω) inferInstance]) ω ≠ c) := by
      rw [ae_iff]; simpa using hcon
    filter_upwards [h1, hφ] with ω h1 h2 h3
    have h4 := not_not.1 fun h => h1 ⟨h3, h⟩
    rw [← hQ, ← h2]; exact h4
  -- move to Lebesgue measure on the design values
  have hvol := volume_ac_law (H := fun ω i => H i ω) hG.fst hK
  have hS : MeasurableSet {z : Fin n → ℝ | (∀ i, z i ≤ a) → Q (∑ i, w i * z i) = c} := by
    have m1 : MeasurableSet {z : Fin n → ℝ | ∀ i, z i ≤ a} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
    have m2 : MeasurableSet {z : Fin n → ℝ | Q (∑ i, w i * z i) = c} :=
      (hQinj.monotone.measurable.comp (by fun_prop)) (measurableSet_singleton c)
    have : {z : Fin n → ℝ | (∀ i, z i ≤ a) → Q (∑ i, w i * z i) = c}
        = {z | ∀ i, z i ≤ a}ᶜ ∪ {z | Q (∑ i, w i * z i) = c} := by
      ext z; simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [this]; exact m1.compl.union m2
  have hz : ∀ᵐ z ∂(volume : Measure (Fin n → ℝ)), (∀ i, z i ≤ a) → Q (∑ i, w i * z i) = c :=
    hvol.ae_le ((ae_map_iff (measurable_pi_iff.2 hHm).aemeasurable hS).2 hae)
  -- some weight is nonzero
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h; push_neg at h
    obtain ⟨j, hj⟩ := hk
    have h0 : w = 0 := funext h
    have h1 : K *ᵥ w = fun j => cov[H j, Y; μ] := by
      rw [hw, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    rw [h0, mulVec_zero] at h1
    exact hj (congrFun h1 j).symm
  -- the open set of strictly passing designs where the mean differs from the one solution
  let z₀ : Fin n → ℝ := fun _ => a - 1
  let z₁ : Fin n → ℝ := Function.update z₀ j (a - 2)
  have dif : ∑ i, w i * z₁ i ≠ ∑ i, w i * z₀ i := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i => w i * z₁ i) (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase Finset.univ (fun i => w i * z₀ i) (Finset.mem_univ j)
    have h3 : ∑ i ∈ Finset.univ.erase j, w i * z₁ i = ∑ i ∈ Finset.univ.erase j, w i * z₀ i :=
      Finset.sum_congr rfl fun i hi => by simp [z₁, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [z₁, Function.update_self] at h1
    intro h
    have h4 : w j * (a - 2) = w j * (a - 1) := by
      simp only [z₀] at h h1 h2 h3 ⊢; linarith
    have := mul_left_cancel₀ hj h4
    linarith
  obtain ⟨z, hzO, hzc⟩ : ∃ z : Fin n → ℝ, (∀ i, z i < a) ∧ Q (∑ i, w i * z i) ≠ c := by
    by_contra h; push_neg at h
    have h0 := h z₀ fun i => by simp [z₀]
    have h1 := h z₁ fun i => by
      by_cases hi : i = j
      · subst hi; simp [z₁]
      · simp [z₁, Function.update_of_ne hi, z₀]
    exact dif (hQinj.injective (h1.trans h0.symm))
  -- `{w ⬝ z' ≠ solution}` is open
  have hopen : IsOpen ({z' : Fin n → ℝ | ∀ i, z' i < a} ∩
      {z' | Q (∑ i, w i * z' i) ≠ c}) := by
    refine IsOpen.inter ?_ ?_
    · rw [setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
    · by_cases hs : ∃ s, Q s = c
      · obtain ⟨s, hs⟩ := hs
        have : {z' : Fin n → ℝ | Q (∑ i, w i * z' i) ≠ c} = {z' | ∑ i, w i * z' i ≠ s} := by
          ext z'; simp only [mem_setOf_eq, ne_eq, ← hs, hQinj.injective.eq_iff]
        rw [this]; exact isOpen_ne_fun (by fun_prop) continuous_const
      · push_neg at hs
        have : {z' : Fin n → ℝ | Q (∑ i, w i * z' i) ≠ c} = univ := by ext z'; simp [hs]
        rw [this]; exact isOpen_univ
  have hpos := hopen.measure_pos volume ⟨z, hzO, hzc⟩
  refine hpos.ne' (measure_mono_null (fun z' h => ?_) (ae_iff.1 hz))
  exact fun h' => h.2 (h' fun i => (h.1 i).le)

/-- Two probability laws on the line that agree on `(-∞, t]` for every rational `t` are equal. -/
lemma law_eq_of_rat {P P' : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : ∀ t : ℚ, P (Iic (t : ℝ)) = P' (Iic (t : ℝ))) : P = P' := by
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans
    Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat ?_ (by simp)
  intro s hs
  simp only [mem_iUnion, mem_singleton_iff] at hs
  obtain ⟨t, rfl⟩ := hs
  exact h t

/-- **Strict improvement, part (a), the existence step**: if two random laws agree at every
rational threshold almost surely, they agree almost surely. So two posteriors that differ with
positive probability differ, with positive probability, at some fixed threshold. -/
theorem exists_threshold {P P' : Ω → Measure ℝ} (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hP' : ∀ ω, IsProbabilityMeasure (P' ω)) (h : μ {ω | P ω ≠ P' ω} ≠ 0) :
    ∃ t : ℚ, μ {ω | P ω (Iic (t : ℝ)) ≠ P' ω (Iic (t : ℝ))} ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  refine h (measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hcon))
  by_contra hc
  simp only [mem_iUnion, mem_setOf_eq, not_exists, not_not] at hc
  have := hP ω
  have := hP' ω
  exact hω (law_eq_of_rat hc)

end CompositeExt

#print axioms CompositeExt.boundary_iii
#print axioms CompositeExt.exists_threshold
