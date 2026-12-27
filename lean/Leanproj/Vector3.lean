/-
The flip lemma behind the gate result near a measured point (note/vector/vector_theory.tex,
Lemma "Flips"). Data `β ∈ ℝᴺ⁺¹` with a density `p`; the checks look at the coordinates `e j`.
Two perturbed copies `β + τ X` and `β + τ X'` disagree about passing with probability
`τ · ∑ⱼ ∫ p(β | βⱼ = aⱼ) 1{other checks pass} |Xⱼ - X'ⱼ| + o(τ)`.
-/
import Leanproj.Vector2

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VectorH

section Combinatorics
variable {J : Type*} [Fintype J]
open Classical in
/-- Weight of check `j` in a disagreement: disagreements are split evenly between the checks
that change. -/
noncomputable def wt (d d' : J → Prop) (j : J) : ℝ :=
  if ¬(d j ↔ d' j) ∧ ¬((∀ l, d l) ↔ ∀ l, d' l) then
    ((Finset.univ.filter fun l => ¬(d l ↔ d' l)).card : ℝ)⁻¹ else 0

open Classical in
lemma sum_wt (d d' : J → Prop) :
    ∑ j, wt d d' j = if ¬((∀ l, d l) ↔ ∀ l, d' l) then 1 else 0 := by
  by_cases h : (∀ l, d l) ↔ ∀ l, d' l
  · simp [wt, h]
  · have hne : (Finset.univ.filter fun l => ¬(d l ↔ d' l)).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
      exact h (forall_congr' fun l => not_not.1 (hcon (Finset.mem_univ l)))
    have hc : ((Finset.univ.filter fun l => ¬(d l ↔ d' l)).card : ℝ) ≠ 0 := by
      exact_mod_cast hne.card_pos.ne'
    simp only [wt, h, not_false_eq_true, and_true, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

lemma wt_nonneg (d d' : J → Prop) (j : J) : 0 ≤ wt d d' j := by
  unfold wt; split_ifs <;> positivity

lemma wt_le_one (d d' : J → Prop) (j : J) : wt d d' j ≤ 1 := by
  classical
  unfold wt; split_ifs with h
  · refine inv_le_one_of_one_le₀ ?_
    exact_mod_cast Finset.card_pos.2 ⟨j, by simpa using h.1⟩
  · exact zero_le_one

lemma wt_eq_zero {d d' : J → Prop} {j : J} (h : d j ↔ d' j) : wt d d' j = 0 := by
  simp [wt, h]

open Classical in
/-- If only check `j` can change, its weight is one exactly when it changes and the others pass. -/
lemma wt_single {d d' D : J → Prop} {j : J} (h : ∀ l, l ≠ j → (d l ↔ D l))
    (h' : ∀ l, l ≠ j → (d' l ↔ D l)) :
    wt d d' j = if ¬(d j ↔ d' j) ∧ ∀ l, l ≠ j → D l then 1 else 0 := by
  have hall : ∀ q : J → Prop, (∀ l, l ≠ j → (q l ↔ D l)) →
      ((∀ l, q l) ↔ q j ∧ ∀ l, l ≠ j → D l) := fun q hq =>
    ⟨fun hh => ⟨hh j, fun l hl => (hq l hl).1 (hh l)⟩, fun hh l => by
      by_cases hl : l = j
      · rw [hl]; exact hh.1
      · exact (hq l hl).2 (hh.2 l hl)⟩
  have hf : ¬(d j ↔ d' j) → (Finset.univ.filter fun l => ¬(d l ↔ d' l)) = {j} := by
    intro hj
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl; by_contra hne; exact hl ((h l hne).trans (h' l hne).symm)
    · rintro rfl; exact hj
  unfold wt
  have e1 := hall d h
  have e2 := hall d' h'
  by_cases h1 : d j ↔ d' j
  · simp [h1]
  · by_cases h2 : ∀ l, l ≠ j → D l
    · have h3 : ¬((∀ l, d l) ↔ ∀ l, d' l) := by rw [e1, e2]; tauto
      rw [if_pos ⟨h1, h3⟩, if_pos ⟨h1, h2⟩, hf h1]; simp
    · have h3 : (∀ l, d l) ↔ ∀ l, d' l := by rw [e1, e2]; tauto
      rw [if_neg (fun hh => hh.2 h3), if_neg (fun hh => h2 hh.2)]
end Combinatorics

variable {N : ℕ} {J : Type*} [Fintype J] {Ω' : Type*} [MeasurableSpace Ω']
  {ν : Measure Ω'} [IsProbabilityMeasure ν]

/-- Substitution `βᵢ = a - τ r`. -/
noncomputable def sub (i : Fin (N + 1)) (a τ : ℝ) (q : ℝ × ((Fin N → ℝ) × Ω')) :
    (Fin (N + 1) → ℝ) × Ω' :=
  (Fin.insertNth i (a - τ * q.1) q.2.1, q.2.2)

lemma measurable_insertNth (i : Fin (N + 1)) :
    Measurable fun p : ℝ × (Fin N → ℝ) => (Fin.insertNth i p.1 p.2 : Fin (N + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) i).symm.measurable

lemma continuous_insertNth (i : Fin (N + 1)) :
    Continuous fun p : ℝ × (Fin N → ℝ) => (Fin.insertNth i p.1 p.2 : Fin (N + 1) → ℝ) := by
  refine continuous_pi fun l => ?_
  refine Fin.succAboveCases i ?_ (fun l => ?_) l
  · simpa using continuous_fst
  · simpa [Function.comp_def] using (continuous_apply l).comp (continuous_snd (X := ℝ) (Y := Fin N → ℝ))

lemma measurable_sub (i : Fin (N + 1)) (a τ : ℝ) : Measurable (sub (Ω' := Ω') i a τ) :=
  ((measurable_insertNth i).comp (by fun_prop :
    Measurable fun q : ℝ × ((Fin N → ℝ) × Ω') => (a - τ * q.1, q.2.1))).prodMk (by fun_prop)

lemma map_line (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (volume : Measure ℝ).map (fun r => a - τ * r) = ENNReal.ofReal τ⁻¹ • volume := by
  have h1 : (fun r : ℝ => a - τ * r) = (fun r => a - r) ∘ fun r => τ * r := rfl
  have h2 : (volume : Measure ℝ).map (fun r => a - r) = volume :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) a).map_eq
  have h3 : AEMeasurable (fun r : ℝ => a - r) volume := by fun_prop
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hτ.ne',
    Measure.map_smul _ h3, h2,
    abs_of_pos (inv_pos.2 hτ)]

lemma map_sub (i : Fin (N + 1)) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ((volume : Measure ℝ).prod ((volume : Measure (Fin N → ℝ)).prod ν)).map (sub i a τ)
      = ENNReal.ofReal τ⁻¹ • ((volume : Measure (Fin (N + 1) → ℝ)).prod ν) := by
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (N + 1) => (volume : Measure ℝ)) i).symm
  rw [← volume_pi, ← volume_pi] at hmp
  have hA := (measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure (Fin N → ℝ)) ν).symm
  have hB := hmp.prod (MeasurePreserving.id ν)
  have hfac : sub (Ω' := Ω') i a τ
      = (fun q : (ℝ × (Fin N → ℝ)) × Ω' =>
          ((Fin.insertNth i q.1.1 q.1.2 : Fin (N + 1) → ℝ), q.2))
        ∘ (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin N → ℝ) (γ := Ω')).symm
        ∘ Prod.map (fun r => a - τ * r) id := rfl
  have hm1 : Measurable (fun q : (ℝ × (Fin N → ℝ)) × Ω' =>
      ((Fin.insertNth i q.1.1 q.1.2 : Fin (N + 1) → ℝ), q.2)) :=
    ((measurable_insertNth i).comp measurable_fst).prodMk measurable_snd
  have hm2 : Measurable (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin N → ℝ) (γ := Ω')).symm :=
    MeasurableEquiv.measurable _
  have hm3 : Measurable (Prod.map (fun r : ℝ => a - τ * r) (id : (Fin N → ℝ) × Ω' → _)) := by
    fun_prop
  rw [hfac, ← Measure.map_map hm1 (hm2.comp hm3), ← Measure.map_map hm2 hm3,
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, map_line a hτ, Measure.map_id,
    Measure.prod_smul_left, Measure.map_smul _ hm2.aemeasurable,
    Measure.map_smul _ hm1.aemeasurable]
  congr 1
  rw [hA.map_eq]
  exact hB.map_eq

/-- `∫ 1{exactly one of x, x' is below r} dr = |x - x'|`. -/
lemma integral_between (x x' : ℝ) :
    ∫ r, (if ¬(x < r ↔ x' < r) then (1 : ℝ) else 0) = |x - x'| := by
  have h : (fun r => if ¬(x < r ↔ x' < r) then (1 : ℝ) else 0)
      = indicator (Ioc (min x x') (max x x')) fun _ => 1 := by
    funext r
    simp only [indicator, mem_Ioc, min_lt_iff, le_max_iff]
    congr 1
    rw [eq_iff_iff]
    rcases lt_or_ge x r with h1 | h1 <;> rcases lt_or_ge x' r with h2 | h2 <;>
      simp [h1, h2, not_lt.2, not_le.2]
  rw [h, integral_indicator measurableSet_Ioc]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc]
  rw [max_sub_min_eq_abs, max_eq_left (abs_nonneg _), abs_sub_comm]

lemma integral_between_mul (A x x' : ℝ) (Q : ℝ → Prop) [DecidablePred Q]
    (hQ : ∀ r, Q r ↔ ¬(x < r ↔ x' < r)) :
    ∫ r, A * (if Q r then (1 : ℝ) else 0) = A * |x - x'| := by
  rw [integral_const_mul]
  congr 1
  rw [← integral_between x x']
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [hQ r]

/-- Assumptions on a perturbation: jointly measurable, linear growth, continuous limit. -/
structure Pert (ν : Measure Ω') (g : Ω' → ℝ) (K τ₀ : ℝ)
    (X : ℝ → (Fin (N + 1) → ℝ) → Ω' → J → ℝ) (X0 : (Fin (N + 1) → ℝ) → Ω' → J → ℝ) : Prop where
  meas : ∀ τ j, Measurable fun q : (Fin (N + 1) → ℝ) × Ω' => X τ q.1 q.2 j
  meas0 : ∀ j, Measurable fun q : (Fin (N + 1) → ℝ) × Ω' => X0 q.1 q.2 j
  growth : ∀ τ ∈ Ioo 0 τ₀, ∀ β ω j, |X τ β ω j| ≤ K * (1 + ‖β‖ + g ω)
  lim : ∀ β ω j, ∀ b : ℝ → Fin (N + 1) → ℝ, Tendsto b (𝓝[>] 0) (𝓝 β) →
    Tendsto (fun τ => X τ (b τ) ω j) (𝓝[>] 0) (𝓝 (X0 β ω j))

/-- Assumptions on the density. -/
structure Dens (p : (Fin (N + 1) → ℝ) → ℝ) (P : Fin (N + 1) → (Fin N → ℝ) → ℝ) : Prop where
  cont : Continuous p
  nonneg : ∀ β, 0 ≤ p β
  env : ∀ i t y, p (Fin.insertNth i t y) ≤ P i y
  int0 : ∀ i, Integrable (P i)
  int1 : ∀ i, Integrable fun y => ‖y‖ * P i y

lemma norm_insertNth_le (i : Fin (N + 1)) (t : ℝ) (y : Fin N → ℝ) :
    ‖(Fin.insertNth i t y : Fin (N + 1) → ℝ)‖ ≤ |t| + ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  refine Fin.succAboveCases i ?_ (fun l => ?_) l
  · simp
  · simpa using (norm_le_pi_norm y l).trans (by simp)

/-- The decision of check `j` for a perturbed copy. -/
def dec (e : J → Fin (N + 1)) (a : J → ℝ) (X : ℝ → (Fin (N + 1) → ℝ) → Ω' → J → ℝ) (τ : ℝ)
    (q : (Fin (N + 1) → ℝ) × Ω') (j : J) : Prop := q.1 (e j) + τ * X τ q.1 q.2 j ≤ a j

open Classical in
lemma measurable_wt {α : Type*} [MeasurableSpace α] {d d' : α → J → Prop}
    (hd : ∀ j, MeasurableSet {q | d q j}) (hd' : ∀ j, MeasurableSet {q | d' q j}) (j : J) :
    Measurable fun q => wt (d q) (d' q) j := by
  have hT : ∀ l, MeasurableSet {q | ¬(d q l ↔ d' q l)} := fun l => ((hd l).iff (hd' l)).compl
  have hA : MeasurableSet {q | ∀ l, d q l} := by
    simp only [ofPred_forall]; exact MeasurableSet.iInter hd
  have hA' : MeasurableSet {q | ∀ l, d' q l} := by
    simp only [ofPred_forall]; exact MeasurableSet.iInter hd'
  unfold wt
  refine Measurable.ite ((hT j).inter (hA.iff hA').compl) ?_ measurable_const
  have : (fun q => ((Finset.univ.filter fun l => ¬(d q l ↔ d' q l)).card : ℝ))
      = fun q => ∑ l, if ¬(d q l ↔ d' q l) then (1 : ℝ) else 0 := by
    funext q; rw [Finset.card_filter]; push_cast; rfl
  have hc : Measurable fun q => ((Finset.univ.filter fun l => ¬(d q l ↔ d' q l)).card : ℝ) := by
    rw [this]
    exact Finset.measurable_sum _ fun l _ => Measurable.ite (hT l) measurable_const measurable_const
  exact hc.inv

variable {p : (Fin (N + 1) → ℝ) → ℝ} {P : Fin (N + 1) → (Fin N → ℝ) → ℝ} {g : Ω' → ℝ}
  {K τ₀ : ℝ} {X X' : ℝ → (Fin (N + 1) → ℝ) → Ω' → J → ℝ}
  {X0 X0' : (Fin (N + 1) → ℝ) → Ω' → J → ℝ} {e : J → Fin (N + 1)} {a : J → ℝ}

lemma measurableSet_dec (hX : Pert ν g K τ₀ X X0) (τ : ℝ) (j : J) :
    MeasurableSet {q : (Fin (N + 1) → ℝ) × Ω' | dec e a X τ q j} :=
  measurableSet_le (by have := hX.meas τ j; fun_prop) measurable_const

open Classical in
/-- The limit of one slice. -/
noncomputable def slice (p : (Fin (N + 1) → ℝ) → ℝ) (e : J → Fin (N + 1)) (a : J → ℝ)
    (X0 X0' : (Fin (N + 1) → ℝ) → Ω' → J → ℝ) (j : J) (z : (Fin N → ℝ) × Ω') : ℝ :=
  p (Fin.insertNth (e j) (a j) z.1) *
    (if ∀ l, l ≠ j → (Fin.insertNth (e j) (a j) z.1 : Fin (N + 1) → ℝ) (e l) < a l then 1 else 0) *
    |X0 (Fin.insertNth (e j) (a j) z.1) z.2 j - X0' (Fin.insertNth (e j) (a j) z.1) z.2 j|

/-- Dominated convergence for one check. -/
theorem slice_limit (he : Function.Injective e) (hp : Dens p P) (hg0 : ∀ ω, 0 ≤ g ω)
    (hg : Integrable g ν) (hK : 0 ≤ K) (hτ₀ : 0 < τ₀)
    (hX : Pert ν g K τ₀ X X0) (hX' : Pert ν g K τ₀ X' X0') (j : J) :
    Integrable (slice p e a X0 X0' j) ((volume : Measure (Fin N → ℝ)).prod ν) ∧
    Tendsto (fun τ => τ⁻¹ * ∫ q, p q.1 * wt (dec e a X τ q) (dec e a X' τ q) j
      ∂((volume : Measure (Fin (N + 1) → ℝ)).prod ν)) (𝓝[>] 0)
      (𝓝 (∫ z, slice p e a X0 X0' j z ∂((volume : Measure (Fin N → ℝ)).prod ν))) := by
  classical
  set M := (volume : Measure (Fin N → ℝ)).prod ν with hM
  set i := e j with hi
  set β0 : (Fin N → ℝ) → Fin (N + 1) → ℝ := fun y => Fin.insertNth i (a j) y with hβ0
  have hβ0m : Measurable β0 :=
    (measurable_insertNth i).comp (measurable_const.prodMk measurable_id)
  have hP0 : ∀ y, 0 ≤ P i y := fun y => (hp.nonneg _).trans (hp.env i 0 y)
  -- the integrand after the substitution
  set F : ℝ → ℝ × ((Fin N → ℝ) × Ω') → ℝ := fun τ q =>
    p (sub i (a j) τ q).1 * wt (dec e a X τ (sub i (a j) τ q)) (dec e a X' τ (sub i (a j) τ q)) j
    with hF
  set F0 : ℝ × ((Fin N → ℝ) × Ω') → ℝ := fun q =>
    p (β0 q.2.1) * (if ∀ l, l ≠ j → β0 q.2.1 (e l) < a l then 1 else 0) *
      (if ¬(X0 (β0 q.2.1) q.2.2 j < q.1 ↔ X0' (β0 q.2.1) q.2.2 j < q.1) then 1 else 0) with hF0
  set ρ : (Fin N → ℝ) × Ω' → ℝ := fun z => 2 * K * (1 + |a j| + ‖z.1‖ + g z.2) with hρ
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => by have := hg0 z.2; simp only [hρ]; positivity
  set Bd : ℝ × ((Fin N → ℝ) × Ω') → ℝ := fun q =>
    indicator {q : ℝ × ((Fin N → ℝ) × Ω') | |q.1| ≤ ρ q.2} (fun q => P i q.2.1) q with hBd
  -- the substitution
  have hWm : ∀ τ, Measurable fun q : (Fin (N + 1) → ℝ) × Ω' =>
      p q.1 * wt (dec e a X τ q) (dec e a X' τ q) j := fun τ =>
    (hp.cont.measurable.comp measurable_fst).mul
      (measurable_wt (measurableSet_dec hX τ) (measurableSet_dec hX' τ) j)
  have hFm : ∀ τ, Measurable (F τ) := fun τ => (hWm τ).comp (measurable_sub i (a j) τ)
  have hsubst : ∀ τ, 0 < τ → τ⁻¹ * ∫ q, p q.1 * wt (dec e a X τ q) (dec e a X' τ q) j
      ∂((volume : Measure (Fin (N + 1) → ℝ)).prod ν)
      = ∫ q, F τ q ∂((volume : Measure ℝ).prod M) := by
    intro τ hτ
    have h1 := integral_map (μ := (volume : Measure ℝ).prod M)
      (measurable_sub (Ω' := Ω') i (a j) τ).aemeasurable (hWm τ).aestronglyMeasurable
    rw [map_sub i (a j) hτ, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.2 hτ).le, smul_eq_mul] at h1
    exact h1
  -- the bound is integrable
  have hgAE : AEStronglyMeasurable g ν := hg.1
  have hρint : Integrable (fun z : (Fin N → ℝ) × Ω' => 2 * ρ z * P i z.1) M := by
    have h1 := ((hp.int0 i).mul_prod (integrable_const (μ := ν) (1 : ℝ))).const_mul
      (4 * K * (1 + |a j|))
    have h2 := ((hp.int1 i).mul_prod (integrable_const (μ := ν) (1 : ℝ))).const_mul (4 * K)
    have h3 := ((hp.int0 i).mul_prod hg).const_mul (4 * K)
    refine ((h1.add h2).add h3).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, hρ]; ring
  have hρm : AEMeasurable ρ M := by
    have : AEMeasurable (fun z : (Fin N → ℝ) × Ω' => g z.2) M :=
      hgAE.aemeasurable.comp_snd
    simp only [hρ]; fun_prop
  have hBdAE : AEStronglyMeasurable Bd ((volume : Measure ℝ).prod M) := by
    have h1 : AEStronglyMeasurable (fun q : ℝ × ((Fin N → ℝ) × Ω') => P i q.2.1)
        ((volume : Measure ℝ).prod M) := ((hp.int0 i).1.comp_fst).comp_snd
    exact h1.indicator₀ (nullMeasurableSet_le (by fun_prop) hρm.comp_snd)
  have hsec : ∀ z : (Fin N → ℝ) × Ω', (fun r => Bd (r, z))
      = indicator (Icc (-ρ z) (ρ z)) fun _ => P i z.1 := by
    intro z; funext r
    simp only [hBd, indicator, mem_ofPred_eq, mem_Icc, abs_le]
  have hBdint : Integrable Bd ((volume : Measure ℝ).prod M) := by
    rw [integrable_prod_iff' hBdAE]
    constructor
    · refine ae_of_all _ fun z => ?_
      rw [hsec z]
      exact (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
    · refine hρint.congr (ae_of_all _ fun z => ?_)
      have h1 : (fun r => ‖Bd (r, z)‖) = indicator (Icc (-ρ z) (ρ z)) fun _ => P i z.1 := by
        funext r
        have := congrFun (hsec z) r
        rw [this, Real.norm_of_nonneg (indicator_nonneg (fun _ _ => hP0 _) _)]
      simp only [h1]
      rw [integral_indicator measurableSet_Icc]
      simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
        Real.volume_real_Icc]
      rw [max_eq_left (by linarith [hρ0 z])]; ring
  -- the bound holds for small `τ`
  have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ q ∂((volume : Measure ℝ).prod M), ‖F τ q‖ ≤ Bd q := by
    have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 (min τ₀ (1 / (2 * K + 1))) :=
      Ioo_mem_nhdsGT (lt_min hτ₀ (by positivity))
    filter_upwards [hsmall] with τ hτ
    refine ae_of_all _ fun q => ?_
    obtain ⟨r, y, ω⟩ := q
    have hτ1 : τ ∈ Ioo 0 τ₀ := ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
    have hτK : τ * K ≤ 1 / 2 := by
      have h1 := hτ.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith [hτ.1]
    have hFn : 0 ≤ F τ (r, y, ω) := mul_nonneg (hp.nonneg _) (wt_nonneg _ _ _)
    rw [Real.norm_of_nonneg hFn]
    by_cases hr : |r| ≤ ρ (y, ω)
    · have : Bd (r, y, ω) = P i y := by simp [hBd, hr]
      rw [this]
      calc F τ (r, y, ω) ≤ p (sub i (a j) τ (r, y, ω)).1 * 1 :=
            mul_le_mul_of_nonneg_left (wt_le_one _ _ _) (hp.nonneg _)
        _ ≤ P i y := by rw [mul_one]; exact hp.env _ _ _
    · have hB : 0 ≤ Bd (r, y, ω) := indicator_nonneg (fun q _ => hP0 _) _
      have hgr : ∀ Y Y0, Pert ν g K τ₀ (J := J) (N := N) Y Y0 →
          |Y τ (Fin.insertNth i (a j - τ * r) y) ω j| < |r| := by
        intro Y Y0 hY
        have h1 := hY.growth τ hτ1 (Fin.insertNth i (a j - τ * r) y) ω j
        have h2 := norm_insertNth_le i (a j - τ * r) y
        have h3 : |a j - τ * r| ≤ |a j| + τ * |r| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos hτ.1]
        have h4 : K * (1 + ‖(Fin.insertNth i (a j - τ * r) y : Fin (N + 1) → ℝ)‖ + g ω)
            ≤ K * (1 + (|a j| + τ * |r| + ‖y‖) + g ω) := by gcongr; linarith
        have h5 : 2 * K * (1 + |a j| + ‖y‖ + g ω) < |r| := not_le.1 hr
        have h6 : τ * K * |r| ≤ 1 / 2 * |r| := mul_le_mul_of_nonneg_right hτK (abs_nonneg r)
        nlinarith
      have hx := hgr X X0 hX
      have hx' := hgr X' X0' hX'
      have hdec : ∀ Y : ℝ → (Fin (N + 1) → ℝ) → Ω' → J → ℝ,
          dec e a Y τ (sub i (a j) τ (r, y, ω)) j ↔
            Y τ (Fin.insertNth i (a j - τ * r) y) ω j ≤ r := by
        intro Y
        simp only [dec, sub, ← hi, Fin.insertNth_apply_same]
        constructor
        · intro h; have : τ * Y τ (Fin.insertNth i (a j - τ * r) y) ω j ≤ τ * r := by linarith
          exact le_of_mul_le_mul_left this hτ.1
        · intro h; have := mul_le_mul_of_nonneg_left h hτ.1.le; linarith
      have hzero : F τ (r, y, ω) = 0 := by
        have : dec e a X τ (sub i (a j) τ (r, y, ω)) j ↔
            dec e a X' τ (sub i (a j) τ (r, y, ω)) j := by
          rw [hdec, hdec]
          rw [abs_lt] at hx hx'
          rcases le_or_gt 0 r with h0 | h0
          · rw [abs_of_nonneg h0] at hx hx'
            exact ⟨fun _ => hx'.2.le, fun _ => hx.2.le⟩
          · rw [abs_of_neg h0] at hx hx'
            constructor <;> intro h <;> linarith [hx.1, hx'.1]
        simp only [hF, wt_eq_zero this, mul_zero]
      rw [hzero]; exact hB
  -- pointwise limit almost everywhere
  have hx0m : Measurable fun z : (Fin N → ℝ) × Ω' => X0 (β0 z.1) z.2 j :=
    (hX.meas0 j).comp ((hβ0m.comp measurable_fst).prodMk measurable_snd)
  have hx0m' : Measurable fun z : (Fin N → ℝ) × Ω' => X0' (β0 z.1) z.2 j :=
    (hX'.meas0 j).comp ((hβ0m.comp measurable_fst).prodMk measurable_snd)
  have hgraph : ∀ f : (Fin N → ℝ) × Ω' → ℝ, Measurable f →
      ∀ᵐ q ∂((volume : Measure ℝ).prod M), f q.2 ≠ q.1 := by
    intro f hf
    have hs : MeasurableSet {q : ℝ × ((Fin N → ℝ) × Ω') | f q.2 = q.1} :=
      measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
    have h0 : ((volume : Measure ℝ).prod M) {q | f q.2 = q.1} = 0 := by
      rw [Measure.prod_apply_symm hs]
      refine (lintegral_congr fun z => ?_).trans lintegral_zero
      have : (fun r : ℝ => (r, z)) ⁻¹' {q : ℝ × ((Fin N → ℝ) × Ω') | f q.2 = q.1} = {f z} := by
        ext r; simp [eq_comm]
      rw [this]; simp
    rw [ae_iff]; simpa using h0
  have hoff : ∀ᵐ q ∂((volume : Measure ℝ).prod M), ∀ l, l ≠ j → β0 q.2.1 (e l) ≠ a l := by
    rw [ae_all_iff]
    intro l
    by_cases hl : l = j
    · exact ae_of_all _ fun q h => absurd hl h
    have hne : e l ≠ i := fun h => hl (he h)
    obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hne
    have h1 : ∀ᵐ y ∂(volume : Measure (Fin N → ℝ)), y l' ≠ a l :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (volume : Measure ℝ)) l').ae
        (Measure.ae_ne volume (a l))
    have h2 : ∀ᵐ q ∂((volume : Measure ℝ).prod M), q.2.1 l' ≠ a l :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h1)
    filter_upwards [h2] with q hq _
    rw [hβ0, ← hl']; simpa using hq
  have hlim : ∀ᵐ q ∂((volume : Measure ℝ).prod M), Tendsto (fun τ => F τ q) (𝓝[>] 0)
      (𝓝 (F0 q)) := by
    filter_upwards [hgraph _ hx0m, hgraph _ hx0m', hoff] with q hq hq' hqo
    obtain ⟨r, y, ω⟩ := q
    simp only at hq hq' hqo
    set b : ℝ → Fin (N + 1) → ℝ := fun τ => Fin.insertNth i (a j - τ * r) y with hb
    have hb0 : Tendsto b (𝓝[>] 0) (𝓝 (β0 y)) := by
      have hc : Continuous b := (continuous_insertNth i).comp
        (by fun_prop : Continuous fun τ : ℝ => (a j - τ * r, y))
      have : b 0 = β0 y := by simp [hb, hβ0]
      rw [← this]; exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    -- decisions of the other checks settle
    have hoth : ∀ Y Y0, Pert ν g K τ₀ (J := J) (N := N) Y Y0 → ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        ∀ l, l ≠ j → (dec e a Y τ (b τ, ω) l ↔ β0 y (e l) < a l) := by
      intro Y Y0 hY
      rw [eventually_all]
      intro l
      by_cases hl : l = j
      · exact Eventually.of_forall fun τ h => absurd hl h
      have h1 : Tendsto (fun τ => b τ (e l) + τ * Y τ (b τ) ω l) (𝓝[>] 0)
          (𝓝 (β0 y (e l) + 0 * Y0 (β0 y) ω l)) :=
        ((continuous_apply (e l)).continuousAt.tendsto.comp hb0).add
          (hid.mul (hY.lim _ ω l b hb0))
      rw [zero_mul, add_zero] at h1
      rcases lt_or_gt_of_ne (hqo l hl) with h | h
      · filter_upwards [h1.eventually_lt_const h] with τ hτ _
        exact ⟨fun _ => h, fun _ => hτ.le⟩
      · filter_upwards [h1.eventually_const_lt h] with τ hτ _
        exact ⟨fun h' => absurd h' (not_le.2 hτ), fun h' => absurd h' (not_lt.2 h.le)⟩
    -- the decision of check `j` settles
    have hown : ∀ Y Y0, Pert ν g K τ₀ (J := J) (N := N) Y Y0 → Y0 (β0 y) ω j ≠ r →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ), (dec e a Y τ (b τ, ω) j ↔ Y0 (β0 y) ω j < r) := by
      intro Y Y0 hY hne
      have h1 := hY.lim _ ω j b hb0
      have hd : ∀ τ, 0 < τ → (dec e a Y τ (b τ, ω) j ↔ Y τ (b τ) ω j ≤ r) := by
        intro τ hτ
        have hbi : b τ (e j) = a j - τ * r := by simp [hb, ← hi]
        simp only [dec, hbi]
        constructor
        · intro h; have : τ * Y τ (b τ) ω j ≤ τ * r := by linarith
          exact le_of_mul_le_mul_left this hτ
        · intro h; have := mul_le_mul_of_nonneg_left h hτ.le; linarith
      rcases lt_or_gt_of_ne hne with h | h
      · filter_upwards [h1.eventually_lt_const h, self_mem_nhdsWithin] with τ hτ hτ0
        rw [hd τ hτ0]; exact ⟨fun _ => h, fun _ => hτ.le⟩
      · filter_upwards [h1.eventually_const_lt h, self_mem_nhdsWithin] with τ hτ hτ0
        rw [hd τ hτ0]
        exact ⟨fun h' => absurd h' (not_le.2 hτ), fun h' => absurd h' (not_lt.2 h.le)⟩
    have hpt : Tendsto (fun τ => p (b τ)) (𝓝[>] 0) (𝓝 (p (β0 y))) :=
      (hp.cont.tendsto _).comp hb0
    have hfin : Tendsto (fun τ => p (b τ) *
        (if ¬(X0 (β0 y) ω j < r ↔ X0' (β0 y) ω j < r) ∧ ∀ l, l ≠ j → β0 y (e l) < a l
          then (1 : ℝ) else 0)) (𝓝[>] 0) (𝓝 (F0 (r, y, ω))) := by
      have : F0 (r, y, ω) = p (β0 y) *
          (if ¬(X0 (β0 y) ω j < r ↔ X0' (β0 y) ω j < r) ∧ ∀ l, l ≠ j → β0 y (e l) < a l
            then (1 : ℝ) else 0) := by
        simp only [hF0, ite_and, mul_assoc]
        congr 1
        split_ifs <;> simp
      rw [this]; exact hpt.mul_const _
    refine hfin.congr' ?_
    filter_upwards [hoth X X0 hX, hoth X' X0' hX', hown X X0 hX hq, hown X' X0' hX' hq']
      with τ h1 h2 h3 h4
    show _ = p (b τ) * wt (dec e a X τ (b τ, ω)) (dec e a X' τ (b τ, ω)) j
    rw [wt_single h1 h2, h3, h4]
  have hdct := tendsto_integral_filter_of_dominated_convergence Bd
    (Eventually.of_forall fun τ => (hFm τ).aestronglyMeasurable) hbound hBdint hlim
  -- integrate out `r`
  have hF0m : Measurable F0 := by
    have hoS : MeasurableSet {q : ℝ × ((Fin N → ℝ) × Ω') |
        ∀ l, l ≠ j → β0 q.2.1 (e l) < a l} := by
      simp only [ofPred_forall]
      refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => ?_
      exact measurableSet_lt ((measurable_pi_apply (e l)).comp
        (hβ0m.comp (measurable_fst.comp measurable_snd))) measurable_const
    have h1 : MeasurableSet {q : ℝ × ((Fin N → ℝ) × Ω') | X0 (β0 q.2.1) q.2.2 j < q.1} :=
      measurableSet_lt (hx0m.comp measurable_snd) measurable_fst
    have h2 : MeasurableSet {q : ℝ × ((Fin N → ℝ) × Ω') | X0' (β0 q.2.1) q.2.2 j < q.1} :=
      measurableSet_lt (hx0m'.comp measurable_snd) measurable_fst
    exact ((hp.cont.measurable.comp (hβ0m.comp (measurable_fst.comp measurable_snd))).mul
      (Measurable.ite hoS measurable_const measurable_const)).mul
      (Measurable.ite (h1.iff h2).compl measurable_const measurable_const)
  have hF0int : Integrable F0 ((volume : Measure ℝ).prod M) := by
    refine hBdint.mono' hF0m.aestronglyMeasurable ?_
    have hev : ∀ᵐ q ∂((volume : Measure ℝ).prod M), ∃ᶠ τ in 𝓝[>] (0 : ℝ), ‖F τ q‖ ≤ Bd q := by
      obtain ⟨s, hs⟩ := (𝓝[>] (0 : ℝ)).exists_seq_tendsto
      have h1 : ∀ᶠ n in atTop, ∀ᵐ q ∂((volume : Measure ℝ).prod M), ‖F (s n) q‖ ≤ Bd q :=
        hs.eventually hbound
      obtain ⟨n0, hn0⟩ := eventually_atTop.1 h1
      have h2 : ∀ᵐ q ∂((volume : Measure ℝ).prod M), ∀ n, n0 ≤ n → ‖F (s n) q‖ ≤ Bd q := by
        rw [ae_all_iff]; intro n
        by_cases hn : n0 ≤ n
        · filter_upwards [hn0 n hn] with q hq _ using hq
        · exact ae_of_all _ fun q h => absurd h hn
      filter_upwards [h2] with q hq
      exact hs.frequently ((eventually_atTop.2 ⟨n0, hq⟩).frequently)
    filter_upwards [hlim, hev] with q h1 h2
    exact le_of_tendsto_of_frequently h1.norm h2
  have hinner : ∀ z, ∫ r, F0 (r, z) = slice p e a X0 X0' j z := by
    intro z
    have h := integral_between_mul
      (p (β0 z.1) * (if ∀ l, l ≠ j → β0 z.1 (e l) < a l then 1 else 0))
      (X0 (β0 z.1) z.2 j) (X0' (β0 z.1) z.2 j)
      (fun r => ¬(X0 (β0 z.1) z.2 j < r ↔ X0' (β0 z.1) z.2 j < r)) fun r => Iff.rfl
    simp only [hF0]
    rw [slice]
    convert h using 1
  refine ⟨?_, ?_⟩
  · have h1 : Integrable (fun z => ∫ r, F0 (r, z)) M := hF0int.integral_prod_right
    have h2 : (fun z => ∫ r, F0 (r, z)) = slice p e a X0 X0' j := funext hinner
    rwa [h2] at h1
  · have hval : ∫ z, slice p e a X0 X0' j z ∂M = ∫ q, F0 q ∂((volume : Measure ℝ).prod M) := by
      rw [integral_prod_symm _ hF0int]
      exact integral_congr_ae (ae_of_all _ fun z => (hinner z).symm)
    rw [hval]
    refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hsubst τ hτ).symm

open Classical in
/-- **Flip lemma.** -/
theorem flip_limit (he : Function.Injective e) (hp : Dens p P) (hpi : Integrable p)
    (hg0 : ∀ ω, 0 ≤ g ω)
    (hg : Integrable g ν) (hK : 0 ≤ K) (hτ₀ : 0 < τ₀)
    (hX : Pert ν g K τ₀ X X0) (hX' : Pert ν g K τ₀ X' X0') :
    Tendsto (fun τ => τ⁻¹ * ∫ q, p q.1 *
        (if ¬((∀ j, dec e a X τ q j) ↔ ∀ j, dec e a X' τ q j) then 1 else 0)
      ∂((volume : Measure (Fin (N + 1) → ℝ)).prod ν)) (𝓝[>] 0)
      (𝓝 (∑ j, ∫ z, slice p e a X0 X0' j z ∂((volume : Measure (Fin N → ℝ)).prod ν))) := by
  refine (tendsto_finsetSum _ fun j _ =>
    (slice_limit (a := a) he hp hg0 hg hK hτ₀ hX hX' j).2).congr fun τ => ?_
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only
    rw [← Finset.mul_sum, sum_wt]
  · intro j _
    have h1 : Integrable (fun q : (Fin (N + 1) → ℝ) × Ω' => p q.1)
        ((volume : Measure (Fin (N + 1) → ℝ)).prod ν) := by
      simpa using hpi.mul_prod (integrable_const (μ := ν) (1 : ℝ))
    refine (h1.bdd_mul (c := 1) (measurable_wt (measurableSet_dec (e := e) (a := a) hX τ)
      (measurableSet_dec (e := e) (a := a) hX' τ) j).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)).congr (ae_of_all _ fun q => mul_comm _ _)
    rw [Real.norm_of_nonneg (wt_nonneg _ _ _)]; exact wt_le_one _ _ _

end VectorH

#print axioms VectorH.flip_limit
