/-
Proposition 4 of note/vector/vector_theory.tex: seeing `h` can make expected improvement (EI) worse.
Three unevaluated points `A, B, C`, one common initial observation, two evaluations left, true prior.
`ω = (z, y)` are two independent standard normals.
-/
import Leanproj.QuantifyGate

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace EIex

/-- Unevaluated points. -/
inductive Pt | A | B | C
  deriving DecidableEq

instance : Fintype Pt := ⟨{Pt.A, Pt.B, Pt.C}, fun p => by cases p <;> simp⟩
instance : MeasurableSpace Pt := ⊤
instance : DiscreteMeasurableSpace Pt := ⟨fun _ => trivial⟩

local notation "γ" => gaussianReal 0 1

/-- `φ(0)`, the expected improvement at `A`. -/
noncomputable def c0 : ℝ := (√(2 * Real.pi))⁻¹

/-- The value at `B`: mean `c0 - s`, standard deviation `s`. -/
noncomputable def fB (s y : ℝ) : ℝ := c0 - s + s * y

/-- The rule is `g(y₁, y₂) = y₁`: this is `f = h₁` at the unevaluated points. -/
noncomputable def val (κ s : ℝ) : Pt → ℝ × ℝ → ℝ
  | .A, ω => ω.1
  | .B, ω => fB s ω.2
  | .C, ω => -κ * ω.1

/-- The two measurements. `none` is the point observed at the start: its score is `0`, and its second
measurement is the value at `B`. Every coordinate is affine in `ω`, so `h` is a Gaussian process. -/
noncomputable def h (κ s : ℝ) : Option Pt → ℝ × ℝ → ℝ × ℝ
  | none, ω => (0, fB s ω.2)
  | some p, ω => (val κ s p ω, 0)

section policies
variable {O : Type*} [MeasurableSpace O]

/-- Best value after the first evaluation; the initial score is `0`. -/
noncomputable def best (κ s : ℝ) (obs : Option Pt → ℝ × ℝ → O) (π₁ : O → Pt) (ω : ℝ × ℝ) : ℝ :=
  max 0 (val κ s (π₁ (obs none ω)) ω)

/-- The second point, chosen from everything observed so far. -/
def second (obs : Option Pt → ℝ × ℝ → O) (π₁ : O → Pt) (π₂ : O → O → Pt) (ω : ℝ × ℝ) : Pt :=
  π₂ (obs none ω) (obs (some (π₁ (obs none ω))) ω)

/-- `(π₁, π₂)` is an EI run for the observations `obs`: each point has the largest expected
improvement over the current best among all choices based on the same observations. (For finitely many
points this is the same as maximizing the conditional expected improvement almost surely.) -/
structure IsEI (κ s : ℝ) (obs : Option Pt → ℝ × ℝ → O) (π₁ : O → Pt) (π₂ : O → O → Pt) : Prop where
  m1 : Measurable π₁
  m2 : Measurable (Function.uncurry π₂)
  g1 : ∀ π : O → Pt, Measurable π →
    ∫ ω, max 0 (val κ s (π (obs none ω)) ω) ∂((γ).prod γ)
      ≤ ∫ ω, max 0 (val κ s (π₁ (obs none ω)) ω) ∂((γ).prod γ)
  g2 : ∀ π : O → O → Pt, Measurable (Function.uncurry π) →
    ∫ ω, max 0 (val κ s (second obs π₁ π ω) ω - best κ s obs π₁ ω) ∂((γ).prod γ)
      ≤ ∫ ω, max 0 (val κ s (second obs π₁ π₂ ω) ω - best κ s obs π₁ ω) ∂((γ).prod γ)

/-- Expected final best value. -/
noncomputable def final (κ s : ℝ) (obs : Option Pt → ℝ × ℝ → O) (π₁ : O → Pt) (π₂ : O → O → Pt) : ℝ :=
  ∫ ω, max (best κ s obs π₁ ω) (val κ s (second obs π₁ π₂ ω) ω) ∂((γ).prod γ)

end policies

/-! ## Preparations -/

lemma c0_pos : 0 < c0 := by unfold c0; positivity

lemma c0_lt_one : c0 < 1 := by
  unfold c0
  refine inv_lt_one_of_one_lt₀ ?_
  rw [Real.lt_sqrt (by norm_num)]
  nlinarith [Real.two_le_pi]

lemma int_id : Integrable (fun x : ℝ => x) γ := (memLp_id_gaussianReal 1).integrable le_rfl

lemma int_max (a : ℝ) : Integrable (fun x : ℝ => max a x) γ := (integrable_const a).sup int_id

lemma mean_pos : ∫ x, max 0 x ∂γ = c0 := by
  have : (fun x : ℝ => max 0 x) = fun x => max x 0 := funext fun x => max_comm _ _
  rw [this, Quantify.mean_pos_part, c0]

lemma neg_symm (F : ℝ → ℝ) (hF : Measurable F) : ∫ x, F (-x) ∂γ = ∫ x, F x ∂γ := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  conv_rhs => rw [← h]
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable]

variable {κ s : ℝ}

/-- Envelope for all values. -/
noncomputable def env (s : ℝ) (ω : ℝ × ℝ) : ℝ := |ω.1| + |fB s ω.2|

lemma int_env : Integrable (env s) ((γ).prod γ) := by
  have h1 : Integrable (fun x : ℝ => |x|) γ := int_id.abs
  have h2 : Integrable (fun y : ℝ => |fB s y|) γ :=
    ((integrable_const _).add (int_id.const_mul s)).abs
  exact (h1.comp_fst γ).add (h2.comp_snd γ)

lemma val_le (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (p : Pt) (ω : ℝ × ℝ) : |val κ s p ω| ≤ env s ω := by
  have a1 := abs_nonneg ω.1
  have a2 := abs_nonneg (fB s ω.2)
  cases p <;> simp only [val, env]
  · linarith
  · linarith
  · rw [abs_mul, abs_neg, abs_of_nonneg h0]; nlinarith

lemma meas_fB : Measurable (fB s) := by unfold fB; fun_prop

lemma meas_val (p : Pt) : Measurable (val κ s p) := by
  cases p
  · exact measurable_fst
  · exact meas_fB.comp measurable_snd
  · exact measurable_fst.const_mul _

lemma meas_sel {σ : ℝ × ℝ → Pt} (hσ : Measurable σ) : Measurable fun ω => val κ s (σ ω) ω := by
  have : (fun ω => val κ s (σ ω) ω) = fun ω => if σ ω = .A then val κ s .A ω
      else if σ ω = .B then val κ s .B ω else val κ s .C ω := by
    funext ω; cases h : σ ω <;> simp
  rw [this]
  exact Measurable.ite (hσ (measurableSet_singleton _)) (meas_val _)
    (Measurable.ite (hσ (measurableSet_singleton _)) (meas_val _) (meas_val _))

lemma int_of_env {F : ℝ × ℝ → ℝ} (hF : Measurable F) (hb : ∀ ω, |F ω| ≤ 2 * env s ω) :
    Integrable F ((γ).prod γ) :=
  (int_env.const_mul 2).mono' hF.aestronglyMeasurable (ae_of_all _ hb)

lemma env_nonneg (ω : ℝ × ℝ) : 0 ≤ env s ω := by unfold env; positivity

lemma max_bd {a b e : ℝ} (ha : |a| ≤ e) (hb : |b| ≤ e) : |max a b| ≤ e := by
  rw [abs_le] at *
  exact ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hb.2⟩

section generic
variable {O : Type*} [MeasurableSpace O] {obs : Option Pt → ℝ × ℝ → O} {π₁ : O → Pt}
  {π₂ : O → O → Pt}

lemma meas_second (hobs : ∀ p, Measurable (obs p)) (h1 : Measurable π₁)
    (h2 : Measurable (Function.uncurry π₂)) : Measurable (second obs π₁ π₂) := by
  have h3 : Measurable fun ω => obs (some (π₁ (obs none ω))) ω := by
    have h4 : Measurable fun ω => π₁ (obs none ω) := h1.comp (hobs none)
    intro S hS
    have : (fun ω => obs (some (π₁ (obs none ω))) ω) ⁻¹' S
        = ⋃ p : Pt, ((fun ω => π₁ (obs none ω)) ⁻¹' {p}) ∩ (obs (some p) ⁻¹' S) := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun p => (h4 (measurableSet_singleton _)).inter (hobs _ hS)
  exact h2.comp ((hobs none).prodMk h3)

lemma best_bd (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (ω : ℝ × ℝ) : |best κ s obs π₁ ω| ≤ env s ω :=
  max_bd (by simpa using env_nonneg ω) (val_le h0 h1 _ _)

lemma meas_best (hobs : ∀ p, Measurable (obs p)) (h1 : Measurable π₁) :
    Measurable (best κ s obs π₁) := measurable_const.max (meas_sel (h1.comp (hobs none)))

lemma int_final (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hobs : ∀ p, Measurable (obs p)) (hm1 : Measurable π₁)
    (hm2 : Measurable (Function.uncurry π₂)) :
    Integrable (fun ω => max (best κ s obs π₁ ω) (val κ s (second obs π₁ π₂ ω) ω)) ((γ).prod γ) := by
  refine int_of_env (s := s) ((meas_best hobs hm1).max (meas_sel (meas_second hobs hm1 hm2)))
    fun ω => ?_
  have := max_bd (best_bd (obs := obs) (π₁ := π₁) (s := s) h0 h1 ω)
    (val_le (s := s) h0 h1 (second obs π₁ π₂ ω) ω)
  linarith [env_nonneg (s := s) ω]

/-- EI is optimal for the last evaluation: no other second choice has a larger final value. -/
lemma last_step (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hobs : ∀ p, Measurable (obs p))
    (hE : IsEI κ s obs π₁ π₂) {π : O → O → Pt} (hπ : Measurable (Function.uncurry π)) :
    final κ s obs π₁ π ≤ final κ s obs π₁ π₂ := by
  have key : ∀ {π : O → O → Pt}, Measurable (Function.uncurry π) →
      final κ s obs π₁ π = ∫ ω, best κ s obs π₁ ω ∂((γ).prod γ)
        + ∫ ω, max 0 (val κ s (second obs π₁ π ω) ω - best κ s obs π₁ ω) ∂((γ).prod γ) := by
    intro π hπ
    have ib : Integrable (best κ s obs π₁) ((γ).prod γ) :=
      int_of_env (s := s) (meas_best hobs hE.m1) fun ω => by
        linarith [best_bd (obs := obs) (π₁ := π₁) (s := s) h0 h1 ω, env_nonneg (s := s) ω]
    have im := (int_final (s := s) h0 h1 hobs hE.m1 hπ).sub ib
    have e : ∀ ω, max 0 (val κ s (second obs π₁ π ω) ω - best κ s obs π₁ ω)
        = max (best κ s obs π₁ ω) (val κ s (second obs π₁ π ω) ω) - best κ s obs π₁ ω := fun ω => by
      rw [← max_sub_sub_right, sub_self]
    simp_rw [e]
    rw [integral_sub (int_final (s := s) h0 h1 hobs hE.m1 hπ) ib, final]; ring
  rw [key hπ, key hE.m2]
  linarith [hE.g2 π hπ]

lemma int_gain (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hobs : ∀ p, Measurable (obs p)) (hm1 : Measurable π₁)
    (hm2 : Measurable (Function.uncurry π₂)) :
    Integrable (fun ω => max 0 (val κ s (second obs π₁ π₂ ω) ω - best κ s obs π₁ ω))
      ((γ).prod γ) := by
  refine int_of_env (s := s) (measurable_const.max ((meas_sel (meas_second hobs hm1 hm2)).sub
    (meas_best hobs hm1))) fun ω => ?_
  have a1 := abs_le.1 (best_bd (obs := obs) (π₁ := π₁) (s := s) h0 h1 ω)
  have a2 := abs_le.1 (val_le (s := s) h0 h1 (second obs π₁ π₂ ω) ω)
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (by linarith [env_nonneg (s := s) ω]) (by linarith [a1.1, a2.2])

lemma int_first (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hobs : ∀ p, Measurable (obs p)) (hm1 : Measurable π₁) :
    Integrable (fun ω => max 0 (val κ s (π₁ (obs none ω)) ω)) ((γ).prod γ) :=
  int_of_env (s := s) (meas_best hobs hm1) fun ω => by
    have := best_bd (obs := obs) (π₁ := π₁) (s := s) h0 h1 ω
    unfold best at this
    linarith [env_nonneg (s := s) ω]

end generic

lemma meas_h (p : Option Pt) : Measurable (h κ s p) := by
  cases p with
  | none => exact measurable_const.prodMk (meas_fB.comp measurable_snd)
  | some p => exact (meas_val p).prodMk measurable_const

/-! ## EI that sees only the scores -/

lemma eB_lt (hs : 0 < s) (hs1 : s < c0) : ∫ y, max 0 (fB s y) ∂γ < c0 := by
  have i1 : Integrable (fun y : ℝ => (c0 - s) + s * max 0 y) γ :=
    (integrable_const _).add ((int_max 0).const_mul s)
  have i0 : Integrable (fun y : ℝ => max 0 (fB s y)) γ :=
    (integrable_const _).sup ((integrable_const _).add (int_id.const_mul s))
  have h1 : ∫ y, max 0 (fB s y) ∂γ ≤ ∫ y, ((c0 - s) + s * max 0 y) ∂γ := by
    refine integral_mono i0 i1 fun y => max_le ?_ ?_
    · have : 0 ≤ s * max 0 y := mul_nonneg hs.le (le_max_left _ _)
      show 0 ≤ (c0 - s) + s * max 0 y
      linarith
    · have : s * y ≤ s * max 0 y := mul_le_mul_of_nonneg_left (le_max_right _ _) hs.le
      show fB s y ≤ (c0 - s) + s * max 0 y
      unfold fB; linarith
  rw [integral_add (integrable_const _) ((int_max 0).const_mul s), integral_const_mul, mean_pos] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  nlinarith [c0_lt_one]

lemma mean_C (h0 : 0 ≤ κ) : ∫ x, max 0 (-κ * x) ∂γ = κ * c0 := by
  have e : ∀ x : ℝ, max 0 (-κ * x) = κ * max 0 (-x) := fun x => by
    rw [mul_max_of_nonneg _ _ h0]; simp
  simp_rw [e]
  rw [integral_const_mul, neg_symm (fun x => max 0 x) (by fun_prop), mean_pos]

lemma mean_fB : ∫ y, fB s y ∂γ = c0 - s := by
  unfold fB
  rw [integral_add (integrable_const _) (int_id.const_mul s), integral_const_mul,
    integral_id_gaussianReal]
  simp

lemma int_fB : Integrable (fB s) γ := (integrable_const _).add (int_id.const_mul s)

/-- Lower bound for EI given the scores. -/
theorem score_lower (h0 : 0 < κ) (h1 : κ < 1) (hs : 0 < s) (hs1 : s < c0)
    {π₁ : ℝ → Pt} {π₂ : ℝ → ℝ → Pt} (hE : IsEI κ s (fun p ω => (h κ s p ω).1) π₁ π₂) :
    κ * ∫ z, max |z| (c0 - s) ∂γ ≤ final κ s (fun p ω => (h κ s p ω).1) π₁ π₂ := by
  have hobs : ∀ p, Measurable fun ω => (h κ s p ω).1 := fun p => measurable_fst.comp (meas_h p)
  -- the first point is `A`
  have hA : π₁ 0 = .A := by
    have h2 := hE.g1 (fun _ => .A) measurable_const
    have e1 : ∫ ω : ℝ × ℝ, max 0 (val κ s .A ω) ∂((γ).prod γ) = c0 := by
      simp only [val]
      rw [integral_fun_fst (f := fun z : ℝ => max 0 z), mean_pos]; simp
    rw [e1] at h2
    have h3 : c0 ≤ ∫ ω : ℝ × ℝ, max 0 (val κ s (π₁ 0) ω) ∂((γ).prod γ) := h2
    cases hp : π₁ 0 with
    | A => rfl
    | B =>
      rw [hp] at h3
      simp only [val] at h3
      rw [integral_fun_snd (f := fun y : ℝ => max 0 (fB s y))] at h3
      simp only [probReal_univ, one_smul] at h3
      exact absurd h3 (not_le.2 (eB_lt hs hs1))
    | C =>
      rw [hp] at h3
      simp only [val] at h3
      rw [integral_fun_fst (f := fun z : ℝ => max 0 (-κ * z)), mean_C h0.le] at h3
      simp only [probReal_univ, one_smul] at h3
      nlinarith [c0_pos]
  set b := c0 - s with hb
  have hbpos : 0 < b := by rw [hb]; linarith
  -- a simple second choice
  classical
  let π : ℝ → ℝ → Pt := fun _ v => if v < 0 ∧ b ≤ -κ * v then .C else .B
  have hπ : Measurable (Function.uncurry π) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_le measurable_const (measurable_snd.const_mul _))
  refine le_trans ?_ (last_step h0.le h1.le hobs hE hπ)
  have hsec : ∀ ω : ℝ × ℝ, second (fun p ω => (h κ s p ω).1) π₁ π ω
      = if ω.1 < 0 ∧ b ≤ -κ * ω.1 then .C else .B := by
    intro ω
    have : π₁ ((h κ s none ω).1) = .A := hA
    simp only [second, this, π]
    rfl
  have hbest : ∀ ω : ℝ × ℝ, best κ s (fun p ω => (h κ s p ω).1) π₁ ω = max 0 ω.1 := by
    intro ω
    have : π₁ ((h κ s none ω).1) = .A := hA
    simp only [best, this, val]
  have hi := int_final (s := s) h0.le h1.le hobs hE.m1 hπ
  rw [final, integral_prod _ hi, ← integral_const_mul]
  have iabs : Integrable (fun z : ℝ => κ * max |z| b) γ :=
    (int_id.abs.sup (integrable_const b)).const_mul κ
  refine integral_mono iabs hi.integral_prod_left fun z => ?_
  simp only [hsec, hbest]
  by_cases hz : z < 0 ∧ b ≤ -κ * z
  · simp only [hz, and_self, ite_true, val, integral_const, probReal_univ, one_smul]
    rw [abs_of_neg hz.1]
    refine le_trans ?_ (le_max_right _ _)
    rw [mul_max_of_nonneg _ _ h0.le]
    exact max_le (by linarith) (by nlinarith [hz.2])
  · simp only [hz, ite_false, val]
    have hj : max (max 0 z) b ≤ ∫ y, max (max 0 z) (fB s y) ∂γ := by
      have i2 : Integrable (fun y => max (max 0 z) (fB s y)) γ := (integrable_const _).sup int_fB
      refine max_le ?_ ?_
      · calc max 0 z = ∫ _y : ℝ, max 0 z ∂γ := by simp
          _ ≤ _ := integral_mono (integrable_const _) i2 fun y => le_max_left _ _
      · calc b = ∫ y, fB s y ∂γ := mean_fB.symm
          _ ≤ _ := integral_mono int_fB i2 fun y => le_max_right _ _
    refine le_trans ?_ hj
    rw [mul_max_of_nonneg _ _ h0.le]
    have hκb : κ * b ≤ b := by nlinarith
    rcases le_or_gt 0 z with h2 | h2
    · rw [abs_of_nonneg h2, max_eq_right h2]
      exact max_le_max (by nlinarith) hκb
    · have h3 : -κ * z < b := by
        by_contra h4; exact hz ⟨h2, not_lt.1 h4⟩
      rw [abs_of_neg h2]
      exact (max_le (by linarith) hκb).trans (le_max_right _ _)

/-! ## EI that sees `h` -/

lemma slice_int {F : ℝ × ℝ → ℝ} (hF : Integrable F ((γ).prod γ)) :
    ∫ ω, F ω ∂((γ).prod γ) = ∫ y, ∫ z, F (z, y) ∂γ ∂γ := integral_prod_symm _ hF

lemma maxle (h0 : 0 < κ) (h1 : κ < 1) {b : ℝ} (hb : 0 ≤ b) (z : ℝ) : max b (κ * z) ≤ max b z := by
  refine max_le (le_max_left _ _) ?_
  rcases le_total 0 z with h | h
  · exact (by nlinarith : κ * z ≤ z).trans (le_max_right _ _)
  · exact (by nlinarith : κ * z ≤ b).trans (le_max_left _ _)

/-- Upper bound for EI given `h`. -/
theorem h_upper (h0 : 0 < κ) (h1 : κ < 1) (hs : 0 < s) (hs1 : s < c0)
    {π₁ : ℝ × ℝ → Pt} {π₂ : ℝ × ℝ → ℝ × ℝ → Pt} (hE : IsEI κ s (h κ s) π₁ π₂) :
    final κ s (h κ s) π₁ π₂ ≤ ∫ z, max |z| c0 ∂γ
      - (γ).real (Ioi 1) * (∫ z, max |z| c0 ∂γ - ∫ z, max c0 z ∂γ) + s * c0 := by
  classical
  have hB : ∀ y, 1 < y → c0 < fB s y := fun y hy => by unfold fB; nlinarith
  have hB' : ∀ y, ¬1 < y → fB s y ≤ c0 := fun y hy => by unfold fB; nlinarith [not_lt.1 hy]
  let P1 : ℝ → Pt := fun y => π₁ (0, fB s y)
  -- after a sure improvement is visible, EI takes it
  have hfirst : ∀ᵐ y ∂γ, 1 < y → P1 y = .B := by
    let π : ℝ × ℝ → Pt := fun u => if c0 < u.2 then .B else π₁ u
    have hπ : Measurable π :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const hE.m1
    have hsel : ∀ {σ : ℝ × ℝ → Pt}, Measurable σ →
        Integrable (fun ω => max 0 (val κ s (σ (h κ s none ω)) ω)) ((γ).prod γ) := by
      intro σ hσ
      refine int_of_env (s := s) (measurable_const.max (meas_sel (hσ.comp (meas_h none)))) fun ω => ?_
      have := max_bd (a := 0) (by simpa using env_nonneg (s := s) ω)
        (val_le (s := s) h0.le h1.le (σ (h κ s none ω)) ω)
      linarith [env_nonneg (s := s) ω]
    have i1 := hsel hπ
    have i2 := hsel hE.m1
    have h2 := hE.g1 π hπ
    have h3 : ∫ ω, (max 0 (val κ s (π (h κ s none ω)) ω)
        - max 0 (val κ s (π₁ (h κ s none ω)) ω)) ∂((γ).prod γ) ≤ 0 := by
      rw [integral_sub i1 i2]; linarith
    have i12 : Integrable (fun ω => max 0 (val κ s (π (h κ s none ω)) ω)
        - max 0 (val κ s (π₁ (h κ s none ω)) ω)) ((γ).prod γ) := i1.sub i2
    rw [slice_int i12] at h3
    set Df : ℝ → ℝ := fun y => ∫ z, (max 0 (val κ s (π (h κ s none (z, y))) (z, y))
        - max 0 (val κ s (π₁ (h κ s none (z, y))) (z, y))) ∂γ with hDf
    have hval : ∀ y, 1 < y → Df y = fB s y - ∫ z, max 0 (val κ s (P1 y) (z, y)) ∂γ := by
      intro y hy
      have hc := hB y hy
      have e : ∀ z : ℝ, max 0 (val κ s (π (h κ s none (z, y))) (z, y))
          - max 0 (val κ s (π₁ (h κ s none (z, y))) (z, y))
          = fB s y - max 0 (val κ s (P1 y) (z, y)) := by
        intro z
        have : π (h κ s none (z, y)) = .B := by simp only [π, h, hc, ite_true]
        rw [this]
        simp only [val, h, P1]
        rw [max_eq_right (c0_pos.trans hc).le]
      simp only [hDf, e]
      have i3 : Integrable (fun z => max 0 (val κ s (P1 y) (z, y))) γ := by
        cases P1 y <;> simp only [val]
        · exact int_max 0
        · exact integrable_const _
        · exact (integrable_const _).sup (int_id.const_mul _)
      rw [integral_sub (integrable_const _) i3]; simp
    have hbig : ∀ y, 1 < y → P1 y ≠ .B → 0 < Df y := by
      intro y hy hne
      rw [hval y hy]
      have hc := hB y hy
      cases hp : P1 y with
      | A => simp only [val]; rw [mean_pos]; linarith
      | B => exact absurd hp hne
      | C => simp only [val]; rw [mean_C h0.le]; nlinarith [c0_pos]
    have hnn : ∀ y, 0 ≤ Df y := by
      intro y
      by_cases hy : 1 < y
      · by_cases hp : P1 y = .B
        · rw [hval y hy, hp]
          simp only [val, integral_const, probReal_univ, one_smul]
          rw [max_eq_right (c0_pos.trans (hB y hy)).le, sub_self]
        · exact (hbig y hy hp).le
      · have : ∀ z : ℝ, π (h κ s none (z, y)) = π₁ (h κ s none (z, y)) := fun z => by
          simp only [π, h, not_lt.2 (hB' y hy), ite_false]
        simp only [hDf, this, sub_self, integral_zero, le_refl]
    have hz := (integral_eq_zero_iff_of_nonneg hnn i12.integral_prod_right).1
      (le_antisymm h3 (integral_nonneg hnn))
    filter_upwards [hz] with y hy h1y
    by_contra hne
    exact (hbig y h1y hne).ne' hy
  have hi := int_final (s := s) h0.le h1.le (obs := h κ s) (fun p => meas_h p) hE.m1 hE.m2
  rw [final, slice_int hi]
  set M1 := ∫ z, max c0 z ∂γ
  set M2 := ∫ z, max |z| c0 ∂γ
  have iM2 : Integrable (fun z : ℝ => max |z| c0) γ := int_id.abs.sup (integrable_const _)
  have hbound : ∀ᵐ y ∂γ, (∫ z, max (best κ s (h κ s) π₁ (z, y))
      (val κ s (second (h κ s) π₁ π₂ (z, y)) (z, y)) ∂γ)
      ≤ (M2 - (Ioi (1 : ℝ)).indicator 1 y * (M2 - M1)) + s * max 0 y := by
    filter_upwards [hfirst, hi.prod_left_ae] with y hy hiy
    have hsy : 0 ≤ s * max 0 y := mul_nonneg hs.le (le_max_left _ _)
    by_cases h1y : 1 < y
    · have hp : π₁ (h κ s none (0, y)) = .B := hy h1y
      have hp' : ∀ z : ℝ, π₁ (h κ s none (z, y)) = .B := fun z => hp
      have hc := hB y h1y
      have hc0 := c0_pos.trans hc
      set p2 := π₂ (0, fB s y) (fB s y, 0) with hp2
      have hsec : ∀ z : ℝ, second (h κ s) π₁ π₂ (z, y) = p2 := fun z => by
        simp only [second, hp' z]; rfl
      have hbe : ∀ z : ℝ, best κ s (h κ s) π₁ (z, y) = fB s y := fun z => by
        simp only [best, hp' z, val]; exact max_eq_right hc0.le
      simp only [hsec, hbe]
      have hstep : ∫ z, max (fB s y) (val κ s p2 (z, y)) ∂γ ≤ ∫ z, max (fB s y) z ∂γ := by
        cases p2 <;> simp only [val]
        · exact le_rfl
        · exact integral_mono (by simpa using integrable_const _) (int_max _) fun z => by
            simp only [max_self]; exact le_max_left _ _
        · have e : ∀ z : ℝ, max (fB s y) (-κ * z) = (fun x => max (fB s y) (κ * x)) (-z) :=
            fun z => by simp
          simp_rw [e]
          rw [neg_symm (fun x => max (fB s y) (κ * x)) (by fun_prop)]
          exact integral_mono ((integrable_const _).sup (int_id.const_mul κ)) (int_max _)
            fun z => maxle h0 h1 hc0.le z
      refine hstep.trans ?_
      have h5 : ∫ z, max (fB s y) z ∂γ ≤ ∫ z, (max c0 z + (fB s y - c0)) ∂γ := by
        refine integral_mono (int_max _) ((int_max _).add (integrable_const _)) fun z => ?_
        refine max_le ?_ ?_
        · have := le_max_left c0 z
          show fB s y ≤ max c0 z + (fB s y - c0); linarith
        · have := le_max_right c0 z
          show z ≤ max c0 z + (fB s y - c0); linarith
      rw [integral_add (int_max _) (integrable_const _)] at h5
      simp only [integral_const, probReal_univ, one_smul] at h5
      have h6 : (Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) y = 1 := by simp [h1y]
      have h7 : s * y ≤ s * max 0 y := mul_le_mul_of_nonneg_left (le_max_right _ _) hs.le
      have h8 : fB s y - c0 = s * y - s := by unfold fB; ring
      rw [h6]; linarith
    · have h6 : (Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) y = 0 := by simp [h1y]
      rw [h6]
      have hv : ∀ p z, val κ s p (z, y) ≤ max |z| c0 := by
        intro p z
        cases p <;> simp only [val]
        · exact (le_abs_self z).trans (le_max_left _ _)
        · exact (hB' y h1y).trans (le_max_right _ _)
        · refine le_trans ?_ (le_max_left _ _)
          have := neg_abs_le z
          have := abs_nonneg z
          nlinarith
      have : (∫ z, max (best κ s (h κ s) π₁ (z, y))
          (val κ s (second (h κ s) π₁ π₂ (z, y)) (z, y)) ∂γ) ≤ M2 := by
        refine integral_mono hiy iM2 fun z => max_le (max_le ?_ (hv _ z)) (hv _ z)
        exact (abs_nonneg z).trans (le_max_left _ _)
      linarith
  have iind : Integrable ((Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ)) γ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have iR : Integrable (fun y : ℝ => M2 - (Ioi (1 : ℝ)).indicator 1 y * (M2 - M1)) γ :=
    (integrable_const _).sub (iind.mul_const _)
  refine (integral_mono_ae hi.integral_prod_right (iR.add ((int_max 0).const_mul s)) hbound).trans ?_
  have e1 : ∫ y, ((M2 - (Ioi (1 : ℝ)).indicator 1 y * (M2 - M1)) + s * max 0 y) ∂γ
      = M2 - (γ).real (Ioi 1) * (M2 - M1) + s * c0 := by
    rw [integral_add iR ((int_max 0).const_mul s), integral_const_mul, mean_pos,
      integral_sub (integrable_const _) (iind.mul_const _), integral_mul_const,
      integral_indicator_one measurableSet_Ioi]
    simp
  exact e1.le

/-! ## EI runs exist -/

/-- Expected improvement at `B` over `max 0 v`. -/
noncomputable def eB (s v : ℝ) : ℝ := ∫ y, max 0 (fB s y - max 0 v) ∂γ

lemma meas_eB : Measurable (eB s) := by
  have : Measurable fun q : ℝ × ℝ => max 0 (fB s q.2 - max 0 q.1) := by
    have := (meas_fB (s := s)).comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
    exact measurable_const.max (this.sub (measurable_const.max measurable_fst))
  exact this.stronglyMeasurable.integral_prod_right'.measurable

open Classical in
/-- An EI run that sees the scores. -/
theorem exists_score_run (h0 : 0 < κ) (h1 : κ < 1) (hs : 0 < s) (hs1 : s < c0) :
    IsEI κ s (fun p ω => (h κ s p ω).1) (fun _ => .A)
      (fun _ v => if eB s v ≤ max 0 (-κ * v - max 0 v) then .C else .B) := by
  have hobs : ∀ p, Measurable fun ω => (h κ s p ω).1 := fun p => measurable_fst.comp (meas_h p)
  have hm2 : Measurable (Function.uncurry fun (_ : ℝ) (v : ℝ) =>
      if eB s v ≤ max 0 (-κ * v - max 0 v) then Pt.C else Pt.B) := by
    refine Measurable.ite (measurableSet_le (meas_eB.comp measurable_snd) ?_) measurable_const
      measurable_const
    have : Measurable fun v : ℝ => max 0 (-κ * v - max 0 v) := by fun_prop
    exact this.comp measurable_snd
  refine ⟨measurable_const, hm2, fun π hπ => ?_, fun π hπ => ?_⟩
  · have e1 : ∫ ω : ℝ × ℝ, max 0 (val κ s .A ω) ∂((γ).prod γ) = c0 := by
      simp only [val]
      rw [integral_fun_fst (f := fun z : ℝ => max 0 z), mean_pos]; simp
    rw [e1]
    show ∫ ω : ℝ × ℝ, max 0 (val κ s (π 0) ω) ∂((γ).prod γ) ≤ c0
    cases π 0 with
    | A => exact e1.le
    | B =>
      simp only [val]
      rw [integral_fun_snd (f := fun y : ℝ => max 0 (fB s y))]
      simpa using (eB_lt hs hs1).le
    | C =>
      simp only [val]
      rw [integral_fun_fst (f := fun z : ℝ => max 0 (-κ * z)), mean_C h0.le]
      simp only [probReal_univ, one_smul]
      nlinarith [c0_pos]
  · have i1 := int_gain (s := s) h0.le h1.le hobs (π₁ := fun _ => Pt.A) measurable_const hπ
    have i2 := int_gain (s := s) h0.le h1.le hobs (π₁ := fun _ => Pt.A) measurable_const hm2
    rw [integral_prod _ i1, integral_prod _ i2]
    refine integral_mono i1.integral_prod_left i2.integral_prod_left fun z => ?_
    simp only [second, best, h, val]
    have hBn : 0 ≤ eB s z := integral_nonneg fun y => le_max_left _ _
    have hB : (∫ y, max 0 (fB s y - max 0 z) ∂γ) = eB s z := rfl
    have hle : (∫ y, max 0 (val κ s (π 0 z) (z, y) - max 0 z) ∂γ)
        ≤ max (eB s z) (max 0 (-κ * z - max 0 z)) := by
      cases π 0 z with
      | A =>
        have : max 0 (z - max 0 z) = 0 := max_eq_left (by linarith [le_max_right 0 z])
        simp only [val, this, integral_zero]
        exact hBn.trans (le_max_left _ _)
      | B => exact le_max_left _ _
      | C =>
        simp only [val, integral_const, probReal_univ, one_smul]
        exact le_max_right _ _
    refine hle.trans ?_
    by_cases hc : eB s z ≤ max 0 (-κ * z - max 0 z)
    · simp only [hc, ite_true, integral_const, probReal_univ, one_smul]
      exact max_le hc le_rfl
    · simp only [hc, ite_false, hB]
      exact max_le le_rfl (not_le.1 hc).le

open Classical in
/-- An EI run that sees `h`. -/
theorem exists_h_run (h0 : 0 < κ) (h1 : κ < 1) :
    IsEI κ s (h κ s) (fun u => if c0 < u.2 then .B else .A)
      (fun u v => if c0 < u.2 then .A else if u.2 ≤ -κ * v.1 then .C else .B) := by
  have hm1 : Measurable fun u : ℝ × ℝ => if c0 < u.2 then Pt.B else Pt.A :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
      measurable_const
  have hm2 : Measurable (Function.uncurry fun (u v : ℝ × ℝ) =>
      if c0 < u.2 then Pt.A else if u.2 ≤ -κ * v.1 then Pt.C else Pt.B) := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst.snd) measurable_const
      (Measurable.ite (measurableSet_le measurable_fst.snd ?_) measurable_const measurable_const)
    exact measurable_snd.fst.const_mul _
  refine ⟨hm1, hm2, fun π hπ => ?_, fun π hπ => ?_⟩
  · have i1 := int_first (s := s) h0.le h1.le (obs := h κ s) meas_h hπ
    have i2 := int_first (s := s) h0.le h1.le (obs := h κ s) meas_h hm1
    rw [slice_int i1, slice_int i2]
    refine integral_mono i1.integral_prod_right i2.integral_prod_right fun y => ?_
    simp only [h]
    have hle : (∫ z, max 0 (val κ s (π (0, fB s y)) (z, y)) ∂γ) ≤ max c0 (fB s y) := by
      cases π (0, fB s y) with
      | A => simp only [val]; rw [mean_pos]; exact le_max_left _ _
      | B =>
        simp only [val, integral_const, probReal_univ, one_smul]
        exact max_le_max c0_pos.le le_rfl
      | C =>
        simp only [val]; rw [mean_C h0.le]
        exact le_trans (by nlinarith [c0_pos]) (le_max_left _ _)
    refine hle.trans ?_
    by_cases hc : c0 < fB s y
    · simp only [hc, ite_true, val, integral_const, probReal_univ, one_smul]
      rw [max_eq_right hc.le]; exact le_max_right _ _
    · simp only [hc, ite_false, val]
      rw [mean_pos]; exact max_le le_rfl (not_lt.1 hc)
  · have i1 := int_gain (s := s) h0.le h1.le (obs := h κ s) meas_h hm1 hπ
    have i2 := int_gain (s := s) h0.le h1.le (obs := h κ s) meas_h hm1 hm2
    rw [slice_int i1, slice_int i2]
    refine integral_mono_ae i1.integral_prod_right i2.integral_prod_right ?_
    filter_upwards [i1.prod_left_ae, i2.prod_left_ae] with y j1 j2
    by_cases hc : c0 < fB s y
    · have hf := c0_pos.trans hc
      simp only [second, best, h, hc, ite_true, val, max_eq_right hf.le]
      have iA : Integrable (fun z : ℝ => max 0 (z - fB s y)) γ :=
        (integrable_const _).sup (int_id.sub (integrable_const _))
      cases π (0, fB s y) (fB s y, 0) with
      | A => exact le_rfl
      | B => simp only [val, sub_self, max_self, integral_zero]
             exact integral_nonneg fun z => le_max_left _ _
      | C =>
        simp only [val]
        have e : ∀ z : ℝ, max 0 (-κ * z - fB s y) = (fun x => max 0 (κ * x - fB s y)) (-z) :=
          fun z => by simp
        simp_rw [e]
        rw [neg_symm (fun x => max 0 (κ * x - fB s y)) (by fun_prop)]
        refine integral_mono ((integrable_const _).sup
          ((int_id.const_mul κ).sub (integrable_const _))) iA fun z => ?_
        refine max_le (le_max_left _ _) ?_
        rcases le_total 0 z with hz | hz
        · exact (by nlinarith : κ * z - fB s y ≤ z - fB s y).trans (le_max_right _ _)
        · exact (by nlinarith : κ * z - fB s y ≤ 0).trans (le_max_left _ _)
    · refine integral_mono j1 j2 fun z => ?_
      simp only [second, best, h, hc, ite_false, val]
      refine max_le (le_max_left _ _) ?_
      by_cases hd : fB s y ≤ -κ * z
      · simp only [hd, ite_true]
        cases π (0, fB s y) (z, 0) <;> simp only [val]
        · exact le_trans (by linarith [le_max_right 0 z]) (le_max_left _ _)
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact le_max_right _ _
      · simp only [hd, ite_false]
        cases π (0, fB s y) (z, 0) <;> simp only [val]
        · exact le_trans (by linarith [le_max_right 0 z]) (le_max_left _ _)
        · exact le_max_right _ _
        · exact le_trans (by linarith [not_le.1 hd]) (le_max_right _ _)

lemma pos_of_open {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) : 0 < (γ) U := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : NNReal) ≠ 0) h0
  exact (hU.measure_pos volume hne).ne' h1

/-- **Proposition 4.** For suitable `κ < 1` and `s > 0`, every EI run that sees `h` has a strictly
smaller expected final best value than every EI run that sees only the scores. Both kinds of run
exist. -/
theorem more_information_hurts : ∃ κ s : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < s ∧
    (∃ π₁ π₂, IsEI κ s (fun p ω => (h κ s p ω).1) π₁ π₂) ∧ (∃ ρ₁ ρ₂, IsEI κ s (h κ s) ρ₁ ρ₂) ∧
    ∀ (π₁ : ℝ → Pt) (π₂ : ℝ → ℝ → Pt) (ρ₁ : ℝ × ℝ → Pt) (ρ₂ : ℝ × ℝ → ℝ × ℝ → Pt),
      IsEI κ s (fun p ω => (h κ s p ω).1) π₁ π₂ → IsEI κ s (h κ s) ρ₁ ρ₂ →
      final κ s (h κ s) ρ₁ ρ₂ < final κ s (fun p ω => (h κ s p ω).1) π₁ π₂ := by
  set M1 := ∫ z, max c0 z ∂γ with hM1
  set M2 := ∫ z, max |z| c0 ∂γ with hM2
  have iM2 : Integrable (fun z : ℝ => max |z| c0) γ := int_id.abs.sup (integrable_const _)
  have hM : M1 < M2 := by
    rw [← sub_pos, hM1, hM2, ← integral_sub iM2 (int_max _)]
    have hle : ∀ z : ℝ, 0 ≤ max |z| c0 - max c0 z := fun z => by
      rw [max_comm c0 z]; linarith [max_le_max_right c0 (le_abs_self z)]
    rw [integral_pos_iff_support_of_nonneg hle (iM2.sub (int_max _))]
    refine lt_of_lt_of_le (pos_of_open (isOpen_Iio (a := -c0)) ⟨-c0 - 1, by simp⟩)
      (measure_mono fun z hz => ?_)
    have hz' : z < -c0 := hz
    have hc := c0_pos
    have hzn : z < 0 := by linarith
    simp only [Function.mem_support]
    rw [abs_of_neg hzn, max_eq_left (by linarith : c0 ≤ -z), max_eq_left (by linarith : z ≤ c0)]
    intro h; linarith
  have hπ : 0 < (γ).real (Ioi 1) :=
    ENNReal.toReal_pos (pos_of_open isOpen_Ioi ⟨2, by simp⟩).ne' (measure_ne_top _ _)
  set δ := (γ).real (Ioi 1) * (M2 - M1) with hδ
  have hδ0 : 0 < δ := mul_pos hπ (by linarith)
  have hM2c : c0 ≤ M2 := by
    calc c0 = ∫ _z : ℝ, c0 ∂γ := by simp
      _ ≤ _ := integral_mono (integrable_const _) iM2 fun z => le_max_right _ _
  have hc := c0_pos
  have hc1 := c0_lt_one
  set s := min (c0 / 2) (δ / 4) with hs
  set t := min (1 / 2) (δ / (4 * (M2 + 1))) with ht
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hs1 : s < c0 := (min_le_left _ _).trans_lt (by linarith)
  have hs2 : s ≤ δ / 4 := min_le_right _ _
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ0 (by linarith))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t * (M2 + 1) ≤ δ / 4 := by
    have h1 : t ≤ δ / (4 * (M2 + 1)) := min_le_right _ _
    calc t * (M2 + 1) ≤ δ / (4 * (M2 + 1)) * (M2 + 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = δ / 4 := by
          have : M2 + 1 ≠ 0 := by linarith
          field_simp
  refine ⟨1 - t, s, by linarith, by linarith, hs0,
    ⟨_, _, exists_score_run (by linarith) (by linarith) hs0 hs1⟩,
    ⟨_, _, exists_h_run (by linarith) (by linarith)⟩, fun π₁ π₂ ρ₁ ρ₂ hF hH => ?_⟩
  have hl := score_lower (by linarith) (by linarith) hs0 hs1 hF
  have hu := h_upper (by linarith) (by linarith) hs0 hs1 hH
  have h3 : M2 - s ≤ ∫ z, max |z| (c0 - s) ∂γ := by
    have i3 : Integrable (fun z : ℝ => max |z| (c0 - s)) γ := int_id.abs.sup (integrable_const _)
    have : ∫ z, (max |z| c0 - s) ∂γ ≤ ∫ z, max |z| (c0 - s) ∂γ := by
      refine integral_mono (iM2.sub (integrable_const _)) i3 fun z => ?_
      show max |z| c0 - s ≤ max |z| (c0 - s)
      rw [← max_sub_sub_right]
      exact max_le_max (by linarith) le_rfl
    rw [integral_sub iM2 (integrable_const _)] at this
    simpa using this
  have h4 : (1 - t) * (M2 - s) ≤ (1 - t) * ∫ z, max |z| (c0 - s) ∂γ :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

end EIex
#print axioms EIex.more_information_hurts
