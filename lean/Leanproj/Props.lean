/-
Machine-checked cores of the propositions in `note/proofs.tex`.

Every theorem below is proved in Lean 4 with Mathlib, with no `sorry` and no
new axioms. What is *not* formalised (Gaussian conditioning formulas,
Lusin–Novikov selection, regular conditional distributions over a countable
candidate set) is listed in `note/proofs_lean_status.tex`.
-/
import Leanproj.Imports

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CompositeProps

/-! ## Lemma A (tower lemma) -/

section Tower

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Lemma A.** If `E[Y | 𝓗]` has a `𝓖`-measurable version `Z` and `𝓖 ≤ 𝓗`,
then `E[Y | 𝓗] = E[Y | 𝓖]` a.e. (Composite's posterior equals Induced's.) -/
theorem tower_of_measurable_version {mG mH : MeasurableSpace Ω} (hGH : mG ≤ mH)
    (hH : mH ≤ m₀) {Y Z : Ω → ℝ} (hZ : StronglyMeasurable[mG] Z)
    (hYZ : μ[Y | mH] =ᵐ[μ] Z) :
    μ[Y | mH] =ᵐ[μ] μ[Y | mG] := by
  have hZi : Integrable Z μ := (integrable_condExp).congr hYZ
  have h1 : μ[μ[Y | mH] | mG] =ᵐ[μ] μ[Y | mG] := condExp_condExp_of_le hGH hH
  have h2 : μ[μ[Y | mH] | mG] =ᵐ[μ] μ[Z | mG] := condExp_congr_ae hYZ
  have h3 : μ[Z | mG] =ᵐ[μ] Z :=
    condExp_of_aestronglyMeasurable' (hGH.trans hH) hZ.aestronglyMeasurable hZi
  exact hYZ.trans (h3.symm.trans (h2.symm.trans h1))

end Tower

/-! ## Theorem 1 (sufficient statistic), measure-theoretic core -/

section Thm1

variable {Ω α β γ : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
  [MeasurableSpace γ] [MeasurableSpace.CountablySeparated γ]

/-- Step 1 of Theorem 1: for a Borel injection `φ` out of a standard Borel space
(Lusin–Souslin, via Mathlib's `Measurable.measurableEmbedding`), observing
`F = φ (T H)` generates the same σ-algebra as observing `T H`. -/
theorem comap_comp_embedding {S : Ω → β} {φ : β → γ} (hφ : Measurable φ)
    (hinj : Function.Injective φ) :
    MeasurableSpace.comap (φ ∘ S) inferInstance = MeasurableSpace.comap S inferInstance := by
  rw [← MeasurableSpace.comap_comp, (hφ.measurableEmbedding hinj).comap_eq]

/-- **Theorem 1 (⇐), core.** Let `H` be the data, `T` a measurable statistic and
`φ` a measurable injection, with `F = φ ∘ T ∘ H`. If the posterior of `Y`
(e.g. `Y = 1{f' ∈ E}`) given `H` equals its posterior given `T H` —
which is what condition (C) says — then it equals the posterior given `F`. -/
theorem thm1_sufficient {H : Ω → α} {T : α → β} {φ : β → γ}
    (hφ : Measurable φ)
    (hinj : Function.Injective φ) {Y : Ω → ℝ}
    (hC : μ[Y | MeasurableSpace.comap H inferInstance]
      =ᵐ[μ] μ[Y | MeasurableSpace.comap (T ∘ H) inferInstance]) :
    μ[Y | MeasurableSpace.comap H inferInstance]
      =ᵐ[μ] μ[Y | MeasurableSpace.comap (φ ∘ T ∘ H) inferInstance] := by
  have hF : MeasurableSpace.comap (φ ∘ T ∘ H) inferInstance
      = MeasurableSpace.comap (T ∘ H) inferInstance := by
    simpa [Function.comp_assoc] using
      (comap_comp_embedding (Ω := Ω) (S := T ∘ H) hφ hinj)
  rw [hF]
  exact hC

end Thm1

/-! ## Theorem 2(b) (separable covariance): the kriging identity -/

section Kriging

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 2(b), algebraic core.** With `w = K⁻¹ k(X,x)` and `K` symmetric
invertible, `k(x,xⱼ) - ∑ᵢ wᵢ k(xᵢ,xⱼ) = 0` for every data point `j`; so the
kriging residual `e(x)` is uncorrelated with every `h(xⱼ)` (the covariance is
`B` times this scalar). -/
theorem kriging_residual_uncorrelated (K : Matrix n n ℝ) (hK : K.transpose = K)
    (hdet : IsUnit K.det) (kxX : n → ℝ) (j : n) :
    kxX j - ∑ i, (K⁻¹.mulVec kxX) i * K i j = 0 := by
  have hsym : K⁻¹.transpose = K⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hK]
  have h1 : K⁻¹.mulVec kxX = Matrix.vecMul kxX K⁻¹ := by
    rw [← Matrix.vecMul_transpose, hsym]
  have h2 : (∑ i, (K⁻¹.mulVec kxX) i * K i j) = Matrix.vecMul (Matrix.vecMul kxX K⁻¹) K j := by
    rw [h1]; rfl
  rw [h2, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul K hdet, Matrix.vecMul_one, sub_self]

end Kriging

/-! ## Proposition 5 (global symmetry): the group average is invariant -/

section Symmetry

variable {G α : Type*} [Group G] [Fintype G] [MulAction G α]

/-- The averaged version `ψ̄ = |G|⁻¹ ∑_γ ψ ∘ γ` is invariant under every `γ`. -/
theorem group_average_invariant (ψ : α → ℝ) (γ : G) (x : α) :
    (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ψ (g • γ • x)
      = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ψ (g • x) := by
  congr 1
  simp_rw [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight γ) _ _ (fun g => rfl)

end Symmetry

/-! ## Proposition 3 (rare feasibility) -/

section Rare

variable {X Y : Type*}

/-- The history of a deterministic policy `a` (initial design included, since
`a` may look at the history length) run against oracle `f`. -/
def history (a : List (X × Y) → X) (f : X → Y) : ℕ → List (X × Y)
  | 0 => []
  | t + 1 => history a f t ++ [(a (history a f t), f (a (history a f t)))]

/-- The point evaluated at step `t`. -/
def point (a : List (X × Y) → X) (f : X → Y) (t : ℕ) : X := a (history a f t)

/-- **Proposition 3(i).** Until the first pass, a `y`-only method evaluates the
fixed sequence `ξ_t = point a (fun _ => κ) t`: if every point so far returned
the reject value `κ`, the history is the same as against the constant oracle. -/
theorem blind_sequence (a : List (X × Y) → X) (f : X → Y) (κ : Y) :
    ∀ t, (∀ s < t, f (point a (fun _ => κ) s) = κ) →
      history a f t = history a (fun _ => κ) t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hs
    have ht : history a f t = history a (fun _ => κ) t :=
      ih (fun s hs' => hs s (Nat.lt_succ_of_lt hs'))
    have hκ : f (point a (fun _ => κ) t) = κ := hs t (Nat.lt_succ_self t)
    simp only [history, ht]
    unfold point at hκ
    rw [hκ]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Proposition 3(ii), union bound.** If each fixed point passes with
probability at most `p`, the first `t` blind points contain a pass with
probability at most `t p`. -/
theorem prob_first_pass_le {ι : Type*} (pass : ι → Set Ω) (ξ : ℕ → ι) (p : ℝ≥0∞)
    (hp : ∀ x, μ (pass x) ≤ p) (t : ℕ) :
    μ (⋃ s ∈ range t, pass (ξ s)) ≤ t * p := by
  calc μ (⋃ s ∈ range t, pass (ξ s)) ≤ ∑ s ∈ range t, μ (pass (ξ s)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ range t, p := sum_le_sum (fun s _ => hp (ξ s))
    _ = t * p := by simp

/-- Pointwise: `∑_{t<n} 1{t < T} ≤ T`. -/
lemma sum_indicator_le (n k : ℕ) :
    (∑ t ∈ range n, (if t < k then (1 : ℝ≥0∞) else 0)) ≤ k := by
  rw [Finset.sum_boole]
  have hsub : (range n).filter (fun t => t < k) ⊆ range k := by
    intro t ht
    simp only [mem_filter, mem_range] at ht
    exact mem_range.mpr ht.2
  have := card_le_card hsub
  simp only [card_range] at this
  exact_mod_cast this

/-- `E[T] ≥ ∑_{t<n} P(T > t)` for an `ℕ`-valued `T`. -/
theorem lintegral_ge_sum_tail (T : Ω → ℕ) (hT : Measurable T) (n : ℕ) :
    ∑ t ∈ range n, μ {ω | t < T ω} ≤ ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ := by
  have hmeas : ∀ t : ℕ, MeasurableSet {ω | t < T ω} :=
    fun t => hT (measurableSet_Ioi (a := t))
  calc ∑ t ∈ range n, μ {ω | t < T ω}
      = ∑ t ∈ range n, ∫⁻ ω, {ω | t < T ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
        refine sum_congr rfl (fun t _ => ?_)
        rw [lintegral_indicator_const (hmeas t), one_mul]
    _ = ∫⁻ ω, ∑ t ∈ range n, {ω | t < T ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
        rw [lintegral_finsetSum]
        intro t _
        exact measurable_const.indicator (hmeas t)
    _ ≤ ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ := by
        refine lintegral_mono (fun ω => ?_)
        have := sum_indicator_le (k := T ω) n
        simpa [Set.indicator] using this

/-- Arithmetic step: with `N = ⌊1/p⌋`, `∑_{t ≤ N} (1 - t p) ≥ (N+1)/2 ≥ 1/(2p)`. -/
theorem arith_bound (p : ℝ) (hp0 : 0 < p) :
    1 / (2 * p) ≤ ∑ t ∈ range (⌊1 / p⌋₊ + 1), (1 - (t : ℝ) * p) := by
  set N := ⌊1 / p⌋₊ with hN
  have hNle : (N : ℝ) ≤ 1 / p := Nat.floor_le (by positivity)
  have hNlt : 1 / p < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpN : p * N ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hNle hp0.le
    rwa [mul_one_div_cancel hp0.ne'] at this
  -- closed form of the sum
  have hsum : ∑ t ∈ range (N + 1), (1 - (t : ℝ) * p)
      = (N + 1) - p * ((N : ℝ) * (N + 1) / 2) := by
    rw [sum_sub_distrib, sum_const, card_range, ← sum_mul]
    have hcast : (∑ t ∈ range (N + 1), (t : ℝ)) = (N : ℝ) * (N + 1) / 2 := by
      clear hNle hNlt hpN hN
      induction N with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [hcast]; simp [nsmul_eq_mul]; ring
  rw [hsum]
  have hhalf : ((N : ℝ) + 1) / 2 ≤ (N + 1) - p * ((N : ℝ) * (N + 1) / 2) := by
    have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hpN hN1]
  have h2p : 1 / (2 * p) ≤ ((N : ℝ) + 1) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1p : 1 < ((N : ℝ) + 1) * p := by
      have := (div_lt_iff₀ hp0).mp hNlt
      linarith
    nlinarith
  linarith

/-- **Proposition 3(ii), expected time.** If `P(T ≤ t) ≤ t p` for every `t`
(the union bound above), then `E[T] ≥ 1/(2p)`. -/
theorem expected_first_pass_ge [IsProbabilityMeasure μ] (T : Ω → ℕ) (hT : Measurable T)
    (p : ℝ) (hp0 : 0 < p)
    (hbound : ∀ t : ℕ, μ {ω | T ω ≤ t} ≤ ENNReal.ofReal (t * p)) :
    ENNReal.ofReal (1 / (2 * p)) ≤ ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ := by
  set N := ⌊1 / p⌋₊
  have htail : ∀ t : ℕ, ENNReal.ofReal (1 - t * p) ≤ μ {ω | t < T ω} := by
    intro t
    have hc : {ω | t < T ω} = {ω | T ω ≤ t}ᶜ := by ext ω; simp
    have hm : MeasurableSet {ω | T ω ≤ t} := hT (measurableSet_Iic (a := t))
    rw [hc, prob_compl_eq_one_sub hm]
    have hb := hbound t
    have hfin : μ {ω | T ω ≤ t} ≠ ∞ := measure_ne_top _ _
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hb 1
  calc ENNReal.ofReal (1 / (2 * p))
      ≤ ENNReal.ofReal (∑ t ∈ range (N + 1), (1 - (t : ℝ) * p)) :=
        ENNReal.ofReal_le_ofReal (arith_bound p hp0)
    _ = ∑ t ∈ range (N + 1), ENNReal.ofReal (1 - (t : ℝ) * p) := by
        refine ENNReal.ofReal_sum_of_nonneg (fun t ht => ?_)
        have htN : (t : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp ht)
        have hNp : (N : ℝ) * p ≤ 1 := by
          have := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : (0:ℝ) ≤ 1 / p)) hp0.le
          rw [one_div, inv_mul_cancel₀ hp0.ne'] at this
          simpa [N, one_div] using this
        nlinarith
    _ ≤ ∑ t ∈ range (N + 1), μ {ω | t < T ω} := sum_le_sum (fun t _ => htail t)
    _ ≤ ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ := lintegral_ge_sum_tail T hT _

/-- Arithmetic step, sharp form: with `N = ⌊1/p⌋`, `∑_{t ≤ N} (1 - t p) ≥ (N+1)/2`. -/
theorem arith_bound_floor (p : ℝ) (hp0 : 0 < p) :
    ((⌊1 / p⌋₊ : ℝ) + 1) / 2 ≤ ∑ t ∈ range (⌊1 / p⌋₊ + 1), (1 - (t : ℝ) * p) := by
  set N := ⌊1 / p⌋₊ with hN
  have hNle : (N : ℝ) ≤ 1 / p := Nat.floor_le (by positivity)
  have hpN : p * N ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hNle hp0.le
    rwa [mul_one_div_cancel hp0.ne'] at this
  have hsum : ∑ t ∈ range (N + 1), (1 - (t : ℝ) * p)
      = (N + 1) - p * ((N : ℝ) * (N + 1) / 2) := by
    rw [sum_sub_distrib, sum_const, card_range, ← sum_mul]
    have hcast : (∑ t ∈ range (N + 1), (t : ℝ)) = (N : ℝ) * (N + 1) / 2 := by
      clear hNle hpN hN
      induction N with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [hcast]; simp [nsmul_eq_mul]; ring
  rw [hsum]
  have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hpN hN1]

/-- **Proposition 3(ii), sharp form** stated in the paper:
`E[T] ≥ (1 + ⌊1/p⌋)/2` (which is `≥ 1/(2p)` by `arith_bound`). -/
theorem expected_first_pass_ge_floor [IsProbabilityMeasure μ] (T : Ω → ℕ) (hT : Measurable T)
    (p : ℝ) (hp0 : 0 < p)
    (hbound : ∀ t : ℕ, μ {ω | T ω ≤ t} ≤ ENNReal.ofReal (t * p)) :
    ENNReal.ofReal (((⌊1 / p⌋₊ : ℝ) + 1) / 2) ≤ ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ := by
  set N := ⌊1 / p⌋₊
  have htail : ∀ t : ℕ, ENNReal.ofReal (1 - t * p) ≤ μ {ω | t < T ω} := by
    intro t
    have hc : {ω | t < T ω} = {ω | T ω ≤ t}ᶜ := by ext ω; simp
    have hm : MeasurableSet {ω | T ω ≤ t} := hT (measurableSet_Iic (a := t))
    rw [hc, prob_compl_eq_one_sub hm]
    have hb := hbound t
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hb 1
  calc ENNReal.ofReal (((N : ℝ) + 1) / 2)
      ≤ ENNReal.ofReal (∑ t ∈ range (N + 1), (1 - (t : ℝ) * p)) :=
        ENNReal.ofReal_le_ofReal (arith_bound_floor p hp0)
    _ = ∑ t ∈ range (N + 1), ENNReal.ofReal (1 - (t : ℝ) * p) := by
        refine ENNReal.ofReal_sum_of_nonneg (fun t ht => ?_)
        have htN : (t : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp ht)
        have hNp : (N : ℝ) * p ≤ 1 := by
          have := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : (0:ℝ) ≤ 1 / p)) hp0.le
          rw [one_div, inv_mul_cancel₀ hp0.ne'] at this
          simpa [N, one_div] using this
        nlinarith
    _ ≤ ∑ t ∈ range (N + 1), μ {ω | t < T ω} := sum_le_sum (fun t _ => htail t)
    _ ≤ ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ := lintegral_ge_sum_tail T hT _

end Rare

/-! ## Proposition 4 and Lemma (Composite EI = cEI) -/

section Gate

/-- Pointwise identity behind Lemma (Composite EI = cEI): for `b ≥ 0`,
`(Q·1_C − b)⁺ = 1_C · (Q − b)⁺`. -/
theorem pos_part_gate_max (Q b : ℝ) (c : Bool) (hb : 0 ≤ b) :
    max ((if c then Q else 0) - b) 0 = (if c then 1 else 0) * max (Q - b) 0 := by
  cases c <;> simp [hb]

/-- Pointwise identity behind Proposition 4(i): for the minimisation gate
`f = h₀` if pass, `M ≥ f*` otherwise, `(f* − f)⁺ = 1_pass · (f* − h₀)⁺`. -/
theorem pos_part_gate_min (h0 fstar M : ℝ) (c : Bool) (hM : fstar ≤ M) :
    max (fstar - (if c then h0 else M)) 0 = (if c then 1 else 0) * max (fstar - h0) 0 := by
  cases c <;> simp [hM]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **EI factorisation** (Proposition 4(i) and the cEI lemma): if the pass event
`C` is independent of the improvement `V`, then `E[1_C · V] = P(C) · E[V]`. -/
theorem ei_gate_factor {C : Set Ω} (hC : MeasurableSet C) {V : Ω → ℝ}
    (hV : AEStronglyMeasurable V μ)
    (hind : IndepFun (C.indicator (fun _ => (1 : ℝ))) V μ) :
    ∫ ω, C.indicator (fun _ => (1 : ℝ)) ω * V ω ∂μ = (μ C).toReal * ∫ ω, V ω ∂μ := by
  rw [hind.integral_fun_mul_eq_mul_integral
    ((measurable_const.indicator hC).aestronglyMeasurable) hV]
  congr 1
  rw [integral_indicator_const _ hC]
  simp [Measure.real]

end Gate

/-! ## Proposition 4(ii): the channel closes where BlackBox-Induced is sure -/

section Channel

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `q_F = E[q_H | F]`: the failure probability given `F` is the conditional
mean of the failure probability given `H`. -/
theorem qF_eq_condExp_qH {mF mH : MeasurableSpace Ω} (hFH : mF ≤ mH) (hH : mH ≤ m₀)
    (Y : Ω → ℝ) : μ[μ[Y | mH] | mF] =ᵐ[μ] μ[Y | mF] :=
  condExp_condExp_of_le hFH hH

/-- **Proposition 4(ii).** If `0 ≤ q_H ≤ 1` and `q_F = E[q_H | F]`, then
`E[|q_H − q_F| | F] ≤ 2 q_F` and `≤ 2 (1 − q_F)` almost surely. -/
theorem channel_closes_when_sure {mF : MeasurableSpace Ω} (hF : mF ≤ m₀)
    {qH : Ω → ℝ} (hqi : Integrable qH μ) (h0 : 0 ≤ᵐ[μ] qH) (h1 : qH ≤ᵐ[μ] fun _ => 1) :
    (μ[fun ω => |qH ω - μ[qH | mF] ω| | mF] ≤ᵐ[μ] fun ω => 2 * μ[qH | mF] ω) ∧
    (μ[fun ω => |qH ω - μ[qH | mF] ω| | mF] ≤ᵐ[μ] fun ω => 2 * (1 - μ[qH | mF] ω)) := by
  set qF := μ[qH | mF] with hqF
  have hqFi : Integrable qF μ := integrable_condExp
  have hqFsm : StronglyMeasurable[mF] qF := stronglyMeasurable_condExp
  have hqF0 : 0 ≤ᵐ[μ] qF := condExp_nonneg h0
  have hqF1 : qF ≤ᵐ[μ] fun _ => 1 := by
    have := condExp_mono (m := mF) hqi (integrable_const (1 : ℝ)) h1
    have hc : μ[fun _ => (1 : ℝ) | mF] = fun _ => 1 := condExp_const hF 1
    rwa [hc] at this
  have habs : Integrable (fun ω => |qH ω - qF ω|) μ := (hqi.sub hqFi).abs
  have hself : μ[qF | mF] =ᵐ[μ] qF :=
    Filter.Eventually.of_forall (fun ω => by rw [condExp_of_stronglyMeasurable hF hqFsm hqFi])
  constructor
  · -- |qH − qF| ≤ qH + qF
    have hle : (fun ω => |qH ω - qF ω|) ≤ᵐ[μ] qH + qF := by
      filter_upwards [h0, hqF0] with ω a b
      simp only [Pi.add_apply, Pi.zero_apply] at a b ⊢
      rw [abs_le]; constructor <;> linarith
    have hm := condExp_mono (m := mF) habs (hqi.add hqFi) hle
    have hadd := condExp_add hqi hqFi mF
    filter_upwards [hm, hadd, hself] with ω a b c
    rw [b, Pi.add_apply, c] at a
    linarith
  · -- |qH − qF| ≤ (1 − qH) + (1 − qF)
    have hle : (fun ω => |qH ω - qF ω|) ≤ᵐ[μ]
        (fun ω => (2 : ℝ) - (qH ω + qF ω)) := by
      filter_upwards [h0, h1, hqF0, hqF1] with ω a b c d
      simp only [Pi.zero_apply] at a c
      rw [abs_le]; constructor <;> linarith
    have hint2 : Integrable (fun ω => (2 : ℝ) - (qH ω + qF ω)) μ :=
      (integrable_const 2).sub (hqi.add hqFi)
    have hm := condExp_mono (m := mF) habs hint2 hle
    have hsub := condExp_sub (integrable_const (2 : ℝ)) (hqi.add hqFi) mF
    have hadd := condExp_add hqi hqFi mF
    have hc := condExp_const (μ := μ) hF (2 : ℝ)
    filter_upwards [hm, hsub, hadd, hself] with ω a b c d
    have e : μ[fun ω => (2 : ℝ) - (qH ω + qF ω) | mF] ω
        = 2 - (qF ω + qF ω) := by
      have : (fun ω => (2 : ℝ) - (qH ω + qF ω)) = (fun _ => (2 : ℝ)) - (qH + qF) := rfl
      rw [this, b, Pi.sub_apply, hc, c, Pi.add_apply, d]
    rw [e] at a
    linarith

end Channel

end CompositeProps

-- Axiom audit: each line should print only propext, Classical.choice, Quot.sound.
#print axioms CompositeProps.tower_of_measurable_version
#print axioms CompositeProps.thm1_sufficient
#print axioms CompositeProps.kriging_residual_uncorrelated
#print axioms CompositeProps.group_average_invariant
#print axioms CompositeProps.blind_sequence
#print axioms CompositeProps.prob_first_pass_le
#print axioms CompositeProps.expected_first_pass_ge
#print axioms CompositeProps.expected_first_pass_ge_floor
#print axioms CompositeProps.pos_part_gate_max
#print axioms CompositeProps.pos_part_gate_min
#print axioms CompositeProps.ei_gate_factor
#print axioms CompositeProps.qF_eq_condExp_qH
#print axioms CompositeProps.channel_closes_when_sure
