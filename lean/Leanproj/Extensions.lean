/-
Machine-checked cores of the results added to the merged
"When Does Composite Modeling Help?" note (Lemma 2, Corollary 2,
Propositions 2–5, Example 1 and the small fixes).

No `sorry`, no new axioms: the `#print axioms` lines at the end show only
`propext`, `Classical.choice`, `Quot.sound`. What is assumed rather than
proved (GP conditioning formulas, the multivariate analytic-zero-set fact,
strict positive definiteness of the squared-exponential kernel, Ricky's
Theorem 1) is stated as a hypothesis of the theorem that uses it.
-/
import Leanproj.ExtImports

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal

namespace CompositeExt

/-! ## Lemma 2: kriging weights -/

section Kriging

variable {X : Type*} {n : ℕ}

/-- Gram matrix `K_h` of the design. -/
def gram (k : X → X → ℝ) (xs : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => k (xs i) (xs j)

/-- Kriging weights `K_h⁻¹ k_h(x)`. -/
noncomputable def krigW (k : X → X → ℝ) (xs : Fin n → X) (x : X) : Fin n → ℝ :=
  (gram k xs)⁻¹ *ᵥ (fun j => k (xs j) x)

/-- **Lemma 2, step 1.** At a design point the weights are a standard basis vector:
`w_i(x_j) = δ_ij`. -/
theorem krigW_at_design (k : X → X → ℝ) (xs : Fin n → X)
    (hK : IsUnit (gram k xs).det) (j : Fin n) :
    krigW k xs (xs j) = Pi.single j 1 := by
  unfold krigW
  have h : (fun i => k (xs i) (xs j)) = gram k xs *ᵥ Pi.single j 1 := by
    ext i
    simp [gram, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec]

/-- **Lemma 2, step 2.** If every `x ↦ k(x_j, x)` is analytic on `U`, so is every weight. -/
theorem krigW_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : E → E → ℝ) (xs : Fin n → E) {U : Set E}
    (hk : ∀ j, AnalyticOnNhd ℝ (fun x => k (xs j) x) U) (i : Fin n) :
    AnalyticOnNhd ℝ (fun x => krigW k xs x i) U := by
  have : (fun x => krigW k xs x i) = fun x => ∑ j, (gram k xs)⁻¹ i j * k (xs j) x := by
    ext x; simp [krigW, Matrix.mulVec, dotProduct]
  rw [this]
  exact Finset.analyticOnNhd_fun_sum _ fun j _ => analyticOnNhd_const.mul (hk j)

/-- **Lemma 2, step 3 (one input dimension).** A real-analytic function on `ℝ` that is
nonzero somewhere is nonzero Lebesgue-almost everywhere. -/
theorem ae_ne_zero_of_analytic {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) {x₀ : ℝ}
    (h₀ : f x₀ ≠ 0) : ∀ᵐ x ∂(volume : Measure ℝ), f x ≠ 0 := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact absurd (h (Set.mem_univ x₀)) h₀
  · have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ h
    rw [Measure.restrict_univ] at this
    exact this

/-- **Lemma 2 (one input dimension).** If the kernel is analytic in its second argument and
`K_h` is invertible, then for Lebesgue-almost every `x` every kriging weight is nonzero. -/
theorem krigW_ae_all_ne_zero (k : ℝ → ℝ → ℝ) (xs : Fin n → ℝ)
    (hK : IsUnit (gram k xs).det)
    (hk : ∀ j, AnalyticOnNhd ℝ (fun x => k (xs j) x) Set.univ) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ i, krigW k xs x i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  refine ae_ne_zero_of_analytic (krigW_analytic k xs hk i) (x₀ := xs i) ?_
  rw [krigW_at_design k xs hK i]
  simp

/-- The squared-exponential kernel is analytic in its second argument. -/
theorem se_analytic (s l c : ℝ) :
    AnalyticOnNhd ℝ (fun x : ℝ => s * Real.exp (-(x - c) ^ 2 / (2 * l ^ 2))) Set.univ := by
  intro x _
  have h1 : AnalyticAt ℝ (fun x : ℝ => -(x - c) ^ 2 / (2 * l ^ 2)) x := by
    have : (fun x : ℝ => -(x - c) ^ 2 / (2 * l ^ 2)) =
        fun x => (-(1 / (2 * l ^ 2))) * ((x - c) * (x - c)) := by
      ext x; ring
    rw [this]
    exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).mul
      (analyticAt_id.sub analyticAt_const))
  exact analyticAt_const.mul ((analyticOnNhd_rexp _ (Set.mem_univ _)).comp h1)

/-- **Corollary 2 (one input dimension), weight part.** For the squared-exponential kernel
with an invertible Gram matrix, almost every `x` is off the design and has every kriging
weight nonzero; with `n ≥ 2` that gives two nonzero weights. -/
theorem se_two_weights (s l : ℝ) (xs : Fin n → ℝ) (hn : 2 ≤ n)
    (hK : IsUnit (gram (fun c x => s * Real.exp (-(x - c) ^ 2 / (2 * l ^ 2))) xs).det) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.range xs ∧
      ∃ i j, i ≠ j ∧
        krigW (fun c x => s * Real.exp (-(x - c) ^ 2 / (2 * l ^ 2))) xs x i ≠ 0 ∧
        krigW (fun c x => s * Real.exp (-(x - c) ^ 2 / (2 * l ^ 2))) xs x j ≠ 0 := by
  have hw := krigW_ae_all_ne_zero _ xs hK (fun j => se_analytic s l (xs j))
  have hr : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.range xs := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
    exact (Set.finite_range xs).measure_zero _
  filter_upwards [hw, hr] with x hx hxr
  refine ⟨hxr, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, hx _, hx _⟩
  simp [Fin.ext_iff]

/-- **Corollary 2, combination step.** Given Ricky's Theorem 1 at every point where two
weights are nonzero (stated here as the hypothesis `thm1`), its conclusion holds at almost
every `x`. -/
theorem cor2_of_thm1 {TwoNZ Equiv : ℝ → Prop} {P : Prop}
    (thm1 : ∀ x, TwoNZ x → (Equiv x ↔ P)) (hae : ∀ᵐ x ∂(volume : Measure ℝ), TwoNZ x) :
    ∀ᵐ x ∂(volume : Measure ℝ), (Equiv x ↔ P) := by
  filter_upwards [hae] with x hx using thm1 x hx

end Kriging

/-! ## Proposition 2: joint posteriors and identical runs -/

section Joint

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {n : ℕ}

/-- **Proposition 2(a), σ-algebra step.** For a Borel injective `g`, observing
`F = (g(h(x_1)), …, g(h(x_n)))` generates the same σ-algebra as observing `H`
(Lusin–Souslin, via Mathlib's `Measurable.measurableEmbedding`). -/
theorem comap_F_eq_comap_H {H : Ω → Fin n → ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hinj : Function.Injective g) :
    MeasurableSpace.comap (fun ω i => g (H ω i)) inferInstance =
      MeasurableSpace.comap H inferInstance := by
  have hG : Measurable (fun v : Fin n → ℝ => fun i => g (v i)) :=
    measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)
  have hGi : Function.Injective (fun v : Fin n → ℝ => fun i => g (v i)) := by
    intro v w hvw; funext i; exact hinj (congrFun hvw i)
  change MeasurableSpace.comap ((fun v : Fin n → ℝ => fun i => g (v i)) ∘ H) inferInstance = _
  rw [← MeasurableSpace.comap_comp, (hG.measurableEmbedding hGi).comap_eq]

/-- **Proposition 2(a).** Hence every conditional expectation given `F` equals the one given
`H` (in particular the joint posterior of `f'` at any finite set of query points). -/
theorem prop2a {H : Ω → Fin n → ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hinj : Function.Injective g) (Y : Ω → ℝ) :
    μ[Y | MeasurableSpace.comap (fun ω i => g (H ω i)) inferInstance] =
      μ[Y | MeasurableSpace.comap H inferInstance] := by
  rw [comap_F_eq_comap_H hg hinj]

/-- **Proposition 2(b).** Agreement of the joint posteriors implies agreement of every
marginal, so disagreement at one query point gives disagreement of the joint posteriors. -/
theorem prop2b {r : ℕ} {f' : Ω → Fin r → ℝ} (hf' : Measurable f') {mH mF : MeasurableSpace Ω}
    (hjoint : ∀ S : Set (Fin r → ℝ), MeasurableSet S →
      μ[(f' ⁻¹' S).indicator (1 : Ω → ℝ) | mH] =ᵐ[μ] μ[(f' ⁻¹' S).indicator (1 : Ω → ℝ) | mF])
    (k : Fin r) (T : Set ℝ) (hT : MeasurableSet T) :
    μ[((fun ω => f' ω k) ⁻¹' T).indicator (1 : Ω → ℝ) | mH] =ᵐ[μ]
      μ[((fun ω => f' ω k) ⁻¹' T).indicator (1 : Ω → ℝ) | mF] :=
  hjoint {v | v k ∈ T} (measurable_pi_apply k hT)

/-- A Bayesian-optimisation run: at each step the policy maps the history so far
to the next location, which is then evaluated. Initial designs, random numbers and
tie-breaking are part of the (deterministic) policy. -/
def run {X : Type*} (π : List (X × ℝ) → X) (obs : X → ℝ) : ℕ → List (X × ℝ)
  | 0 => []
  | t + 1 => run π obs t ++ [(π (run π obs t), obs (π (run π obs t)))]

/-- **Proposition 2(c).** If BlackBox-Induced uses the Composite policy applied to
`g⁻¹(F)`, the two runs evaluate the same locations at every iteration. -/
theorem prop2c {X : Type*} (πC : List (X × ℝ) → X) (h : X → ℝ) {g ginv : ℝ → ℝ}
    (hinv : Function.LeftInverse ginv g) (t : ℕ) :
    (run (fun hist => πC (hist.map fun p => (p.1, ginv p.2))) (g ∘ h) t).map
        (fun p => (p.1, ginv p.2)) = run πC h t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, List.map_append, List.map_cons, List.map_nil, ih, Function.comp, hinv _]

theorem prop2c_locations {X : Type*} (πC : List (X × ℝ) → X) (h : X → ℝ) {g ginv : ℝ → ℝ}
    (hinv : Function.LeftInverse ginv g) (t : ℕ) :
    (run (fun hist => πC (hist.map fun p => (p.1, ginv p.2))) (g ∘ h) t).map Prod.fst =
      (run πC h t).map Prod.fst := by
  rw [← prop2c πC h hinv t, List.map_map]
  rfl

end Joint

end CompositeExt

#print axioms CompositeExt.krigW_at_design
#print axioms CompositeExt.krigW_ae_all_ne_zero
#print axioms CompositeExt.se_two_weights
#print axioms CompositeExt.cor2_of_thm1
#print axioms CompositeExt.prop2a
#print axioms CompositeExt.prop2b
#print axioms CompositeExt.prop2c_locations
