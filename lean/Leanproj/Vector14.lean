/-
Smaller results of note/vector/vector_theory.tex: Proposition 2 (from a gate to a gated objective),
Corollary 1 (a) and (b), Theorem 2 as an equivalence, and Lemma 1.
-/
import Leanproj.Vector7
import Leanproj.Extensions8
import Leanproj.Extensions11

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace VectorH

/-! ## Proposition 2 -/

section Gated

variable {α β : Type*} {𝓐 mα : MeasurableSpace α} {𝓒 𝓑 mβ : MeasurableSpace β}
  {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]

/-- The conditional mean of a product of independent factors is the product of the conditional
means. -/
theorem condExp_prod_mul (hA : 𝓐 ≤ mα) (hB : 𝓑 ≤ mβ) {X : α → ℝ} {Y : β → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y ν) :
    (fun q : α × β => (μ[X | 𝓐]) q.1 * (ν[Y | 𝓑]) q.2)
      =ᵐ[μ.prod ν] (μ.prod ν)[fun q : α × β => X q.1 * Y q.2 | 𝓐.prod 𝓑] := by
  have hle : 𝓐.prod 𝓑 ≤ mα.prod mβ :=
    sup_le_sup (MeasurableSpace.comap_mono hA) (MeasurableSpace.comap_mono hB)
  have iXY : Integrable (fun q : α × β => X q.1 * Y q.2) (μ.prod ν) := hX.mul_prod hY
  have iM : Integrable (fun q : α × β => (μ[X | 𝓐]) q.1 * (ν[Y | 𝓑]) q.2) (μ.prod ν) :=
    integrable_condExp.mul_prod integrable_condExp
  have rect : ∀ s t, MeasurableSet[𝓐] s → MeasurableSet[𝓑] t →
      ∫ q in s ×ˢ t, (μ[X | 𝓐]) q.1 * (ν[Y | 𝓑]) q.2 ∂(μ.prod ν)
        = ∫ q in s ×ˢ t, X q.1 * Y q.2 ∂(μ.prod ν) := by
    intro s t hs ht
    rw [setIntegral_prod_mul, setIntegral_prod_mul, setIntegral_condExp hA hX hs,
      setIntegral_condExp hB hY ht]
  have tot : ∫ q, (μ[X | 𝓐]) q.1 * (ν[Y | 𝓑]) q.2 ∂(μ.prod ν)
      = ∫ q, X q.1 * Y q.2 ∂(μ.prod ν) := by
    have := rect univ univ MeasurableSet.univ MeasurableSet.univ
    simpa using this
  have key : ∀ s, MeasurableSet[𝓐.prod 𝓑] s →
      ∫ q in s, (μ[X | 𝓐]) q.1 * (ν[Y | 𝓑]) q.2 ∂(μ.prod ν)
        = ∫ q in s, X q.1 * Y q.2 ∂(μ.prod ν) := by
    refine @MeasurableSpace.induction_on_inter _ (𝓐.prod 𝓑) (fun s _ =>
      ∫ q in s, (μ[X | 𝓐]) q.1 * (ν[Y | 𝓑]) q.2 ∂(μ.prod ν)
        = ∫ q in s, X q.1 * Y q.2 ∂(μ.prod ν)) _ (@generateFrom_prod _ _ 𝓐 𝓑).symm
      (@isPiSystem_prod _ _ 𝓐 𝓑) (by simp) ?_ ?_ ?_
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      exact rect s t hs ht
    · intro t ht h
      rw [setIntegral_compl (hle _ ht) iM, setIntegral_compl (hle _ ht) iXY, h, tot]
    · intro f hd hf h
      rw [integral_iUnion (fun i => hle _ (hf i)) hd iM.integrableOn,
        integral_iUnion (fun i => hle _ (hf i)) hd iXY.integrableOn]
      exact tsum_congr h
  refine ae_eq_condExp_of_forall_setIntegral_eq hle iXY (fun _ _ _ => iM.integrableOn)
    (fun s hs _ => key s hs) ?_
  have h1 : Measurable[𝓐.prod 𝓑] fun q : α × β => (μ[X | 𝓐]) q.1 :=
    stronglyMeasurable_condExp.measurable.comp (@measurable_fst _ _ 𝓐 𝓑)
  have h2 : Measurable[𝓐.prod 𝓑] fun q : α × β => (ν[Y | 𝓑]) q.2 :=
    stronglyMeasurable_condExp.measurable.comp (@measurable_snd _ _ 𝓐 𝓑)
  exact (h1.mul h2).stronglyMeasurable.aestronglyMeasurable

/-- **Proposition 2.** `f = Q(h₀) G(h₁)` with `h₀`, `h₁` independent (the two factors of the product
space). `𝓐` is the information in the data on `h₀`, `𝓑` that in the data on `h₁`, `𝓒` that in the
gate results at the design. The scores `𝓕` are functions of the data on `h₀` and the gate results.
Then `Δ_f ≥ E[Q̂²] Δ_G`. -/
theorem gated_objective (hA : 𝓐 ≤ mα) (hCB : 𝓒 ≤ 𝓑) (hB : 𝓑 ≤ mβ)
    {𝓕 : MeasurableSpace (α × β)} (hF : 𝓕 ≤ 𝓐.prod 𝓒) {Q : α → ℝ} {G : β → ℝ}
    (hQ : MemLp Q 2 μ) (hG : MemLp G 2 ν) :
    (∫ a, (μ[Q | 𝓐]) a ^ 2 ∂μ) * Quantify.gain ν 𝓒 𝓑 G
      ≤ Quantify.gain (μ.prod ν) 𝓕 (𝓐.prod 𝓑) fun q => Q q.1 * G q.2 := by
  have hle : 𝓐.prod 𝓑 ≤ mα.prod mβ :=
    sup_le_sup (MeasurableSpace.comap_mono hA) (MeasurableSpace.comap_mono hB)
  have hle' : 𝓐.prod 𝓒 ≤ 𝓐.prod 𝓑 := sup_le_sup le_rfl (MeasurableSpace.comap_mono hCB)
  have iQ := hQ.integrable one_le_two
  have iG := hG.integrable one_le_two
  have hf : MemLp (fun q : α × β => Q q.1 * G q.2) 2 (μ.prod ν) := by
    refine (memLp_two_iff_integrable_sq (iQ.mul_prod iG).aestronglyMeasurable).2 ?_
    simp_rw [mul_pow]
    exact hQ.integrable_sq.mul_prod hG.integrable_sq
  have h1 := Quantify.gain_nonneg hF (hle'.trans hle) hf
  have h2 : Quantify.gain (μ.prod ν) (𝓐.prod 𝓒) (𝓐.prod 𝓑) (fun q => Q q.1 * G q.2)
      = (∫ a, (μ[Q | 𝓐]) a ^ 2 ∂μ) * Quantify.gain ν 𝓒 𝓑 G := by
    rw [Quantify.gain_eq hle' hle hf, Quantify.gain_eq hCB hB hG, ← integral_prod_mul]
    refine integral_congr_ae ?_
    filter_upwards [condExp_prod_mul (μ := μ) (ν := ν) hA (hCB.trans hB) iQ iG,
      condExp_prod_mul (μ := μ) (ν := ν) hA hB iQ iG] with q e1 e2
    rw [← e1, ← e2]; ring
  rw [← h2]
  unfold Quantify.gain at h1 ⊢
  linarith

end Gated

variable {m k : ℕ}

/-! ## Corollary 1 (a) and (b) -/

/-- **Corollary 1 (a)**, separable covariance: `Wᵢ = wᵢ I`, two nonzero weights. -/
theorem separable_iff {ρ : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure ρ]
    (hac : (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) ≪ ρ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hc : Continuous g)
    (hN : ∀ y a : EuclideanSpace ℝ (Fin m), ∀ s : Set ℝ, volume s = 0 →
      volume ((fun r => g (y + r • a)) '' s) = 0)
    (hnc : ∃ y z, g y ≠ g z) (c : EuclideanSpace ℝ (Fin m)) (w : Fin (k + 1) → ℝ)
    {i j : Fin (k + 1)} (hij : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0) :
    NoHelp ρ (γ₀ m) g c (fun l => w l • LinearMap.id) ↔
      ∃ a : EuclideanSpace ℝ (Fin m), a ≠ 0 ∧
        ∃ φ : ℝ → ℝ, (StrictMono φ ∨ StrictAnti φ) ∧ ∀ y, g y = φ ⟪a, y⟫ := by
  have hb : ∀ r : ℝ, r ≠ 0 → Function.Bijective
      (r • LinearMap.id : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by
    intro r hr
    refine ⟨fun y z h => ?_, fun y => ⟨r⁻¹ • y, ?_⟩⟩
    · have h' : r • y = r • z := h
      exact smul_right_injective _ hr h'
    · show r • (r⁻¹ • y) = y
      rw [smul_inv_smul₀ hr]
  rw [vector_iff hac hc hN hnc c _ hij (hb _ hi) (hb _ hj)]
  constructor
  · rintro ⟨a, ha, hφ, -⟩
    exact ⟨a, ha, hφ⟩
  · rintro ⟨a, ha, hφ⟩
    refine ⟨a, ha, hφ, fun l => ⟨w l, fun y => ?_⟩⟩
    show ⟪a, w l • y⟫ = _
    rw [inner_smul_right]

/-- **Corollary 1 (b)**, independent components: `Wᵢ = diag(w₁ᵢ, …, w_mᵢ)`. Seeing `h` does not help
iff `g = φ (a · y)` and all measurements with `aⱼ ≠ 0` have the same kriging weights. -/
theorem independent_iff {ρ : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure ρ]
    (hac : (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) ≪ ρ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hc : Continuous g)
    (hN : ∀ y a : EuclideanSpace ℝ (Fin m), ∀ s : Set ℝ, volume s = 0 →
      volume ((fun r => g (y + r • a)) '' s) = 0)
    (hnc : ∃ y z, g y ≠ g z) (c : EuclideanSpace ℝ (Fin m))
    (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (w : Fin m → Fin (k + 1) → ℝ) (hW : ∀ l y p, W l y p = w p l * y p)
    {i j : Fin (k + 1)} (hij : i ≠ j) (hi : Function.Bijective (W i))
    (hj : Function.Bijective (W j)) :
    NoHelp ρ (γ₀ m) g c W ↔
      ∃ a : EuclideanSpace ℝ (Fin m), a ≠ 0 ∧
        (∃ φ : ℝ → ℝ, (StrictMono φ ∨ StrictAnti φ) ∧ ∀ y, g y = φ ⟪a, y⟫) ∧
        ∀ p p', a p ≠ 0 → a p' ≠ 0 → w p = w p' := by
  rw [vector_iff hac hc hN hnc c _ hij hi hj]
  have hin : ∀ a y : EuclideanSpace ℝ (Fin m), ⟪a, y⟫ = ∑ p, a p * y p := fun a y => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]
  constructor
  · rintro ⟨a, ha, hφ, h⟩
    refine ⟨a, ha, hφ, fun p p' hp hp' => funext fun l => ?_⟩
    obtain ⟨d, hd⟩ := h l
    have key : ∀ p, a p ≠ 0 → w p l = d := by
      intro p hp
      have h1 := hd (EuclideanSpace.single p 1)
      rw [hin, hin] at h1
      simp only [hW, PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h1
      exact mul_left_cancel₀ hp (by linarith)
    rw [key p hp, key p' hp']
  · rintro ⟨a, ha, hφ, h⟩
    refine ⟨a, ha, hφ, fun l => ?_⟩
    obtain ⟨p0, hp0⟩ : ∃ p, a p ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact ha (by ext p; simpa using hcon p)
    refine ⟨w p0 l, fun y => ?_⟩
    rw [hin, hin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hW]
    by_cases hp : a p = 0
    · simp [hp]
    · rw [h p p0 hp hp0]; ring

/-! ## Theorem 2 -/

/-- **Theorem 2, sufficiency.** If equal scores in a set of full measure always move the prediction
by an essential period, seeing `h` does not help. Any Borel `g`, any weight matrices. -/
theorem noHelp_of_fibre {ρ : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure ρ]
    (hac : ρ ≪ (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))))
    {ν : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure ν]
    (hν : ν ≪ (volume : Measure (EuclideanSpace ℝ (Fin m))))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g) (c : EuclideanSpace ℝ (Fin m))
    (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), u ∈ E)
    (hcond : ∀ u ∈ E, ∀ u' ∈ E, g u = g u' → ∀ l,
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g (y + W l (u - u')) = g y) :
    NoHelp ρ ν g c W := by
  intro B hB
  set s := fx g c W ⁻¹' B with hs
  have hsm : MeasurableSet s := measurable_fx hg c W hB
  -- a Borel subset of full measure
  have hE0 : (volume : Measure (EuclideanSpace ℝ (Fin m))) Eᶜ = 0 := by rwa [ae_iff] at hE
  let E' : Set (EuclideanSpace ℝ (Fin m)) := (toMeasurable volume Eᶜ)ᶜ
  have hE'm : MeasurableSet E' := (measurableSet_toMeasurable _ _).compl
  have hE'E : E' ⊆ E := fun u hu => by
    by_contra h; exact hu (subset_toMeasurable _ _ h)
  have hE'c : (volume : Measure (EuclideanSpace ℝ (Fin m))) E'ᶜ = 0 := by
    simp [E', measure_toMeasurable, hE0]
  let A : Set (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) := {z | ∀ i, z i ∈ E'}
  have hA : MeasurableSet A := by
    have : A = ⋂ i, (fun z : Fin (k + 1) → EuclideanSpace ℝ (Fin m) => z i) ⁻¹' E' := by
      ext z; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hE'm
  have hG : Measurable fun z : Fin (k + 1) → EuclideanSpace ℝ (Fin m) => fun l => g (z l) :=
    measurable_pi_iff.2 fun l => hg.comp (measurable_pi_apply l)
  -- essential periods add up
  have hadd : ∀ a b : EuclideanSpace ℝ (Fin m),
      (∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g (y + a) = g y) →
      (∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g (y + b) = g y) →
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g (y + (a + b)) = g y := by
    intro a b ha hb
    have h1 := (quasiMeasurePreserving_add_right
      (volume : Measure (EuclideanSpace ℝ (Fin m))) a).ae hb
    filter_upwards [ha, h1] with y hy hy1
    rw [← add_assoc, hy1, hy]
  have hsum : ∀ (t : Finset (Fin (k + 1))) (d : Fin (k + 1) → EuclideanSpace ℝ (Fin m)),
      (∀ l, ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g (y + d l) = g y) →
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g (y + ∑ l ∈ t, d l) = g y := by
    intro t d hd
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha]; exact hadd _ _ (hd a) ih
  have hconst : ∀ z ∈ A, ∀ z' ∈ A, (fun l => g (z l)) = (fun l => g (z' l)) →
      pr ν s z = pr ν s z' := by
    intro z hz z' hz' he
    have hper := hsum Finset.univ (fun l => W l (z l - z' l)) fun l =>
      hcond _ (hE'E (hz l)) _ (hE'E (hz' l)) (congrFun he l) l
    have hpm : pm c W z = pm c W z' + ∑ l, W l (z l - z' l) := by
      simp only [pm, _root_.map_sub, Finset.sum_sub_distrib]; abel
    have h1 := hν.ae_le ((quasiMeasurePreserving_add_right
      (volume : Measure (EuclideanSpace ℝ (Fin m))) (pm c W z')).ae hper)
    unfold pr
    refine measureReal_congr ?_
    filter_upwards [h1] with ω hω
    have h2 : g (pm c W z + ω) = g (pm c W z' + ω) := by
      rw [hpm, add_right_comm, add_comm (pm c W z') ω]; exact hω
    show g (pm c W z + ω) ∈ B ↔ g (pm c W z' + ω) ∈ B
    rw [h2]
  obtain ⟨q, hq, hqe⟩ := CompositeExt.factor_of_fiber_const hG (measurable_pr (γ := ν) hsm) hA hconst
  have hAae : ∀ᵐ z ∂ρ, z ∈ A := by
    suffices h : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))), z ∈ A from
      hac.ae_le h
    rw [ae_iff]
    have : {z : Fin (k + 1) → EuclideanSpace ℝ (Fin m) | ¬ z ∈ A}
        = ⋃ i, (fun z : Fin (k + 1) → EuclideanSpace ℝ (Fin m) => z i) ⁻¹' E'ᶜ := by
      ext z; simp [A]
    rw [this, volume_pi]
    exact measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ hE'c
  have hAae' : ∀ᵐ p ∂(ρ.prod ν), p.1 ∈ A := Measure.quasiMeasurePreserving_fst.ae hAae
  have hH := condExp_yn (ρ := ρ) (γ := ν) hsm
  have hle := comap_sc_le (k := k) hg
  have hle' : MeasurableSpace.comap (Prod.fst : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m) → _) inferInstance
      ≤ (inferInstance : MeasurableSpace ((Fin (k + 1) → EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin m))) := measurable_fst.comap_le
  have hm : StronglyMeasurable[MeasurableSpace.comap (sc (k := k) g) inferInstance]
      (q ∘ sc (k := k) g) := (hq.comp (comap_measurable _)).stronglyMeasurable
  have hae : (q ∘ sc (k := k) g) =ᵐ[ρ.prod ν]
      (ρ.prod ν)[yn s | MeasurableSpace.comap Prod.fst inferInstance] := by
    refine EventuallyEq.trans ?_ hH
    filter_upwards [hAae'] with p hp
    exact (hqe p.1 hp).symm
  have hint : Integrable (q ∘ sc (k := k) g) (ρ.prod ν) :=
    (integrable_congr hae).2 integrable_condExp
  have h1 := condExp_condExp_of_le (f := yn s) (μ := ρ.prod ν) hle hle'
  have h2 := condExp_congr_ae (m := MeasurableSpace.comap (sc (k := k) g) inferInstance) hae
  rw [condExp_of_stronglyMeasurable (hle.trans hle') hm hint] at h2
  exact hae.symm.trans (h2.trans h1)

/-- **Theorem 2** for real-valued scores. -/
theorem borel_iff {ρ : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure ρ]
    (hac : (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) ≪ ρ)
    (hac' : ρ ≪ (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g) (c : EuclideanSpace ℝ (Fin m))
    (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {i j : Fin (k + 1)} (hij : i ≠ j) (hi : Function.Bijective (W i))
    (hj : Function.Bijective (W j)) :
    NoHelp ρ (γ₀ m) g c W ↔
      ∃ E : Set (EuclideanSpace ℝ (Fin m)),
        (∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), u ∈ E) ∧
        ∀ u ∈ E, ∀ u' ∈ E, g u = g u' → ∀ l,
          ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g (y + W l (u - u')) = g y := by
  constructor
  · intro h
    have hA : ∀ l, ∃ A : Set (EuclideanSpace ℝ (Fin m)),
        (∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), u ∈ A) ∧
        ∀ u ∈ A, ∀ u' ∈ A, g u = g u' →
          ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), g (y + W l (u - u')) = g y := by
      intro l
      obtain ⟨l', hl', hs⟩ : ∃ l', l' ≠ l ∧ Function.Surjective (W l') := by
        by_cases h : i = l
        · exact ⟨j, by rw [← h]; exact hij.symm, hj.2⟩
        · exact ⟨i, h, hi.2⟩
      exact fibre_of_factor hg c W hl' hs fun t => factor_of_noHelp hac hg c W h t
    choose A hAae hAf using hA
    refine ⟨⋂ l, A l, by simpa only [mem_iInter] using ae_all_iff.2 hAae, ?_⟩
    intro u hu u' hu' he l
    exact hAf l u (mem_iInter.1 hu l) u' (mem_iInter.1 hu' l) he
  · rintro ⟨E, hE, h⟩
    have hν : γ₀ m ≪ (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
      withDensity_absolutelyContinuous _ _
    exact noHelp_of_fibre hac' hν hg c W hE h

/-! ## Lemma 1 -/

section Weights

variable {d n : ℕ}

/-- Joint covariance of the data. -/
def bigK (κ : (Fin d → ℝ) → (Fin d → ℝ) → Matrix (Fin m) (Fin m) ℝ) (xs : Fin n → Fin d → ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := fun p q => κ (xs p.1) (xs q.1) p.2 q.2

/-- Covariance of `h(x)` with the data. -/
def crossK (κ : (Fin d → ℝ) → (Fin d → ℝ) → Matrix (Fin m) (Fin m) ℝ) (xs : Fin n → Fin d → ℝ)
    (x : Fin d → ℝ) : Matrix (Fin m) (Fin n × Fin m) ℝ := fun a q => κ x (xs q.1) a q.2

/-- The weight matrix `Wᵢ(x)`: block `i` of `Cov(h(x), H) Cov(H)⁻¹`. -/
noncomputable def weight (κ : (Fin d → ℝ) → (Fin d → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (xs : Fin n → Fin d → ℝ) (i : Fin n) (x : Fin d → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun a b => (crossK κ xs x * (bigK κ xs)⁻¹) a (i, b)

/-- **Lemma 1.** On an open connected domain, with an analytic cross-covariance and an invertible
data covariance, every weight matrix is invertible at almost every `x`. -/
theorem weights_invertible {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUc : IsPreconnected U)
    (κ : (Fin d → ℝ) → (Fin d → ℝ) → Matrix (Fin m) (Fin m) ℝ) (xs : Fin n → Fin d → ℝ)
    (hxs : ∀ i, xs i ∈ U) (hK : IsUnit (bigK κ xs).det)
    (hκ : ∀ i a b, AnalyticOnNhd ℝ (fun x => κ x (xs i) a b) U) :
    volume ({x | ∃ i, ¬ IsUnit (weight κ xs i x).det} ∩ U) = 0 := by
  have h1 : ∀ i, weight κ xs i (xs i) = 1 := by
    intro i
    ext a b
    have h2 : weight κ xs i (xs i) a b = (bigK κ xs * (bigK κ xs)⁻¹) (i, a) (i, b) := by
      simp only [weight, Matrix.mul_apply]; rfl
    rw [h2, Matrix.mul_nonsing_inv _ hK]
    simp [Matrix.one_apply]
  have h2 : ∀ i, AnalyticOnNhd ℝ (fun x => (weight κ xs i x).det) U := by
    intro i
    simp only [Matrix.det_apply, weight, Matrix.mul_apply, crossK, Units.smul_def, zsmul_eq_mul]
    refine Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul ?_
    refine Finset.analyticOnNhd_fun_prod _ fun a _ => ?_
    exact Finset.analyticOnNhd_fun_sum _ fun q _ => (hκ _ _ _).mul analyticOnNhd_const
  have h3 : ∀ i, volume ({x | (weight κ xs i x).det = 0} ∩ U) = 0 := fun i =>
    CompositeExt.analytic_zero_null_on hU hUc (h2 i) (hxs i) (by rw [h1]; simp)
  refine measure_mono_null ?_ (measure_iUnion_null h3)
  rintro x ⟨⟨i, hi⟩, hx⟩
  exact mem_iUnion.2 ⟨i, by simpa [isUnit_iff_ne_zero] using hi, hx⟩

end Weights

end VectorH
#print axioms VectorH.gated_objective
#print axioms VectorH.separable_iff
#print axioms VectorH.independent_iff
#print axioms VectorH.borel_iff
#print axioms VectorH.weights_invertible
