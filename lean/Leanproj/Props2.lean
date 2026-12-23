/-
PR 8 leftovers for the main paper: the conditional-independence characterisation
(Kallenberg 6.6), Theorem 1 (⇒) and the full iff, Lemma B (events → laws).
-/
import Leanproj.Props
import Leanproj.Extensions7
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace CompositeProps

section Kallenberg

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

lemma condExp_indicator_bounds {m : MeasurableSpace Ω} (hm : m ≤ m₀) {s : Set Ω}
    (hs : MeasurableSet[m₀] s) :
    ∀ᵐ ω ∂μ, 0 ≤ (μ⟦s | m⟧) ω ∧ (μ⟦s | m⟧) ω ≤ 1 := by
  have hi : Integrable (s.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hs
  have h0 : μ[(fun _ => (0 : ℝ)) | m] ≤ᵐ[μ] μ⟦s | m⟧ :=
    condExp_mono (integrable_const 0) hi
      (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have h1 : μ⟦s | m⟧ ≤ᵐ[μ] μ[(fun _ => (1 : ℝ)) | m] :=
    condExp_mono hi (integrable_const 1)
      (ae_of_all _ fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
  rw [condExp_const hm] at h0 h1
  filter_upwards [h0, h1] with ω a b using ⟨a, b⟩

lemma norm_condExp_indicator_le {m : MeasurableSpace Ω} (hm : m ≤ m₀) {s : Set Ω}
    (hs : MeasurableSet[m₀] s) : ∀ᵐ ω ∂μ, ‖(μ⟦s | m⟧) ω‖ ≤ 1 := by
  filter_upwards [condExp_indicator_bounds (μ := μ) hm hs] with ω h
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2]

lemma indicator_inter_eq_mul (s t : Set Ω) :
    (s ∩ t).indicator (fun _ => (1 : ℝ)) =
      (t.indicator fun _ => (1 : ℝ)) * (s.indicator fun _ => (1 : ℝ)) := by
  funext ω; by_cases hs : ω ∈ s <;> by_cases ht : ω ∈ t <;> simp [hs, ht, Set.indicator]

/-- **Conditional independence characterisation** (Kallenberg, Prop. 6.6), in the form used by
Theorem 1, Step 2: for `𝓖 ≤ 𝓗`, the product rule `P(A ∩ B ∣ 𝓖) = P(A∣𝓖) P(B∣𝓖)` for all
`A ∈ 𝓜`, `B ∈ 𝓗` (that is, `𝓜 ⊥ 𝓗 ∣ 𝓖`) holds iff `P(A ∣ 𝓗) = P(A ∣ 𝓖)` for all `A ∈ 𝓜`. -/
theorem condIndep_prod_iff {mG mH mM : MeasurableSpace Ω} (hGH : mG ≤ mH) (hH : mH ≤ m₀)
    (hM : mM ≤ m₀) :
    (∀ s t, MeasurableSet[mM] s → MeasurableSet[mH] t →
        μ⟦s ∩ t | mG⟧ =ᵐ[μ] μ⟦s | mG⟧ * μ⟦t | mG⟧)
      ↔ ∀ s, MeasurableSet[mM] s → μ⟦s | mH⟧ =ᵐ[μ] μ⟦s | mG⟧ := by
  have hG : mG ≤ m₀ := hGH.trans hH
  constructor
  · intro h s hs
    have hs0 : MeasurableSet[m₀] s := hM s hs
    have hi : Integrable (s.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hs0
    refine (ae_eq_condExp_of_forall_setIntegral_eq hH hi
      (fun t _ _ => integrable_condExp.integrableOn) (fun t ht _ => ?_)
      (stronglyMeasurable_condExp.mono hGH).aestronglyMeasurable).symm
    have ht0 : MeasurableSet[m₀] t := hH t ht
    -- ∫_t P(s|G) = ∫ P(t|G) P(s|G) = ∫ P(s ∩ t | G) = μ(s ∩ t) = ∫_t 1_s
    have hb := norm_condExp_indicator_le (μ := μ) hG hs0
    have hbt := norm_condExp_indicator_le (μ := μ) hG ht0
    have e1 : ∫ ω in t, (μ⟦s | mG⟧) ω ∂μ
        = ∫ ω, (t.indicator fun _ => (1 : ℝ)) ω * (μ⟦s | mG⟧) ω ∂μ := by
      rw [← integral_indicator ht0]
      congr 1; funext ω; by_cases hω : ω ∈ t <;> simp [hω, Set.indicator]
    have hint : Integrable (fun ω => (t.indicator fun _ => (1 : ℝ)) ω * (μ⟦s | mG⟧) ω) μ := by
      refine Integrable.bdd_mul (c := 1) integrable_condExp ?_ ?_
      · exact (measurable_const.indicator ht0).aestronglyMeasurable
      · exact ae_of_all _ fun ω => by
          by_cases hω : ω ∈ t <;> simp [hω, Set.indicator]
    have e2 : ∫ ω, (t.indicator fun _ => (1 : ℝ)) ω * (μ⟦s | mG⟧) ω ∂μ
        = ∫ ω, (μ⟦t | mG⟧) ω * (μ⟦s | mG⟧) ω ∂μ := by
      rw [← integral_condExp hG (f := fun ω => (t.indicator fun _ => (1 : ℝ)) ω * (μ⟦s | mG⟧) ω)]
      refine integral_congr_ae ?_
      have := condExp_mul_of_stronglyMeasurable_right (m := mG) (μ := μ)
        (f := t.indicator fun _ => (1 : ℝ)) stronglyMeasurable_condExp hint
        ((integrable_const 1).indicator ht0)
      exact this
    have e3 : ∫ ω, (μ⟦t | mG⟧) ω * (μ⟦s | mG⟧) ω ∂μ = ∫ ω, (μ⟦s ∩ t | mG⟧) ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h s t hs ht] with ω hω
      rw [hω, Pi.mul_apply, mul_comm]
    rw [e1, e2, e3, integral_condExp hG, ← integral_indicator ht0]
    congr 1; funext ω; by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ t <;> simp [h1, h2, Set.indicator]
  · intro h s t hs ht
    have hs0 : MeasurableSet[m₀] s := hM s hs
    have ht0 : MeasurableSet[m₀] t := hH t ht
    have hi : Integrable (s.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hs0
    have hit : Integrable (t.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator ht0
    have hprod_int : Integrable ((t.indicator fun _ => (1 : ℝ)) * (s.indicator fun _ => (1 : ℝ))) μ := by
      rw [← indicator_inter_eq_mul]; exact (integrable_const 1).indicator (hs0.inter ht0)
    -- P(s ∩ t | G) = E[E[1_t 1_s | H] | G] = E[1_t P(s|H) | G] = E[1_t P(s|G) | G] = P(s|G) P(t|G)
    have a1 : μ⟦s ∩ t | mG⟧ =ᵐ[μ]
        μ[μ[(t.indicator fun _ => (1 : ℝ)) * (s.indicator fun _ => (1 : ℝ)) | mH] | mG] := by
      rw [indicator_inter_eq_mul]; exact (condExp_condExp_of_le hGH hH).symm
    have a2 : μ[(t.indicator fun _ => (1 : ℝ)) * (s.indicator fun _ => (1 : ℝ)) | mH] =ᵐ[μ]
        (t.indicator fun _ => (1 : ℝ)) * μ⟦s | mH⟧ :=
      condExp_mul_of_stronglyMeasurable_left
        ((measurable_const.indicator ht).stronglyMeasurable) hprod_int hi
    have hb := norm_condExp_indicator_le (μ := μ) hG hs0
    have hint2 : Integrable ((t.indicator fun _ => (1 : ℝ)) * μ⟦s | mG⟧) μ := by
      have : Integrable (fun ω => (μ⟦s | mG⟧) ω * (t.indicator fun _ => (1 : ℝ)) ω) μ :=
        Integrable.bdd_mul (c := 1) hit integrable_condExp.aestronglyMeasurable hb
      refine this.congr (ae_of_all _ fun ω => ?_)
      simp [mul_comm]
    have a3 : μ[(t.indicator fun _ => (1 : ℝ)) * μ⟦s | mH⟧ | mG] =ᵐ[μ]
        μ[(t.indicator fun _ => (1 : ℝ)) * μ⟦s | mG⟧ | mG] := by
      refine condExp_congr_ae ?_
      filter_upwards [h s hs] with ω hω
      simp [hω]
    have a4 : μ[(t.indicator fun _ => (1 : ℝ)) * μ⟦s | mG⟧ | mG] =ᵐ[μ]
        μ⟦t | mG⟧ * μ⟦s | mG⟧ :=
      condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hint2 hit
    refine a1.trans ((condExp_congr_ae a2).trans (a3.trans (a4.trans ?_)))
    exact ae_of_all _ fun ω => mul_comm _ _

end Kallenberg

/-! ## Theorem 1 (sufficient statistic): both directions, `φ` injective on a full-measure set -/

section Thm1Full

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Lusin–Souslin: a Borel map injective on a Borel set has a Borel left inverse there. -/
lemma exists_leftInverse_on {β γ : Type*} [MeasurableSpace β] [StandardBorelSpace β]
    [MeasurableSpace γ] [MeasurableSpace.CountablySeparated γ] [Nonempty β]
    {φ : β → γ} (hφ : Measurable φ) {S : Set β} (hS : MeasurableSet S) (hinj : Set.InjOn φ S) :
    ∃ ψ : γ → β, Measurable ψ ∧ ∀ b ∈ S, ψ (φ b) = b := by
  have := hS.standardBorel
  have he : MeasurableEmbedding (φ ∘ (Subtype.val : S → β)) :=
    (hφ.comp measurable_subtypeVal).measurableEmbedding
      (fun a b h => Subtype.ext (hinj a.2 b.2 h))
  obtain ⟨ψ, hψ, heq⟩ := he.exists_measurable_extend measurable_subtypeVal
    (fun _ => inferInstance)
  exact ⟨ψ, hψ, fun b hb => congrFun heq ⟨b, hb⟩⟩

/-- **Theorem 1, Step 1.** If `φ` is injective on a Borel set containing `TH` a.s., then
conditioning on `F = φ ∘ TH` is the same as conditioning on `TH`. -/
theorem condExp_comap_ae_inj {β γ : Type*} [MeasurableSpace β] [StandardBorelSpace β]
    [MeasurableSpace γ] [MeasurableSpace.CountablySeparated γ] [Nonempty β]
    {TH : Ω → β} (hTH : Measurable TH) {φ : β → γ} (hφ : Measurable φ) {S : Set β}
    (hS : MeasurableSet S) (hinj : Set.InjOn φ S) (hTS : ∀ᵐ ω ∂μ, TH ω ∈ S) (Y : Ω → ℝ) :
    μ[Y | MeasurableSpace.comap (φ ∘ TH) inferInstance] =ᵐ[μ]
      μ[Y | MeasurableSpace.comap TH inferInstance] := by
  obtain ⟨ψ, hψ, hψφ⟩ := exists_leftInverse_on hφ hS hinj
  have hGH : MeasurableSpace.comap (φ ∘ TH) inferInstance ≤
      MeasurableSpace.comap TH inferInstance := by
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hφ.comap_le
  obtain ⟨k, hk, hkeq⟩ := (stronglyMeasurable_condExp (μ := μ) (f := Y)
    (m := MeasurableSpace.comap TH inferInstance)).exists_eq_measurable_comp
  have hZ : StronglyMeasurable[MeasurableSpace.comap (φ ∘ TH) inferInstance]
      (k ∘ ψ ∘ (φ ∘ TH)) :=
    (hk.measurable.comp (hψ.comp (comap_measurable (φ ∘ TH)))).stronglyMeasurable
  have hYZ : μ[Y | MeasurableSpace.comap TH inferInstance] =ᵐ[μ] k ∘ ψ ∘ (φ ∘ TH) := by
    rw [hkeq]
    filter_upwards [hTS] with ω hω
    simp [hψφ _ hω]
  exact (tower_of_measurable_version hGH hTH.comap_le hZ hYZ).symm

/-- **Theorem 1 (sufficient statistic), both directions.** Data `H`, statistic `T`, objective
data `F = φ ∘ T ∘ H`; query statistic `T'` and query objective `f' = φ' ∘ T'`; `φ, φ'` Borel and
injective on Borel sets that contain `T(H)`, `T'` almost surely. Then Composite and
BlackBox-Induced give the same posterior probability for every Borel event of `f'` iff
`P(T' ∈ B ∣ H) = P(T' ∈ B ∣ T(H))` for every Borel `B` (condition (C), see
`condIndep_prod_iff` for the conditional-independence form). -/
theorem thm1_iff {α β γ β' γ' : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [MeasurableSpace γ] [MeasurableSpace.CountablySeparated γ]
    [Nonempty β] [MeasurableSpace β'] [StandardBorelSpace β'] [MeasurableSpace γ']
    [MeasurableSpace.CountablySeparated γ']
    {H : Ω → α} (hH : Measurable H) {T : α → β} (hT : Measurable T)
    {φ : β → γ} (hφ : Measurable φ) {S : Set β} (hS : MeasurableSet S) (hinj : Set.InjOn φ S)
    (hTS : ∀ᵐ ω ∂μ, T (H ω) ∈ S)
    {T' : Ω → β'} (hT' : Measurable T') {φ' : β' → γ'} (hφ' : Measurable φ') {S' : Set β'}
    (hS' : MeasurableSet S') (hinj' : Set.InjOn φ' S') (hT'S : ∀ᵐ ω ∂μ, T' ω ∈ S') :
    (∀ E : Set γ', MeasurableSet E →
        μ⟦(φ' ∘ T') ⁻¹' E | MeasurableSpace.comap H inferInstance⟧ =ᵐ[μ]
          μ⟦(φ' ∘ T') ⁻¹' E | MeasurableSpace.comap (φ ∘ T ∘ H) inferInstance⟧)
      ↔ ∀ B : Set β', MeasurableSet B →
        μ⟦T' ⁻¹' B | MeasurableSpace.comap H inferInstance⟧ =ᵐ[μ]
          μ⟦T' ⁻¹' B | MeasurableSpace.comap (T ∘ H) inferInstance⟧ := by
  have step1 := fun Y => condExp_comap_ae_inj (μ := μ) (hT.comp hH) hφ hS hinj hTS Y
  have hcomp : φ ∘ T ∘ H = φ ∘ (T ∘ H) := rfl
  constructor
  · intro h B hB
    -- `E_B = φ'(B ∩ S')` is Borel (Lusin–Souslin) and `{T' ∈ B} = {f' ∈ E_B}` a.s.
    have hE : MeasurableSet (φ' '' (B ∩ S')) :=
      (hB.inter hS').image_of_measurable_injOn hφ' (hinj'.mono Set.inter_subset_right)
    have hset : (T' ⁻¹' B).indicator (fun _ => (1 : ℝ)) =ᵐ[μ]
        ((φ' ∘ T') ⁻¹' (φ' '' (B ∩ S'))).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hT'S] with ω hω
      have : T' ω ∈ B ↔ φ' (T' ω) ∈ φ' '' (B ∩ S') := by
        constructor
        · intro hb; exact ⟨T' ω, ⟨hb, hω⟩, rfl⟩
        · rintro ⟨b, ⟨hb, hbS⟩, hbe⟩
          rwa [hinj' hbS hω hbe] at hb
      by_cases hb : T' ω ∈ B
      · simp [Set.indicator, hb, this.1 hb]
      · have : φ' (T' ω) ∉ φ' '' (B ∩ S') := fun h' => hb (this.2 h')
        simp [Set.indicator, hb, this]
    have c1 := condExp_congr_ae (m := MeasurableSpace.comap H inferInstance) hset
    have c2 := condExp_congr_ae (m := MeasurableSpace.comap (φ ∘ T ∘ H) inferInstance) hset
    refine c1.trans ((h _ hE).trans (c2.symm.trans ?_))
    rw [hcomp]; exact step1 _
  · intro h E hE
    have hB : MeasurableSet (φ' ⁻¹' E) := hφ' hE
    have := h _ hB
    rw [Set.preimage_comp]
    refine this.trans ?_
    rw [hcomp]; exact (step1 _).symm

end Thm1Full

/-! ## Lemma B (from events to laws) -/

section LemmaB

/-- Finite intersections of a countable family: a countable π-system. -/
lemma countable_piSystem_of_countable {β : Type*} {C : Set (Set β)} (hC : C.Countable) :
    ((fun t => ⋂₀ t) '' {t | t.Finite ∧ t ⊆ C}).Countable ∧
      IsPiSystem ((fun t => ⋂₀ t) '' {t | t.Finite ∧ t ⊆ C}) ∧
      C ⊆ (fun t => ⋂₀ t) '' {t | t.Finite ∧ t ⊆ C} ∧
      Set.univ ∈ (fun t => ⋂₀ t) '' {t | t.Finite ∧ t ⊆ C} := by
  refine ⟨(Set.countable_ofPred_finite_subset hC).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨t1, ⟨h1f, h1C⟩, rfl⟩ _ ⟨t2, ⟨h2f, h2C⟩, rfl⟩ _
    exact ⟨t1 ∪ t2, ⟨h1f.union h2f, Set.union_subset h1C h2C⟩, Set.sInter_union _ _⟩
  · intro c hc
    exact ⟨{c}, ⟨Set.finite_singleton c, Set.singleton_subset_iff.2 hc⟩, Set.sInter_singleton c⟩
  · exact ⟨∅, ⟨Set.finite_empty, Set.empty_subset _⟩, Set.sInter_empty⟩

/-- **Lemma B.** Two finite kernels into a countably generated space that agree a.e. on each
measurable set agree a.e. as measures (one null set for all events). -/
theorem kernel_ae_eq_of_forall {α β : Type*} [MeasurableSpace α] [mβ : MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] {ν : Measure α}
    {κ₁ κ₂ : ProbabilityTheory.Kernel α β} [ProbabilityTheory.IsFiniteKernel κ₁]
    [ProbabilityTheory.IsFiniteKernel κ₂]
    (h : ∀ E, MeasurableSet E → ∀ᵐ a ∂ν, κ₁ a E = κ₂ a E) : ∀ᵐ a ∂ν, κ₁ a = κ₂ a := by
  set C := MeasurableSpace.countableGeneratingSet β
  obtain ⟨hPc, hPpi, hCP, hU⟩ :=
    countable_piSystem_of_countable (MeasurableSpace.countable_countableGeneratingSet (α := β))
  set P := (fun t => ⋂₀ t) '' {t | t.Finite ∧ t ⊆ C}
  have hPm : ∀ E ∈ P, MeasurableSet E := by
    rintro _ ⟨t, ⟨htf, htC⟩, rfl⟩
    exact MeasurableSet.sInter htf.countable fun c hc =>
      MeasurableSpace.measurableSet_countableGeneratingSet (htC hc)
  have hgen : mβ = MeasurableSpace.generateFrom P := by
    apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := β)]
      exact MeasurableSpace.generateFrom_mono hCP
    · exact MeasurableSpace.generateFrom_le hPm
  have hall : ∀ᵐ a ∂ν, ∀ E ∈ P, κ₁ a E = κ₂ a E :=
    (ae_ball_iff hPc).2 fun E hE => h E (hPm E hE)
  filter_upwards [hall] with a ha
  exact ext_of_generate_finite P hgen hPpi ha (ha _ hU)

end LemmaB

/-! ## Global symmetry, without Lusin–Novikov

The written proof used the Lusin–Novikov uniformisation theorem to pick a Borel point in each
fibre. A Borel canonical representative of each `G`-orbit (the orbit point with the largest
value under a Borel embedding into `ℝ`) makes the fibre map injective on a Borel set, so
Lusin–Souslin (already in Mathlib) suffices. -/

section Symmetry

variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  {G : Type*} [Group G] [Fintype G] [MulAction G α]

/-- Measurable left inverse of the Borel embedding `α → ℝ`. -/
noncomputable def embInv (α : Type*) [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    ℝ → α :=
  Classical.choose ((measurableEmbedding_embeddingReal α).exists_measurable_extend
    measurable_id (fun _ => inferInstance))

lemma embInv_spec : Measurable (embInv α) ∧ embInv α ∘ embeddingReal α = id :=
  Classical.choose_spec ((measurableEmbedding_embeddingReal α).exists_measurable_extend
    measurable_id (fun _ => inferInstance))

/-- Borel canonical representative of the orbit of `x`. -/
noncomputable def canonVal (G : Type*) [Group G] [Fintype G] [MulAction G α] (x : α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun γ : G => embeddingReal α (γ • x)

noncomputable def canon (G : Type*) [Group G] [Fintype G] [MulAction G α] (x : α) : α :=
  embInv α (canonVal G x)

lemma canon_spec (x : α) : ∃ γ : G, canon G x = γ • x := by
  obtain ⟨γ, -, hγ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun γ : G => embeddingReal α (γ • x))
  refine ⟨γ, ?_⟩
  unfold canon canonVal
  rw [hγ]
  exact congrFun (embInv_spec (α := α)).2 (γ • x)

lemma canonVal_smul (γ₀ : G) (x : α) : canonVal G (γ₀ • x) = canonVal G x := by
  unfold canonVal
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun γ _ => ?_
    rw [smul_smul]
    exact Finset.le_sup' (fun γ : G => embeddingReal α (γ • x)) (Finset.mem_univ (γ * γ₀))
  · refine Finset.sup'_le _ _ fun γ _ => ?_
    have := Finset.le_sup' (fun γ : G => embeddingReal α (γ • γ₀ • x))
      (Finset.mem_univ (γ * γ₀⁻¹))
    rw [smul_smul, inv_mul_cancel_right] at this
    exact this

lemma canon_smul (γ₀ : G) (x : α) : canon G (γ₀ • x) = canon G x := by
  unfold canon; rw [canonVal_smul]

lemma measurable_canon (hact : ∀ γ : G, Measurable fun x : α => γ • x) :
    Measurable (canon G (α := α)) := by
  have h : Measurable (canonVal G (α := α)) := by
    have := Finset.measurable_sup' (s := (Finset.univ : Finset G)) Finset.univ_nonempty
      (f := fun γ (x : α) => embeddingReal α (γ • x))
      (fun γ _ => (measurable_embeddingReal α).comp (hact γ))
    convert this using 1
    funext x; simp [canonVal, Finset.sup'_apply]
  exact (embInv_spec (α := α)).1.comp h

/-- **Proposition (global symmetry).** `G` a finite group of Borel bijections of the data space,
the data `H` and the target `Y` (e.g. `1{f' ∈ E}`) satisfy `(γ H, Y) =ᵈ (H, Y)` (hypotheses
(i)+(ii) of the paper), and on a Borel set `S` carrying `H` the fibres of the objective map are
exactly the orbits (hypothesis (iii)). Then `E[Y ∣ H] = E[Y ∣ F]` a.s. -/
theorem global_symmetry {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {β : Type*} [MeasurableSpace β]
    [MeasurableSpace.CountablySeparated β]
    (hact : ∀ γ : G, Measurable fun x : α => γ • x)
    {H : Ω → α} (hH : Measurable H) {Gf : α → β} (hGf : Measurable Gf)
    {Y : Ω → ℝ} (hYm : Measurable Y) (hY : Integrable Y μ)
    (hd : ∀ γ : G, μ.map (fun ω => (γ • H ω, Y ω)) = μ.map (fun ω => (H ω, Y ω)))
    {S : Set α} (hS : MeasurableSet S) (hHS : ∀ᵐ ω ∂μ, H ω ∈ S)
    (hfib : ∀ x ∈ S, {x' | x' ∈ S ∧ Gf x' = Gf x} = Set.range fun γ : G => γ • x) :
    μ[Y | MeasurableSpace.comap H inferInstance] =ᵐ[μ]
      μ[Y | MeasurableSpace.comap (Gf ∘ H) inferInstance] := by
  have hmH : MeasurableSpace.comap H inferInstance ≤ m₀ := hH.comap_le
  -- consequences of (iii)
  have horbS : ∀ x ∈ S, ∀ γ : G, γ • x ∈ S ∧ Gf (γ • x) = Gf x := by
    intro x hx γ
    have : γ • x ∈ {x' | x' ∈ S ∧ Gf x' = Gf x} := by rw [hfib x hx]; exact ⟨γ, rfl⟩
    exact this
  have hfibr : ∀ x ∈ S, ∀ x' ∈ S, Gf x' = Gf x → ∃ γ : G, x' = γ • x := by
    intro x hx x' hx' he
    have : x' ∈ {x' | x' ∈ S ∧ Gf x' = Gf x} := ⟨hx', he⟩
    rw [hfib x hx] at this
    obtain ⟨γ, hγ⟩ := this; exact ⟨γ, hγ.symm⟩
  -- Step 1: a Borel version ψ of E[Y | H]
  obtain ⟨ψ, hψ, hψeq⟩ := (stronglyMeasurable_condExp (μ := μ) (f := Y) (m := (MeasurableSpace.comap H inferInstance))).exists_eq_measurable_comp
  have hψm : Measurable ψ := hψ.measurable
  -- laws of `γ • H` and `H` agree
  have hlawH : ∀ γ : G, μ.map (fun ω => γ • H ω) = μ.map H := by
    intro γ
    have := congrArg (fun ν : Measure (α × ℝ) => ν.map Prod.fst) (hd γ)
    have hm1 : Measurable fun ω => (γ • H ω, Y ω) := ((hact γ).comp hH).prodMk hYm
    rw [Measure.map_map measurable_fst hm1,
      Measure.map_map measurable_fst (hH.prodMk hYm)] at this
    exact this
  have hψint : Integrable (ψ ∘ H) μ := by
    rw [← hψeq]; exact integrable_condExp
  have hψγint : ∀ γ : G, Integrable (fun ω => ψ (γ • H ω)) μ := by
    intro γ
    have h1 : Integrable ψ (μ.map H) := (integrable_map_measure hψ.aestronglyMeasurable
      hH.aemeasurable).2 hψint
    rw [← hlawH γ] at h1
    exact (integrable_map_measure hψ.aestronglyMeasurable
      ((hact γ).comp hH).aemeasurable).1 h1
  have hint1 : ∀ (γ : G) (Φ : α → ℝ), Measurable Φ →
      ∫ ω, Φ (γ • H ω) ∂μ = ∫ ω, Φ (H ω) ∂μ := by
    intro γ Φ hΦ
    have hm : AEMeasurable (fun ω => γ • H ω) μ := ((hact γ).comp hH).aemeasurable
    calc ∫ ω, Φ (γ • H ω) ∂μ = ∫ y, Φ y ∂(μ.map (fun ω => γ • H ω)) :=
          (integral_map hm hΦ.aestronglyMeasurable).symm
      _ = ∫ y, Φ y ∂(μ.map H) := by rw [hlawH γ]
      _ = ∫ ω, Φ (H ω) ∂μ := integral_map hH.aemeasurable hΦ.aestronglyMeasurable
  have hint2 : ∀ (γ : G) (Φ : α × ℝ → ℝ), Measurable Φ →
      ∫ ω, Φ (γ • H ω, Y ω) ∂μ = ∫ ω, Φ (H ω, Y ω) ∂μ := by
    intro γ Φ hΦ
    have hm : AEMeasurable (fun ω => (γ • H ω, Y ω)) μ :=
      (((hact γ).comp hH).prodMk hYm).aemeasurable
    calc ∫ ω, Φ (γ • H ω, Y ω) ∂μ = ∫ y, Φ y ∂(μ.map (fun ω => (γ • H ω, Y ω))) :=
          (integral_map hm hΦ.aestronglyMeasurable).symm
      _ = ∫ y, Φ y ∂(μ.map (fun ω => (H ω, Y ω))) := by rw [hd γ]
      _ = ∫ ω, Φ (H ω, Y ω) ∂μ :=
          integral_map (hH.prodMk hYm).aemeasurable hΦ.aestronglyMeasurable
  -- Step 2: `ψ ∘ γ` is also a version
  have hstep2 : ∀ γ : G, (fun ω => ψ (γ • H ω)) =ᵐ[μ] μ[Y | (MeasurableSpace.comap H inferInstance)] := by
    intro γ
    refine ae_eq_condExp_of_forall_setIntegral_eq hmH hY
      (fun s _ _ => (hψγint γ).integrableOn) (fun s hs _ => ?_)
      ((hψm.comp ((hact γ).comp (comap_measurable H))).aestronglyMeasurable)
    obtain ⟨B, hB, rfl⟩ := hs
    set u : α → ℝ := (fun x => γ⁻¹ • x) ⁻¹' B |>.indicator fun _ => (1 : ℝ) with hu
    have hBm : MeasurableSet ((fun x => γ⁻¹ • x) ⁻¹' B) := (hact γ⁻¹) hB
    have huB : ∀ x, B.indicator (fun _ => (1 : ℝ)) x = u (γ • x) := by
      intro x
      have : γ⁻¹ • γ • x = x := by rw [smul_smul, inv_mul_cancel, one_smul]
      have hmem : (γ • x ∈ (fun x => γ⁻¹ • x) ⁻¹' B) ↔ (x ∈ B) := by
        show γ⁻¹ • γ • x ∈ B ↔ x ∈ B
        rw [this]
      simp only [hu, Set.indicator]
      by_cases h : x ∈ B
      · rw [if_pos h, if_pos (hmem.2 h)]
      · rw [if_neg h, if_neg (mt hmem.1 h)]
    -- integrals as functions of `(H, Y)` and of `γ • H`
    have hlhs : ∫ ω in H ⁻¹' B, ψ (γ • H ω) ∂μ = ∫ ω, u (H ω) * ψ (H ω) ∂μ := by
      rw [← integral_indicator (hH hB)]
      have e : (H ⁻¹' B).indicator (fun ω => ψ (γ • H ω))
          = fun ω => (fun x => u x * ψ x) (γ • H ω) := by
        funext ω
        show _ = u (γ • H ω) * ψ (γ • H ω)
        rw [← huB]; by_cases h : H ω ∈ B <;> simp [Set.indicator, h]
      rw [e]
      exact hint1 γ _ ((measurable_const.indicator hBm).mul hψm)
    have hmid : ∫ ω, u (H ω) * ψ (H ω) ∂μ = ∫ ω, u (H ω) * Y ω ∂μ := by
      have h1 : ∫ ω in H ⁻¹' ((fun x => γ⁻¹ • x) ⁻¹' B), (μ[Y | (MeasurableSpace.comap H inferInstance)]) ω ∂μ
          = ∫ ω in H ⁻¹' ((fun x => γ⁻¹ • x) ⁻¹' B), Y ω ∂μ :=
        setIntegral_condExp hmH hY ⟨_, hBm, rfl⟩
      rw [← integral_indicator (hH hBm), ← integral_indicator (hH hBm), hψeq] at h1
      convert h1 using 2 <;> funext ω <;> by_cases h : H ω ∈ (fun x => γ⁻¹ • x) ⁻¹' B <;>
        simp [Set.indicator, hu, h] <;> simp_all
    have hrhs : ∫ ω, u (H ω) * Y ω ∂μ = ∫ ω in H ⁻¹' B, Y ω ∂μ := by
      rw [← integral_indicator (hH hB)]
      have e : (H ⁻¹' B).indicator Y = fun ω => (fun p : α × ℝ => u p.1 * p.2) (γ • H ω, Y ω) := by
        funext ω
        show _ = u (γ • H ω) * Y ω
        rw [← huB]; by_cases h : H ω ∈ B <;> simp [Set.indicator, h]
      have hΦ : Measurable fun p : α × ℝ => u p.1 * p.2 :=
        ((measurable_const.indicator hBm).comp measurable_fst).mul measurable_snd
      rw [e]
      exact (hint2 γ _ hΦ).symm
    rw [hlhs, hmid, hrhs]
  -- Step 3: group average
  set ψbar : α → ℝ := fun x => (Fintype.card G : ℝ)⁻¹ * ∑ γ : G, ψ (γ • x)
  have hψbarm : Measurable ψbar :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun γ _ => hψm.comp (hact γ))
  have hψbar_inv : ∀ (γ₀ : G) x, ψbar (γ₀ • x) = ψbar x := by
    intro γ₀ x
    simp only [ψbar, smul_smul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight γ₀) _ _ (fun γ => rfl)
  have hψbar_ae : (fun ω => ψbar (H ω)) =ᵐ[μ] μ[Y | (MeasurableSpace.comap H inferInstance)] := by
    have hall : ∀ᵐ ω ∂μ, ∀ γ : G, ψ (γ • H ω) = (μ[Y | (MeasurableSpace.comap H inferInstance)]) ω := ae_all_iff.2 hstep2
    filter_upwards [hall] with ω hω
    simp only [ψbar, hω, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  -- Step 4: Borel selector on canonical representatives (Lusin–Souslin)
  set R : Set α := S ∩ {x | canon G x = x}
  have hR : MeasurableSet R := hS.inter (measurableSet_eq_fun (measurable_canon hact) measurable_id)
  have hinjR : Set.InjOn Gf R := by
    intro x hx x' hx' he
    obtain ⟨γ, hγ⟩ := hfibr x hx.1 x' hx'.1 he.symm
    have h1 : canon G x' = canon G x := by rw [hγ, canon_smul]
    rw [← hx.2, ← hx'.2, h1]
  obtain ⟨sel, hsel, hselinv⟩ := exists_leftInverse_on hGf hR hinjR
  have hfinal : (fun ω => ψbar (H ω)) =ᵐ[μ] (ψbar ∘ sel) ∘ (Gf ∘ H) := by
    filter_upwards [hHS] with ω hω
    obtain ⟨γ₀, hγ₀⟩ := canon_spec (G := G) (H ω)
    have hcS : canon G (H ω) ∈ S := by rw [hγ₀]; exact (horbS _ hω γ₀).1
    have hcc : canon G (canon G (H ω)) = canon G (H ω) := by
      conv_lhs => rw [hγ₀]
      rw [canon_smul]
    have hcR : canon G (H ω) ∈ R := ⟨hcS, hcc⟩
    have hGc : Gf (canon G (H ω)) = Gf (H ω) := by rw [hγ₀]; exact (horbS _ hω γ₀).2
    simp only [Function.comp_apply]
    rw [← hGc, hselinv _ hcR, hγ₀, hψbar_inv]
  have hZ : StronglyMeasurable[MeasurableSpace.comap (Gf ∘ H) inferInstance]
      ((ψbar ∘ sel) ∘ (Gf ∘ H)) :=
    ((hψbarm.comp hsel).comp (comap_measurable (Gf ∘ H))).stronglyMeasurable
  have hGH : MeasurableSpace.comap (Gf ∘ H) inferInstance ≤ (MeasurableSpace.comap H inferInstance) := by
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hGf.comap_le
  exact tower_of_measurable_version hGH hmH hZ (hψbar_ae.symm.trans hfinal)

end Symmetry

end CompositeProps

#print axioms CompositeProps.condIndep_prod_iff
#print axioms CompositeProps.thm1_iff
#print axioms CompositeProps.kernel_ae_eq_of_forall
#print axioms CompositeProps.global_symmetry
