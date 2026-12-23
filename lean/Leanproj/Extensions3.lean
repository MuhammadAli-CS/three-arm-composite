import Leanproj.ExtImports

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal

namespace CompositeExt

/-! ## Proposition 3: separable covariance -/

section Prop3

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Proposition 3, covariance step.** With separable covariance
`cov[h_b(x), h_c(x')] = k(x,x') B_bc`, `z = Σ_c a_c h_c` and
`w_b(x) = h_b(x) - c_b z(x)` with `c = B a / (aᵀ B a)`, every `w_b(x)` is uncorrelated with
every `z(x')`. -/
theorem prop3_cov_zero {X : Type*} {m : ℕ} (h : X → Fin m → Ω → ℝ)
    (hL2 : ∀ x b, MemLp (h x b) 2 μ) (kk : X → X → ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (hcov : ∀ x x' b c, cov[h x b, h x' c; μ] = kk x x' * B b c)
    (a : Fin m → ℝ) (haBa : a ⬝ᵥ (B *ᵥ a) ≠ 0) (x x' : X) (b : Fin m) :
    cov[fun ω => h x b ω - (B *ᵥ a) b / (a ⬝ᵥ (B *ᵥ a)) * ∑ c, a c * h x c ω,
        fun ω => ∑ c, a c * h x' c ω; μ] = 0 := by
  have hsum : ∀ y, (fun ω => ∑ c, a c * h y c ω) = ∑ c, (fun ω => a c * h y c ω) := by
    intro y; ext ω; simp [Finset.sum_apply]
  have hz : ∀ y, MemLp (fun ω => ∑ c, a c * h y c ω) 2 μ := fun y => by
    rw [hsum y]
    exact memLp_finsetSum' (s := Finset.univ) (fun c _ => (hL2 y c).const_mul (a c))
  have hcz : ∀ y b', cov[h y b', fun ω => ∑ c, a c * h x' c ω; μ] = kk y x' * (B *ᵥ a) b' := by
    intro y b'
    rw [hsum x', covariance_sum_right (fun c => (hL2 x' c).const_mul (a c)) (hL2 y b')]
    simp_rw [covariance_comm (h y b'), covariance_const_mul_left, covariance_comm _ (h y b'),
      hcov, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hzz : cov[fun ω => ∑ c, a c * h x c ω, fun ω => ∑ c, a c * h x' c ω; μ] =
      kk x x' * (a ⬝ᵥ (B *ᵥ a)) := by
    rw [hsum x, covariance_sum_left (fun c => (hL2 x c).const_mul (a c)) (hz x')]
    simp_rw [covariance_const_mul_left, hcz, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hfun : (fun ω => h x b ω - (B *ᵥ a) b / (a ⬝ᵥ (B *ᵥ a)) * ∑ c, a c * h x c ω) =
      h x b - fun ω => (B *ᵥ a) b / (a ⬝ᵥ (B *ᵥ a)) * ∑ c, a c * h x c ω := rfl
  rw [hfun, covariance_sub_left (hL2 x b) ((hz x).const_mul _) (hz x'),
    covariance_const_mul_left,
    hcz, hzz]
  field_simp
  ring

/-- **Proposition 3, independence step (Mathlib).** Jointly Gaussian vectors with zero
cross-covariances are independent. -/
theorem prop3_indep {ι κ : Type*} [Finite ι] [Finite κ] {W : ι → Ω → ℝ} {V : κ → Ω → ℝ}
    (hG : HasGaussianLaw (fun ω => (fun i => W i ω, fun j => V j ω)) μ)
    (hcov : ∀ i j, cov[W i, V j; μ] = 0) :
    IndepFun (fun ω i => W i ω) (fun ω j => V j ω) μ :=
  hG.indepFun_of_covariance_eval hcov

/-- **Proposition 3, conditioning step.** If `W` is independent of `(Z, Y)`, then adding
`W` to the conditioning does not change `E[Y | Z]`. -/
theorem condExp_drop_indep {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {Z : Ω → β} {W : Ω → γ} {Y : Ω → ℝ}
    (hZ : Measurable Z) (hW : Measurable W) (hY : Measurable Y) (hYi : Integrable Y μ)
    (hind : IndepFun W (fun ω => (Z ω, Y ω)) μ) :
    μ[Y | MeasurableSpace.comap (fun ω => (Z ω, W ω)) inferInstance] =ᵐ[μ]
      μ[Y | MeasurableSpace.comap Z inferInstance] := by
  have hmZ : MeasurableSpace.comap Z inferInstance ≤ m₀ := hZ.comap_le
  have hmZW : MeasurableSpace.comap (fun ω => (Z ω, W ω)) inferInstance ≤ m₀ :=
    (hZ.prodMk hW).comap_le
  have hmZY : MeasurableSpace.comap (fun ω => (Z ω, Y ω)) inferInstance ≤ m₀ :=
    (hZ.prodMk hY).comap_le
  have hZZW : MeasurableSpace.comap Z inferInstance ≤
      MeasurableSpace.comap (fun ω => (Z ω, W ω)) inferInstance := by
    have : Z = Prod.fst ∘ (fun ω => (Z ω, W ω)) := rfl
    conv_lhs => rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hZZY : MeasurableSpace.comap Z inferInstance ≤
      MeasurableSpace.comap (fun ω => (Z ω, Y ω)) inferInstance := by
    have : Z = Prod.fst ∘ (fun ω => (Z ω, Y ω)) := rfl
    conv_lhs => rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hYZY : Measurable[MeasurableSpace.comap (fun ω => (Z ω, Y ω)) inferInstance] Y :=
    measurable_snd.comp (Measurable.of_comap_le le_rfl)
  have hindσ := (IndepFun_iff_Indep _ _ _).1 hind
  have hgm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
      (μ[Y | MeasurableSpace.comap Z inferInstance]) := stronglyMeasurable_condExp
  -- key identity on the generating rectangles
  have key : ∀ (B : Set β) (C : Set γ), MeasurableSet B → MeasurableSet C →
      ∀ f : Ω → ℝ, Measurable[MeasurableSpace.comap (fun ω => (Z ω, Y ω)) inferInstance] f →
      ∫ ω in Z ⁻¹' B ∩ W ⁻¹' C, f ω ∂μ =
        μ.real (W ⁻¹' C) * ∫ ω in Z ⁻¹' B, f ω ∂μ := by
    intro B C hB hC f hfm
    have hZB : MeasurableSet[MeasurableSpace.comap (fun ω => (Z ω, Y ω)) inferInstance]
        (Z ⁻¹' B) := hZZY _ ⟨B, hB, rfl⟩
    have hWC : MeasurableSet[MeasurableSpace.comap W inferInstance] (W ⁻¹' C) := ⟨C, hC, rfl⟩
    have h1 : IndepFun ((W ⁻¹' C).indicator (1 : Ω → ℝ)) ((Z ⁻¹' B).indicator f) μ := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hindσ ?_) ?_
      · have hm : Measurable[MeasurableSpace.comap W inferInstance]
            ((W ⁻¹' C).indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hWC
        exact hm.comap_le
      · exact (Measurable.indicator hfm hZB).comap_le
    have hm1 : AEStronglyMeasurable ((W ⁻¹' C).indicator (1 : Ω → ℝ)) μ :=
      (measurable_one.indicator (hW hC)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable ((Z ⁻¹' B).indicator f) μ :=
      ((hfm.mono hmZY le_rfl).indicator (hZ hB)).aestronglyMeasurable
    have := h1.integral_mul_eq_mul_integral hm1 hm2
    have hprod : (W ⁻¹' C).indicator (1 : Ω → ℝ) * (Z ⁻¹' B).indicator f =
        (Z ⁻¹' B ∩ W ⁻¹' C).indicator f := by
      ext ω
      by_cases h1 : ω ∈ W ⁻¹' C <;> by_cases h2 : ω ∈ Z ⁻¹' B <;>
        simp [Set.indicator, h1, h2]
    rw [hprod, integral_indicator ((hZ hB).inter (hW hC)),
      integral_indicator (hZ hB), integral_indicator_one (hW hC)] at this
    exact this
  have hgZY : Measurable[MeasurableSpace.comap (fun ω => (Z ω, Y ω)) inferInstance]
      (μ[Y | MeasurableSpace.comap Z inferInstance]) :=
    hgm.measurable.mono hZZY le_rfl
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmZW hYi
    (fun s _ _ => integrable_condExp.integrableOn) ?_
    ((hgm.mono hZZW).aestronglyMeasurable)
  intro s hs _
  have hgen : MeasurableSpace.comap (fun ω => (Z ω, W ω)) inferInstance =
      MeasurableSpace.generateFrom
        {t | ∃ B C, MeasurableSet B ∧ MeasurableSet C ∧ t = Z ⁻¹' B ∩ W ⁻¹' C} := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
    congr 1
    ext t
    simp only [Set.mem_image, Set.mem_image2, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨B, hB, C, hC, rfl⟩, rfl⟩
      exact ⟨B, C, hB, hC, rfl⟩
    · rintro ⟨B, C, hB, hC, rfl⟩
      exact ⟨B ×ˢ C, ⟨B, hB, C, hC, rfl⟩, rfl⟩
  have hpi : IsPiSystem
      {t | ∃ B C, MeasurableSet B ∧ MeasurableSet C ∧ t = Z ⁻¹' B ∩ W ⁻¹' C} := by
    rintro _ ⟨B, C, hB, hC, rfl⟩ _ ⟨B', C', hB', hC', rfl⟩ _
    refine ⟨B ∩ B', C ∩ C', hB.inter hB', hC.inter hC', ?_⟩
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto
  refine MeasurableSpace.induction_on_inter (C := fun t _ =>
      ∫ ω in t, (μ[Y | MeasurableSpace.comap Z inferInstance]) ω ∂μ = ∫ ω in t, Y ω ∂μ)
      hgen hpi ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro _ ⟨B, C, hB, hC, rfl⟩
    rw [key B C hB hC _ hgZY, key B C hB hC Y hYZY,
      setIntegral_condExp hmZ hYi ⟨B, hB, rfl⟩]
  · intro t ht hteq
    rw [setIntegral_compl (hmZW _ ht) integrable_condExp, setIntegral_compl (hmZW _ ht) hYi,
      hteq, integral_condExp hmZ]
  · intro f hdisj hfm hf
    rw [integral_iUnion (fun i => hmZW _ (hfm i)) hdisj integrable_condExp.integrableOn,
      integral_iUnion (fun i => hmZW _ (hfm i)) hdisj hYi.integrableOn]
    simp_rw [hf]

/-- **Proposition 3, assembly.** If `σ(Z) ≤ σ(H) ≤ σ(Z, W)` and conditioning on `(Z, W)`
gives the same answer as conditioning on `Z`, then so does conditioning on `H`. -/
theorem condExp_sandwich {mZ mH mZW : MeasurableSpace Ω} {Y : Ω → ℝ}
    (h1 : mZ ≤ mH) (h2 : mH ≤ mZW) (h3 : mZW ≤ m₀)
    (hdrop : μ[Y | mZW] =ᵐ[μ] μ[Y | mZ]) : μ[Y | mH] =ᵐ[μ] μ[Y | mZ] := by
  have e1 : μ[μ[Y | mZW] | mH] =ᵐ[μ] μ[Y | mH] := condExp_condExp_of_le h2 h3
  have e2 : μ[μ[Y | mZW] | mH] =ᵐ[μ] μ[μ[Y | mZ] | mH] := condExp_congr_ae hdrop
  have e3 : μ[μ[Y | mZ] | mH] = μ[Y | mZ] :=
    condExp_of_stronglyMeasurable (h2.trans h3) (stronglyMeasurable_condExp.mono h1)
      integrable_condExp
  rw [e3] at e2
  exact e1.symm.trans e2

/-- **Proposition 3, chained.** If `W` is independent of `(Z, Z')` and the data `H`
satisfy `σ(Z) ≤ σ(H) ≤ σ(Z, W)` (as `H = (Z, W)` up to the measurable reparametrisation
`h = m + w + c (z - aᵀ m)`), then the posterior probability of every event `{Z' ∈ S}`
given `H` equals the one given `Z`, i.e. given `F = φ(Z)` for an injective `φ`. -/
theorem prop3 {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {Z : Ω → β} {Z' : Ω → δ} {W : Ω → γ} {H : Ω → α}
    (hZ : Measurable Z) (hZ' : Measurable Z') (hW : Measurable W)
    (hind : IndepFun W (fun ω => (Z ω, Z' ω)) μ)
    (h1 : MeasurableSpace.comap Z inferInstance ≤ MeasurableSpace.comap H inferInstance)
    (h2 : MeasurableSpace.comap H inferInstance ≤
      MeasurableSpace.comap (fun ω => (Z ω, W ω)) inferInstance)
    {S : Set δ} (hS : MeasurableSet S) :
    μ[(Z' ⁻¹' S).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap H inferInstance] =ᵐ[μ]
      μ[(Z' ⁻¹' S).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap Z inferInstance] := by
  have hYm : Measurable ((Z' ⁻¹' S).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (hZ' hS)
  have hφ : Measurable (fun p : β × δ => (p.1, S.indicator (fun _ => (1 : ℝ)) p.2)) :=
    measurable_fst.prodMk ((measurable_const.indicator hS).comp measurable_snd)
  have hind' : IndepFun W (fun ω => (Z ω, (Z' ⁻¹' S).indicator (fun _ => (1 : ℝ)) ω)) μ := by
    exact hind.comp measurable_id hφ
  have hYi : Integrable ((Z' ⁻¹' S).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hZ' hS)
  exact condExp_sandwich h1 h2 (hZ.prodMk hW).comap_le
    (condExp_drop_indep hZ hW hYm hYi hind')

end Prop3

/-! ## Proposition 5: strictly proper scoring rules -/

section Prop5

variable {Ω α : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace α] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **Proposition 5.** Let `P = condDistrib f H μ` be the Composite posterior, `Q` any other
forecast that is a function of `H` (e.g. the BlackBox-Induced posterior), and let the scores
`sQ a y = S(Q a, y)`, `sP a y = S(P a, y)` be integrable. If the expected-score gap
`D a = ∫ sQ a ∂(P a) - ∫ sP a ∂(P a)` is nonnegative and vanishes exactly where `Q a = P a`
(strict propriety), then the expected score of `Q` exceeds that of `P` by `∫ D`, and this
gap is positive iff `Q ≠ P` with positive probability. -/
theorem prop5 {H : Ω → α} {f : Ω → ℝ} (hH : Measurable H) (hf : Measurable f)
    (Q : α → Measure ℝ) (sQ sP : α × ℝ → ℝ)
    (hQi : Integrable sQ (μ.map fun ω => (H ω, f ω)))
    (hPi : Integrable sP (μ.map fun ω => (H ω, f ω)))
    (hsQm : Measurable sQ) (hsPm : Measurable sP)
    (hD0 : ∀ a, 0 ≤ ∫ y, sQ (a, y) ∂(condDistrib f H μ a) - ∫ y, sP (a, y) ∂(condDistrib f H μ a))
    (hDpos : ∀ a, (∫ y, sQ (a, y) ∂(condDistrib f H μ a) -
        ∫ y, sP (a, y) ∂(condDistrib f H μ a) ≠ 0 ↔ Q a ≠ condDistrib f H μ a)) :
    (∫ ω, sQ (H ω, f ω) ∂μ) - (∫ ω, sP (H ω, f ω) ∂μ) =
      ∫ a, (∫ y, sQ (a, y) ∂(condDistrib f H μ a) -
        ∫ y, sP (a, y) ∂(condDistrib f H μ a)) ∂(μ.map H) ∧
    (0 < (∫ ω, sQ (H ω, f ω) ∂μ) - (∫ ω, sP (H ω, f ω) ∂μ) ↔
      0 < (μ.map H) {a | Q a ≠ condDistrib f H μ a}) := by
  have hmap : μ.map (fun ω => (H ω, f ω)) = (μ.map H) ⊗ₘ condDistrib f H μ :=
    (compProd_map_condDistrib hH.aemeasurable hf.aemeasurable).symm
  have hint : ∀ s : α × ℝ → ℝ, Measurable s → Integrable s (μ.map fun ω => (H ω, f ω)) →
      ∫ ω, s (H ω, f ω) ∂μ = ∫ a, ∫ y, s (a, y) ∂(condDistrib f H μ a) ∂(μ.map H) := by
    intro s hs hsi
    rw [← integral_map (hH.prodMk hf).aemeasurable hs.aestronglyMeasurable, hmap,
      Measure.integral_compProd (hmap ▸ hsi)]
  have hQ := hint sQ hsQm hQi
  have hP := hint sP hsPm hPi
  have hQi' : Integrable (fun a => ∫ y, sQ (a, y) ∂(condDistrib f H μ a)) (μ.map H) :=
    (hmap ▸ hQi).integral_compProd
  have hPi' : Integrable (fun a => ∫ y, sP (a, y) ∂(condDistrib f H μ a)) (μ.map H) :=
    (hmap ▸ hPi).integral_compProd
  have heq : (∫ ω, sQ (H ω, f ω) ∂μ) - (∫ ω, sP (H ω, f ω) ∂μ) =
      ∫ a, (∫ y, sQ (a, y) ∂(condDistrib f H μ a) -
        ∫ y, sP (a, y) ∂(condDistrib f H μ a)) ∂(μ.map H) := by
    rw [hQ, hP, integral_sub hQi' hPi']
  refine ⟨heq, ?_⟩
  rw [heq, integral_pos_iff_support_of_nonneg (fun a => hD0 a) (hQi'.sub hPi')]
  have : Function.support (fun a => ∫ y, sQ (a, y) ∂(condDistrib f H μ a) -
      ∫ y, sP (a, y) ∂(condDistrib f H μ a)) = {a | Q a ≠ condDistrib f H μ a} := by
    ext a; simp only [Function.mem_support, Set.mem_ofPred_eq]; exact hDpos a
  rw [this]

end Prop5

end CompositeExt

#print axioms CompositeExt.prop3_cov_zero
#print axioms CompositeExt.prop3_indep
#print axioms CompositeExt.condExp_drop_indep
#print axioms CompositeExt.prop3
#print axioms CompositeExt.prop5
