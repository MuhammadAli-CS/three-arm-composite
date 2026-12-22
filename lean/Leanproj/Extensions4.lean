import Leanproj.ExtImports

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal

namespace CompositeExt

/-! ## Gaussian conditioning (the representation `h(x) = μ_h(x;H) + ε`, `ε ⊥ H`)

Both Ricky's formalisation and ours took this as an assumption. Here it is derived from
Mathlib's Gaussian measures: for jointly Gaussian `(H, Y)` with invertible `K = Cov(H)`,
the kriging residual `ε = Y - Σ wᵢ Hᵢ` with `w = K⁻¹ k` is uncorrelated with `H`, hence
independent of it, and so `P(φ(Y) | H) = ∫ φ(Σ wᵢ Hᵢ + e) d(law ε)(e)`. -/

section Conditioning

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {n : ℕ}

/-- Linear map `(v, y) ↦ (y - Σ wᵢ vᵢ, v)`. -/
noncomputable def residualMap (w : Fin n → ℝ) :
    ((Fin n → ℝ) × ℝ) →L[ℝ] ((Unit → ℝ) × (Fin n → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (fun _ => p.2 - ∑ i, w i * p.1 i, p.1)
      map_add' := by
        intro p q
        ext <;> simp [Finset.sum_add_distrib, mul_add] <;> ring
      map_smul' := by
        intro c p
        ext
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum, mul_sub]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring
        · simp }

theorem gp_conditioning {H : Fin n → Ω → ℝ} {Y : Ω → ℝ}
    (hHm : ∀ i, Measurable (H i)) (hYm : Measurable Y)
    (hG : HasGaussianLaw (fun ω => (fun i => H i ω, Y ω)) μ)
    (hK : IsUnit (Matrix.of fun i j => cov[H i, H j; μ]).det) :
    let K := Matrix.of fun i j => cov[H i, H j; μ]
    let w := K⁻¹ *ᵥ (fun j => cov[H j, Y; μ])
    let ε := fun ω => Y ω - ∑ i, w i * H i ω
    (∀ j, cov[ε, H j; μ] = 0) ∧
    IndepFun (fun ω i => H i ω) ε μ ∧
    cov[ε, ε; μ] = cov[Y, Y; μ] - ∑ i, w i * cov[H i, Y; μ] ∧
    μ.map ε = gaussianReal (μ[ε]) (Var[ε; μ]).toNNReal ∧
    (∀ φ : ℝ → ℝ, Measurable φ → ∀ C : ℝ, (∀ x, |φ x| ≤ C) →
      μ[fun ω => φ (Y ω) | MeasurableSpace.comap (fun ω i => H i ω) inferInstance] =ᵐ[μ]
        fun ω => ∫ e, φ (∑ i, w i * H i ω + e) ∂(μ.map ε)) := by
  intro K w ε
  have hP : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  have hHv : HasGaussianLaw (fun ω i => H i ω) μ := hG.fst
  have hHi : ∀ i, HasGaussianLaw (H i) μ := fun i => hHv.eval i
  have hY : HasGaussianLaw Y μ := hG.snd
  have hL2H : ∀ i, MemLp (H i) 2 μ := fun i => (hHi i).memLp_two
  have hL2Y : MemLp Y 2 μ := hY.memLp_two
  have hsumL2 : MemLp (fun ω => ∑ i, w i * H i ω) 2 μ := by
    have : (fun ω => ∑ i, w i * H i ω) = ∑ i, (fun ω => w i * H i ω) := by
      ext ω; simp [Finset.sum_apply]
    rw [this]
    exact memLp_finsetSum' (s := Finset.univ) (fun i _ => (hL2H i).const_mul (w i))
  have hεL2 : MemLp ε 2 μ := hL2Y.sub hsumL2
  have hsumfun : (fun ω => ∑ i, w i * H i ω) = ∑ i, (fun ω => w i * H i ω) := by
    ext ω; simp [Finset.sum_apply]
  have hεfun : ε = Y - fun ω => ∑ i, w i * H i ω := rfl
  -- covariance of the residual with each Hⱼ
  have hcov : ∀ j, cov[ε, H j; μ] = 0 := by
    intro j
    rw [hεfun, covariance_sub_left hL2Y hsumL2 (hL2H j), hsumfun,
      covariance_sum_left (fun i => (hL2H i).const_mul (w i)) (hL2H j)]
    simp_rw [covariance_const_mul_left]
    have hKw : K *ᵥ w = fun j => cov[H j, Y; μ] := by
      show K *ᵥ (K⁻¹ *ᵥ _) = _
      rw [mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
    have := congrFun hKw j
    simp only [K, mulVec, dotProduct, Matrix.of_apply] at this
    rw [covariance_comm Y (H j)]
    have hsym : ∑ i, w i * cov[H i, H j; μ] = ∑ i, cov[H j, H i; μ] * w i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [covariance_comm]; ring
    rw [hsym, this, sub_self]
  -- joint Gaussian law of (ε, H)
  have hGL : HasGaussianLaw (fun ω => ((fun _ : Unit => ε ω), fun j => H j ω)) μ :=
    hG.map_fun (residualMap w)
  have hind0 : IndepFun (fun ω (_ : Unit) => ε ω) (fun ω j => H j ω) μ :=
    hGL.indepFun_of_covariance_eval (X := fun _ => ε) (Y := H) (fun _ j => hcov j)
  have hind : IndepFun (fun ω i => H i ω) ε μ := by
    have := hind0.symm.comp measurable_id (measurable_pi_apply ())
    exact this
  -- variance of the residual
  have hvar : cov[ε, ε; μ] = cov[Y, Y; μ] - ∑ i, w i * cov[H i, Y; μ] := by
    have h1 : cov[ε, ε; μ] = cov[Y, ε; μ] := by
      rw [show cov[ε, ε; μ] = cov[Y - fun ω => ∑ i, w i * H i ω, ε; μ] from rfl,
        covariance_sub_left hL2Y hsumL2 hεL2, hsumfun,
        covariance_sum_left (fun i => (hL2H i).const_mul (w i)) hεL2]
      simp_rw [covariance_const_mul_left, covariance_comm (H _) ε, hcov]
      simp
    rw [h1, show cov[Y, ε; μ] = cov[Y, Y - fun ω => ∑ i, w i * H i ω; μ] from rfl,
      covariance_sub_right hL2Y hL2Y hsumL2, hsumfun,
      covariance_sum_right (fun i => (hL2H i).const_mul (w i)) hL2Y]
    simp_rw [covariance_const_mul_right, covariance_comm Y (H _)]
  have hεG : HasGaussianLaw ε μ := hGL.fst.eval ()
  refine ⟨hcov, hind, hvar, hεG.map_eq_gaussianReal, ?_⟩
  -- conditional law
  intro φ hφ C hC
  have hHvm : Measurable (fun ω i => H i ω) := measurable_pi_iff.2 hHm
  have hεm : Measurable ε := by
    have : Measurable (Y - fun ω => ∑ i, w i * H i ω) :=
      hYm.sub (Finset.measurable_fun_sum _ fun i _ => (hHm i).const_mul (w i))
    exact this
  let f : (Fin n → ℝ) × ℝ → ℝ := fun p => φ (∑ i, w i * p.1 i + p.2)
  have hfm : StronglyMeasurable f := (hφ.comp (by fun_prop)).stronglyMeasurable
  have hYeq : (fun ω => φ (Y ω)) = fun ω => f ((fun i => H i ω), ε ω) := by
    ext ω; simp [f, ε]
  have hint : Integrable (fun ω => f ((fun i => H i ω), ε ω)) μ :=
    Integrable.of_bound (hfm.measurable.comp (hHvm.prodMk hεm)).aestronglyMeasurable C
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC _)
  rw [hYeq]
  have h1 := condExp_prod_ae_eq_integral_condDistrib hHvm hεm.aemeasurable hfm hint
  have h2 := (indepFun_iff_condDistrib_ae_eq_const hHvm.aemeasurable hεm.aemeasurable).1 hind
  have h3 := ae_of_ae_map hHvm.aemeasurable h2
  filter_upwards [h1, h3] with ω h1ω h3ω
  rw [h1ω, h3ω, Kernel.const_apply]

end Conditioning

/-! ## Proposition 4(a): garbling cannot help (Bayes-risk step) -/

section Garbling

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Proposition 4(a), risk step.** Let `X` be everything Composite sees together with the
target (e.g. `(f(x), H̃)`), and let the black-box data be `Φ(H̃, ε')` with `ε'` independent of
`X`. Any black-box decision rule has loss `ψ(X, ε')` for some measurable `ψ`. Then some fixed
value `e` of the extra noise gives a rule that uses Composite's data only, `x ↦ ψ(x, e)`, with
expected loss at most that of the black-box rule. Hence the Bayes risk of Composite is at most
that of BlackBox-Induced. -/
theorem garbling_risk {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → β} {E : Ω → γ} (hX : Measurable X) (hE : Measurable E)
    (hind : IndepFun X E μ) {ψ : β × γ → ℝ} (hψ : StronglyMeasurable ψ)
    (hint : Integrable (fun ω => ψ (X ω, E ω)) μ) :
    ∃ e : γ, Integrable (fun ω => ψ (X ω, e)) μ ∧
      ∫ ω, ψ (X ω, e) ∂μ ≤ ∫ ω, ψ (X ω, E ω) ∂μ := by
  have hprod : μ.map (fun ω => (X ω, E ω)) = (μ.map X).prod (μ.map E) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hE.aemeasurable
  have hint' : Integrable ψ ((μ.map X).prod (μ.map E)) := by
    rw [← hprod, integrable_map_measure hψ.aestronglyMeasurable
      (hX.prodMk hE).aemeasurable]
    exact hint
  have hR : Integrable (fun e => ∫ x, ψ (x, e) ∂(μ.map X)) (μ.map E) :=
    hint'.integral_prod_right
  have hae := hint'.prod_left_ae
  rw [ae_iff] at hae
  obtain ⟨e, he, hle⟩ := exists_notMem_null_le_integral hR hae
  have hie : Integrable (fun x => ψ (x, e)) (μ.map X) := by
    by_contra h; exact he h
  have hψe : StronglyMeasurable (fun x => ψ (x, e)) :=
    hψ.comp_measurable (measurable_id.prodMk measurable_const)
  refine ⟨e, ?_, ?_⟩
  · exact (integrable_map_measure hψe.aestronglyMeasurable hX.aemeasurable).1 hie
  · have h1 : ∫ ω, ψ (X ω, e) ∂μ = ∫ x, ψ (x, e) ∂(μ.map X) :=
      (integral_map hX.aemeasurable hψe.aestronglyMeasurable).symm
    have h2 : ∫ ω, ψ (X ω, E ω) ∂μ = ∫ e, ∫ x, ψ (x, e) ∂(μ.map X) ∂(μ.map E) := by
      rw [← integral_prod_symm ψ hint', ← hprod,
        integral_map (hX.prodMk hE).aemeasurable hψ.aestronglyMeasurable]
    rw [h1, h2]
    exact hle

end Garbling

end CompositeExt

#print axioms CompositeExt.gp_conditioning
#print axioms CompositeExt.garbling_risk
