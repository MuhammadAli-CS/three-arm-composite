/-
Main paper, Theorem 2(a) in general: for jointly Gaussian `(vec H, z')` and `U = A H`,
`Law(z' ∣ H) = Law(z' ∣ AH)` iff `Cov(z', R) = 0`, where `R = vec H - P·AH` is the
regression residual. `P` plays the role of `Σ_{H,AH} Σ_{AH}⁺`; we prove that such a `P`
always exists (no Moore–Penrose identities needed).
-/
import Leanproj.Extensions8
import Leanproj.Props2

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped ENNReal NNReal

namespace CompositeExt

section Thm2a

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariance matrix of a random vector. -/
noncomputable def covMat (X : Ω → ι → ℝ) (μ : Measure Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j => cov[fun ω => X ω i, fun ω => X ω j; μ]

lemma covMat_transpose (X : Ω → ι → ℝ) : (covMat X μ)ᵀ = covMat X μ := by
  ext i j; simp [covMat, covariance_comm]

/-- Covariances of linear images: `Cov(AX, BX) = A Σ Bᵀ`. -/
lemma cov_mulVec {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (A : Matrix κ₁ ι ℝ) (B : Matrix κ₂ ι ℝ)
    (a : κ₁) (b : κ₂) :
    cov[fun ω => (A *ᵥ X ω) a, fun ω => (B *ᵥ X ω) b; μ] = (A * covMat X μ * Bᵀ) a b := by
  have e1 : (fun ω => (A *ᵥ X ω) a) = ∑ i, fun ω => A a i * X ω i := by
    ext ω; simp [mulVec, dotProduct, Finset.sum_apply]
  have e2 : (fun ω => (B *ᵥ X ω) b) = ∑ i, fun ω => B b i * X ω i := by
    ext ω; simp [mulVec, dotProduct, Finset.sum_apply]
  rw [e1, e2, covariance_sum_sum (fun i => (hX i).const_mul _)
    (fun j => (hX j).const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  simp only [Matrix.mul_apply, covMat, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma memLp_mulVec {κ : Type*} [Fintype κ] {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (A : Matrix κ ι ℝ) (a : κ) :
    MemLp (fun ω => (A *ᵥ X ω) a) 2 μ := by
  have : (fun ω => (A *ᵥ X ω) a) = ∑ i, fun ω => A a i * X ω i := by
    ext ω; simp [mulVec, dotProduct, Finset.sum_apply]
  rw [this]
  exact memLp_finsetSum' _ fun i _ => (hX i).const_mul _

lemma covMat_posSemidef {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    (covMat X μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; simp [covMat, covariance_comm]
  · let r : Matrix Unit ι ℝ := Matrix.of fun _ i => x i
    have h := cov_mulVec hX r r () ()
    have hv : (r * covMat X μ * rᵀ) () () = star x ⬝ᵥ covMat X μ *ᵥ x := by
      simp [r, Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [← hv, ← h, covariance_self (memLp_mulVec hX r ()).aemeasurable]
    exact variance_nonneg _ _

/-- **Regression matrices exist.** For any `M` and `L`, some `P` makes `(M - P L) Σ Lᵀ = 0`,
i.e. the residual `MX - P(LX)` is uncorrelated with `LX`. (This is what `Σ_{MX,LX}Σ_{LX}⁺`
does in the written proof; here no pseudo-inverse identity is needed.) -/
lemma exists_regression {κ Lam : Type*} [Fintype κ] [Fintype Lam] [DecidableEq Lam]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (M : Matrix κ ι ℝ) (L : Matrix Lam ι ℝ) :
    ∃ P : Matrix κ Lam ℝ, (M - P * L) * S * Lᵀ = 0 := by
  -- kernel inclusion: `L S Lᵀ c = 0 → M S Lᵀ c = 0`
  have hT : (L * S * Lᵀ).PosSemidef := by
    simpa [Matrix.mul_assoc] using hS.mul_mul_conjTranspose_same L
  have hker : LinearMap.ker (Matrix.toLin' (L * S * Lᵀ)) ≤
      LinearMap.ker (Matrix.toLin' (M * S * Lᵀ)) := by
    intro c hc
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hc ⊢
    have h0 : star (Lᵀ *ᵥ c) ⬝ᵥ S *ᵥ (Lᵀ *ᵥ c) = 0 := by
      have : star c ⬝ᵥ (L * S * Lᵀ) *ᵥ c = 0 := by rw [hc]; simp
      simpa [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        ← Matrix.mulVec_transpose, Matrix.mul_assoc, star_trivial] using this
    have := hS.dotProduct_mulVec_zero_iff.1 h0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero]
  -- factor through the range
  set g := Matrix.toLin' (L * S * Lᵀ)
  set f := Matrix.toLin' (M * S * Lᵀ)
  let f' : LinearMap.range g →ₗ[ℝ] (κ → ℝ) :=
    ((LinearMap.ker g).liftQ f hker).comp (g.quotKerEquivRange.symm : _ →ₗ[ℝ] _)
  obtain ⟨C, hC⟩ := LinearMap.exists_extend f'
  have hfac : f = C.comp g := by
    refine LinearMap.ext fun x => ?_
    have := congrArg (fun F => F ⟨g x, LinearMap.mem_range_self g x⟩) hC
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [LinearMap.comp_apply, this]
    simp [f', LinearMap.quotKerEquivRange_symm_apply_image]
  refine ⟨LinearMap.toMatrix' C, ?_⟩
  have : M * S * Lᵀ = LinearMap.toMatrix' C * (L * S * Lᵀ) := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul (LinearMap.toMatrix' C), Matrix.toLin'_toMatrix']
    exact hfac
  rw [Matrix.sub_mul, Matrix.sub_mul, this]
  simp only [Matrix.mul_assoc, sub_self]

variable {X : Ω → ι → ℝ}

lemma measurable_mulVec_comp (hXm : Measurable X) {κ : Type*} [Fintype κ] (M : Matrix κ ι ℝ) :
    Measurable fun ω => M *ᵥ X ω :=
  (Continuous.measurable (by fun_prop : Continuous fun x : ι → ℝ => M *ᵥ x)).comp hXm

lemma gauss_pair {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (hG : HasGaussianLaw X μ)
    (A : Matrix κ₁ ι ℝ) (B : Matrix κ₂ ι ℝ) :
    HasGaussianLaw (fun ω => (fun a => (A *ᵥ X ω) a, fun b => (B *ᵥ X ω) b)) μ :=
  hG.map_fun ((Matrix.toLin' A).toContinuousLinearMap.prod (Matrix.toLin' B).toContinuousLinearMap)

lemma indep_of_cov_zero {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (hG : HasGaussianLaw X μ)
    (A : Matrix κ₁ ι ℝ) (B : Matrix κ₂ ι ℝ) (hAB : A * covMat X μ * Bᵀ = 0) :
    IndepFun (fun ω => A *ᵥ X ω) (fun ω => B *ᵥ X ω) μ := by
  have hX2 : ∀ i, MemLp (fun ω => X ω i) 2 μ := fun i => (hG.eval i).memLp_two
  have := (gauss_pair hG A B).indepFun_of_covariance_eval
    (X := fun a ω => (A *ᵥ X ω) a) (Y := fun b ω => (B *ᵥ X ω) b)
    (fun a b => by rw [cov_mulVec hX2 A B a b, hAB]; rfl)
  exact this


/-- The `⇐` direction of `thm2a`. -/
theorem thm2a_mpr {ιV ιZ ιU : Type*} [Fintype ιV] [Fintype ιZ] [Fintype ιU]
    (hXm : Measurable X) (hG : HasGaussianLaw X μ)
    (MV : Matrix ιV ι ℝ) (MZ : Matrix ιZ ι ℝ) (L : Matrix ιU ιV ℝ) (P : Matrix ιV ιU ℝ)
    (hP : (MV - P * (L * MV)) * covMat X μ * (L * MV)ᵀ = 0)
    (hC : MZ * covMat X μ * (MV - P * (L * MV))ᵀ = 0)
    (B : Set (ιZ → ℝ)) (hB : MeasurableSet B) :
    μ⟦(fun ω => MZ *ᵥ X ω) ⁻¹' B | MeasurableSpace.comap (fun ω => MV *ᵥ X ω) inferInstance⟧
      =ᵐ[μ] μ⟦(fun ω => MZ *ᵥ X ω) ⁻¹' B |
        MeasurableSpace.comap (fun ω => (L * MV) *ᵥ X ω) inferInstance⟧ := by
  classical
  set S := covMat X μ
  set ML := L * MV
  set MR := MV - P * ML
  have hX2 : ∀ i, MemLp (fun ω => X ω i) 2 μ := fun i => (hG.eval i).memLp_two
  have hV0 := (measurable_mulVec_comp hXm MV).comap_le
  have hU0 := (measurable_mulVec_comp hXm ML).comap_le
  have hUV : MeasurableSpace.comap (fun ω => ML *ᵥ X ω) inferInstance ≤
      MeasurableSpace.comap (fun ω => MV *ᵥ X ω) inferInstance := by
    have : (fun ω => ML *ᵥ X ω) = (fun v => L *ᵥ v) ∘ fun ω => MV *ᵥ X ω := by
      funext ω; simp [ML, Matrix.mulVec_mulVec]
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Continuous.measurable (by fun_prop : Continuous fun v : ιV → ℝ => L *ᵥ v)).comap_le
  obtain ⟨Q, hQ⟩ := exists_regression (covMat_posSemidef hX2) MZ ML
  set MZr := MZ - Q * ML
  set MW : Matrix (ιU ⊕ ιV) ι ℝ := Matrix.fromRows ML MR
  have hLR : ML * S * MRᵀ = 0 := by
    have := congrArg Matrix.transpose hP
    simpa [Matrix.transpose_mul, S, covMat_transpose, Matrix.mul_assoc] using this
  have hW : MZr * S * MWᵀ = 0 := by
    ext k s
    rcases s with i | j
    · have : (MZr * S * MWᵀ) k (Sum.inl i) = (MZr * S * MLᵀ) k i := by
        simp [MW, Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      rw [this, hQ]; rfl
    · have : (MZr * S * MWᵀ) k (Sum.inr j) = (MZr * S * MRᵀ) k j := by
        simp [MW, Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      rw [this]
      have h2 : MZr * S * MRᵀ = MZ * S * MRᵀ - Q * (ML * S * MRᵀ) := by
        simp only [MZr, Matrix.sub_mul, Matrix.mul_assoc]
      rw [h2, hC, hLR, Matrix.mul_zero, sub_zero]; rfl
  have hindW : IndepFun (fun ω => MZr *ᵥ X ω) (fun ω => MW *ᵥ X ω) μ :=
    indep_of_cov_zero hG MZr MW hW
  set G : (ιU ⊕ ιV → ℝ) → (ιV → ℝ) := fun w => (fun j => w (Sum.inr j)) + P *ᵥ (fun i => w (Sum.inl i))
  have hGm : Measurable G := Continuous.measurable (by fun_prop)
  have hGW : G ∘ (fun ω => MW *ᵥ X ω) = fun ω => MV *ᵥ X ω := by
    funext ω
    have h1 : (fun j => (MW *ᵥ X ω) (Sum.inr j)) = MR *ᵥ X ω := by
      funext j; simp [MW, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    have h2 : (fun i => (MW *ᵥ X ω) (Sum.inl i)) = ML *ᵥ X ω := by
      funext i; simp [MW, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    simp only [Function.comp_apply, G, h1, h2, MR, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    abel
  have hindV : IndepFun (fun ω => MV *ᵥ X ω) (fun ω => MZr *ᵥ X ω) μ := by
    have := (hindW.comp measurable_id hGm).symm
    rw [hGW] at this
    exact this
  have hVm := measurable_mulVec_comp hXm MV
  have hZrm := measurable_mulVec_comp hXm MZr
  set f : (ιV → ℝ) × (ιZ → ℝ) → ℝ := fun p => B.indicator (fun _ => (1 : ℝ)) (Q *ᵥ (L *ᵥ p.1) + p.2)
  have hf : Measurable f :=
    (measurable_const.indicator hB).comp (Continuous.measurable (by fun_prop))
  set A := (fun ω => MZ *ᵥ X ω) ⁻¹' B
  have hAeq : (A.indicator fun _ => (1 : ℝ)) = fun ω => f (MV *ᵥ X ω, MZr *ᵥ X ω) := by
    funext ω
    have : MZ *ᵥ X ω = Q *ᵥ (L *ᵥ (MV *ᵥ X ω)) + MZr *ᵥ X ω := by
      simp only [MZr, ML, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
    simp only [f, A, Set.indicator, Set.mem_preimage, this]
  have hint : Integrable (fun ω => f (MV *ᵥ X ω, MZr *ᵥ X ω)) μ := by
    rw [← hAeq]; exact (integrable_const 1).indicator (measurable_mulVec_comp hXm MZ hB)
  set φ : (ιU → ℝ) → ℝ := fun u => ∫ e, B.indicator (fun _ => (1 : ℝ)) (Q *ᵥ u + e) ∂(μ.map fun ω => MZr *ᵥ X ω)
  have hφ : StronglyMeasurable φ := by
    have hg : StronglyMeasurable (fun p : (ιU → ℝ) × (ιZ → ℝ) =>
        B.indicator (fun _ => (1 : ℝ)) (Q *ᵥ p.1 + p.2)) :=
      ((measurable_const.indicator hB).comp
        (Continuous.measurable (by fun_prop))).stronglyMeasurable
    exact hg.integral_prod_right'
  have hVeq : μ⟦A | MeasurableSpace.comap (fun ω => MV *ᵥ X ω) inferInstance⟧ =ᵐ[μ] fun ω => φ (ML *ᵥ X ω) := by
    have h1 := condExp_prod_ae_eq_integral_condDistrib hVm hZrm.aemeasurable
      hf.stronglyMeasurable hint
    have h2 := (indepFun_iff_condDistrib_ae_eq_const hVm.aemeasurable
      hZrm.aemeasurable).1 hindV
    have h3 := ae_of_ae_map hVm.aemeasurable h2
    rw [hAeq]
    filter_upwards [h1, h3] with ω h1ω h3ω
    rw [h1ω, h3ω, Kernel.const_apply]
    simp only [f, φ, ML, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hφU : StronglyMeasurable[MeasurableSpace.comap (fun ω => ML *ᵥ X ω) inferInstance] (fun ω => φ (ML *ᵥ X ω)) :=
    (hφ.measurable.comp (comap_measurable (fun ω => ML *ᵥ X ω))).stronglyMeasurable
  have hφi : Integrable (fun ω => φ (ML *ᵥ X ω)) μ := integrable_condExp.congr hVeq
  have hUeq : μ⟦A | MeasurableSpace.comap (fun ω => ML *ᵥ X ω) inferInstance⟧ =ᵐ[μ] fun ω => φ (ML *ᵥ X ω) := by
    refine (condExp_condExp_of_le hUV hV0).symm.trans ?_
    refine (condExp_congr_ae hVeq).trans ?_
    rw [condExp_of_stronglyMeasurable hU0 hφU hφi]
  exact hVeq.trans hUeq.symm

/-- **Main paper, Theorem 2(a), general Gaussian case.** Let `X` be a Gaussian vector (the
stacked `(vec H, z')`), `V = M_V X` (that is `vec H`), `Z = M_Z X` (the targets `z'`),
`U = L V` (that is `AH`), and let `P` be any regression matrix of `V` on `U`
(`Cov(V - PU, U) = 0`; one always exists by `exists_regression`). With `R = V - PU`:
`P(Z ∈ B ∣ V) = P(Z ∈ B ∣ U)` a.s. for every Borel `B` iff `Cov(Z, R) = 0`. -/
theorem thm2a {ιV ιZ ιU : Type*} [Fintype ιV] [Fintype ιZ] [Fintype ιU]
    (hXm : Measurable X) (hG : HasGaussianLaw X μ)
    (MV : Matrix ιV ι ℝ) (MZ : Matrix ιZ ι ℝ) (L : Matrix ιU ιV ℝ) (P : Matrix ιV ιU ℝ)
    (hP : (MV - P * (L * MV)) * covMat X μ * (L * MV)ᵀ = 0) :
    (∀ B : Set (ιZ → ℝ), MeasurableSet B →
      μ⟦(fun ω => MZ *ᵥ X ω) ⁻¹' B | MeasurableSpace.comap (fun ω => MV *ᵥ X ω) inferInstance⟧
        =ᵐ[μ] μ⟦(fun ω => MZ *ᵥ X ω) ⁻¹' B |
          MeasurableSpace.comap (fun ω => (L * MV) *ᵥ X ω) inferInstance⟧)
      ↔ MZ * covMat X μ * (MV - P * (L * MV))ᵀ = 0 := by
  classical
  set S := covMat X μ
  set ML := L * MV
  set MR := MV - P * ML
  have hX2 : ∀ i, MemLp (fun ω => X ω i) 2 μ := fun i => (hG.eval i).memLp_two
  set mV := MeasurableSpace.comap (fun ω => MV *ᵥ X ω) inferInstance
  set mU := MeasurableSpace.comap (fun ω => ML *ᵥ X ω) inferInstance
  set mZ := MeasurableSpace.comap (fun ω => MZ *ᵥ X ω) inferInstance
  have hV0 : mV ≤ m₀ := (measurable_mulVec_comp hXm MV).comap_le
  have hU0 : mU ≤ m₀ := (measurable_mulVec_comp hXm ML).comap_le
  have hZ0 : mZ ≤ m₀ := (measurable_mulVec_comp hXm MZ).comap_le
  have hUV : mU ≤ mV := by
    have : (fun ω => ML *ᵥ X ω) = (fun v => L *ᵥ v) ∘ fun ω => MV *ᵥ X ω := by
      funext ω; simp [ML, Matrix.mulVec_mulVec]
    simp only [mU, mV, this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Continuous.measurable (by fun_prop : Continuous fun v : ιV → ℝ => L *ᵥ v)).comap_le
  constructor
  · ----- (⇒)
    intro hyp
    ext k j
    rw [Matrix.zero_apply, ← cov_mulVec hX2 MZ MR k j]
    set ρ : Ω → ℝ := fun ω => (MR *ᵥ X ω) j - μ[fun ω => (MR *ᵥ X ω) j]
    set ζ : Ω → ℝ := fun ω => (MZ *ᵥ X ω) k - μ[fun ω => (MZ *ᵥ X ω) k]
    have hρ2 : MemLp ρ 2 μ := (memLp_mulVec hX2 MR j).sub (memLp_const _)
    have hζ2 : MemLp ζ 2 μ := (memLp_mulVec hX2 MZ k).sub (memLp_const _)
    have hρi : Integrable ρ μ := hρ2.integrable one_le_two
    -- ρ is σ(V)-measurable
    have hρV : StronglyMeasurable[mV] ρ := by
      have : (fun ω => (MR *ᵥ X ω) j) =
          (fun v => (v - P *ᵥ (L *ᵥ v)) j) ∘ fun ω => MV *ᵥ X ω := by
        funext ω; simp [MR, ML, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hm : Measurable[mV] (fun ω => (MR *ᵥ X ω) j) := by
        rw [this]
        exact (Continuous.measurable (by fun_prop)).comp (comap_measurable _)
      exact hm.stronglyMeasurable.sub stronglyMeasurable_const
    -- ρ is independent of σ(U), so E[ρ ∣ U] = E ρ = 0
    have hind : IndepFun (fun ω => MR *ᵥ X ω) (fun ω => ML *ᵥ X ω) μ :=
      indep_of_cov_zero hG MR ML hP
    have hρR : StronglyMeasurable[MeasurableSpace.comap (fun ω => MR *ᵥ X ω) inferInstance] ρ := by
      have hm : Measurable[MeasurableSpace.comap (fun ω => MR *ᵥ X ω) inferInstance]
          (fun ω => (MR *ᵥ X ω) j) :=
        (measurable_pi_apply j).comp (comap_measurable (fun ω => MR *ᵥ X ω))
      exact hm.stronglyMeasurable.sub stronglyMeasurable_const
    have hρU : μ[ρ | mU] =ᵐ[μ] 0 := by
      have h := condExp_indep_eq (measurable_mulVec_comp hXm MR).comap_le hU0 hρR ((IndepFun_iff_Indep _ _ _).1 hind)
      have hmean : μ[ρ] = 0 := by
        simp only [ρ]
        rw [integral_sub (memLp_mulVec hX2 MR j |>.integrable one_le_two)
          (integrable_const _), integral_const]
        simp
      rw [hmean] at h
      exact h
    -- hence ρ is orthogonal to every σ(Z)-event, i.e. E[ρ ∣ Z] = 0
    have hρZ : μ[ρ | mZ] =ᵐ[μ] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hZ0 hρi
        (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      obtain ⟨B, hB, rfl⟩ := hs
      set A := (fun ω => MZ *ᵥ X ω) ⁻¹' B
      have hA : MeasurableSet[m₀] A := measurable_mulVec_comp hXm MZ hB
      have hbdd : ∀ m : MeasurableSpace Ω, m ≤ m₀ →
          Integrable (fun ω => (μ⟦A | m⟧) ω * ρ ω) μ := fun m hm =>
        hρi.bdd_mul (c := 1) (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
          (CompositeProps.norm_condExp_indicator_le hm hA)
      have hiA : Integrable (A.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hA
      have hiAρ : Integrable ((A.indicator fun _ => (1 : ℝ)) * ρ) μ := by
        have : (A.indicator fun _ => (1 : ℝ)) * ρ = A.indicator ρ := by
          funext ω; by_cases h : ω ∈ A <;> simp [h]
        rw [this]; exact hρi.indicator hA
      have e0 : ∫ x in A, ρ x ∂μ = ∫ ω, ((A.indicator fun _ => (1 : ℝ)) * ρ) ω ∂μ := by
        rw [← integral_indicator hA]
        congr 1; funext ω; by_cases h : ω ∈ A <;> simp [h]
      have e1 : ∫ ω, ((A.indicator fun _ => (1 : ℝ)) * ρ) ω ∂μ
          = ∫ ω, (μ⟦A | mV⟧) ω * ρ ω ∂μ := by
        rw [← integral_condExp hV0]
        exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hρV hiAρ hiA)
      have e2 : ∫ ω, (μ⟦A | mV⟧) ω * ρ ω ∂μ = ∫ ω, (μ⟦A | mU⟧) ω * ρ ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hyp B hB] with ω h
        rw [h]
      have e3 : ∫ ω, (μ⟦A | mU⟧) ω * ρ ω ∂μ = 0 := by
        have h1 : μ[(μ⟦A | mU⟧) * ρ | mU] =ᵐ[μ] (μ⟦A | mU⟧) * μ[ρ | mU] :=
          condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp (hbdd mU hU0) hρi
        have : ∫ ω, (μ⟦A | mU⟧) ω * ρ ω ∂μ = ∫ ω, (μ[(μ⟦A | mU⟧) * ρ | mU]) ω ∂μ :=
          (integral_condExp hU0).symm
        rw [this, integral_congr_ae h1]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hρU] with ω h
        simp [h]
      rw [e0, e1, e2, e3]; simp
    -- conclude `Cov(Z_k, R_j) = E[ζ ρ] = E[ζ E[ρ ∣ Z]] = 0`
    have hζZ : StronglyMeasurable[mZ] ζ := by
      have hm : Measurable[mZ] (fun ω => (MZ *ᵥ X ω) k) :=
        (measurable_pi_apply k).comp (comap_measurable (fun ω => MZ *ᵥ X ω))
      exact hm.stronglyMeasurable.sub stronglyMeasurable_const
    have hζρ : Integrable (ζ * ρ) μ := hζ2.integrable_mul hρ2
    show ∫ ω, ζ ω * ρ ω ∂μ = 0
    have : ∫ ω, ζ ω * ρ ω ∂μ = ∫ ω, (μ[ζ * ρ | mZ]) ω ∂μ := (integral_condExp hZ0).symm
    rw [this, integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left hζZ hζρ hρi)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hρZ] with ω h
    simp [h]
  · intro hC B hB
    exact thm2a_mpr hXm hG MV MZ L P hP hC B hB

/-- **Theorem 2(a) in the paper's form (C):** `z' ⊥ H ∣ AH` (product rule for conditional
probabilities) iff `Cov(z', R) = 0`. -/
theorem thm2a_condIndep {ιV ιZ ιU : Type*} [Fintype ιV] [Fintype ιZ] [Fintype ιU]
    (hXm : Measurable X) (hG : HasGaussianLaw X μ)
    (MV : Matrix ιV ι ℝ) (MZ : Matrix ιZ ι ℝ) (L : Matrix ιU ιV ℝ) (P : Matrix ιV ιU ℝ)
    (hP : (MV - P * (L * MV)) * covMat X μ * (L * MV)ᵀ = 0) :
    (∀ s t, MeasurableSet[MeasurableSpace.comap (fun ω => MZ *ᵥ X ω) inferInstance] s →
      MeasurableSet[MeasurableSpace.comap (fun ω => MV *ᵥ X ω) inferInstance] t →
      μ⟦s ∩ t | MeasurableSpace.comap (fun ω => (L * MV) *ᵥ X ω) inferInstance⟧ =ᵐ[μ]
        μ⟦s | MeasurableSpace.comap (fun ω => (L * MV) *ᵥ X ω) inferInstance⟧ *
        μ⟦t | MeasurableSpace.comap (fun ω => (L * MV) *ᵥ X ω) inferInstance⟧)
      ↔ MZ * covMat X μ * (MV - P * (L * MV))ᵀ = 0 := by
  have hUV : MeasurableSpace.comap (fun ω => (L * MV) *ᵥ X ω) inferInstance ≤
      MeasurableSpace.comap (fun ω => MV *ᵥ X ω) inferInstance := by
    have : (fun ω => (L * MV) *ᵥ X ω) = (fun v => L *ᵥ v) ∘ fun ω => MV *ᵥ X ω := by
      funext ω; simp [Matrix.mulVec_mulVec]
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Continuous.measurable (by fun_prop : Continuous fun v : ιV → ℝ => L *ᵥ v)).comap_le
  rw [CompositeProps.condIndep_prod_iff hUV (measurable_mulVec_comp hXm MV).comap_le
    (measurable_mulVec_comp hXm MZ).comap_le, ← thm2a hXm hG MV MZ L P hP]
  constructor
  · intro h B hB
    exact h _ ⟨B, hB, rfl⟩
  · rintro h s ⟨B, hB, rfl⟩
    exact h B hB

end Thm2a

end CompositeExt

#print axioms CompositeExt.thm2a
#print axioms CompositeExt.thm2a_condIndep
#print axioms CompositeExt.exists_regression
