/-
The size theorem from the Gaussian process model.

`h_1, …, h_m` are independent; for each `j`, `(H_j, Y_j) = (h_j(X), h_j(x))` is jointly Gaussian
with invertible `Cov(H_j)`. Composite sees all `H_j`; BlackBox-Induced sees any coarser data.
-/
import Leanproj.Hermite3
import Leanproj.Extensions4
import Leanproj.Quantify

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

namespace SizeGP

open Herm

local notation "γ" => gaussianReal 0 1

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype ι] {n : ℕ}

/-- The model: independent GPs observed at `n` points (`H j i`) and queried at `x` (`Y j`). -/
structure Model (μ : Measure Ω) (H : ι → Fin n → Ω → ℝ) (Y : ι → Ω → ℝ) : Prop where
  mH : ∀ j i, Measurable (H j i)
  mY : ∀ j, Measurable (Y j)
  gauss : ∀ j, HasGaussianLaw (fun ω => (fun i => H j i ω, Y j ω)) μ
  indep : iIndepFun (fun j ω => (fun i => H j i ω, Y j ω)) μ
  gram : ∀ j, IsUnit (Matrix.of fun i k => cov[H j i, H j k; μ]).det
  var_pos : ∀ j, 0 < Var[Y j; μ]

variable (μ) (H : ι → Fin n → Ω → ℝ) (Y : ι → Ω → ℝ)

/-- Kriging weights `w_j = K_j⁻¹ k_j(X,x)`. -/
noncomputable def w (j : ι) : Fin n → ℝ :=
  (Matrix.of fun i k => cov[H j i, H j k; μ])⁻¹ *ᵥ fun i => cov[H j i, Y j; μ]

/-- Prior standard deviation `s_j`. -/
noncomputable def sd (j : ι) : ℝ := √(Var[Y j; μ])

/-- `R_j`, with `R_j² = w_jᵀ K_j w_j / s_j²`. -/
noncomputable def R (j : ι) : ℝ :=
  √((w μ H Y j ⬝ᵥ (Matrix.of fun i k => cov[H j i, H j k; μ]) *ᵥ w μ H Y j) / Var[Y j; μ])

/-- What the design says about `h_j(x)`: `w_jᵀ (H_j - m_j(X))`. -/
noncomputable def D (j : ι) (ω : Ω) : ℝ := ∑ i, w μ H Y j i * (H j i ω - μ[H j i])

/-- The kriging residual. -/
noncomputable def res (j : ι) (ω : Ω) : ℝ := Y j ω - μ[Y j] - D μ H Y j ω

/-- Everything Composite sees. -/
abbrev sigH : MeasurableSpace Ω := MeasurableSpace.comap (fun ω j i => H j i ω) inferInstance

variable {μ H Y}

section One

variable (M : Model μ H Y)
include M

lemma prob : IsProbabilityMeasure μ ∨ IsEmpty ι := by
  by_cases h : Nonempty ι
  · exact Or.inl (M.gauss h.some).isProbabilityMeasure
  · exact Or.inr (not_nonempty_iff.1 h)

lemma R_nonneg (j : ι) : 0 ≤ R μ H Y j := Real.sqrt_nonneg _

lemma Kw (j : ι) : (Matrix.of fun i k => cov[H j i, H j k; μ]) *ᵥ w μ H Y j
    = fun i => cov[H j i, Y j; μ] := by
  rw [w, mulVec_mulVec, mul_nonsing_inv _ (M.gram j), one_mulVec]

lemma sd_pos (j : ι) : 0 < sd μ Y j := Real.sqrt_pos.2 (M.var_pos j)

lemma sd_sq (j : ι) : sd μ Y j ^ 2 = Var[Y j; μ] := Real.sq_sqrt (M.var_pos j).le

/-- One component: the known part and the residual are independent centred normals with
variances `s²R²` and `s²(1-R²)`. -/
lemma one (j : ι) :
    R μ H Y j ≤ 1 ∧
    μ.map (D μ H Y j) = (γ).map (fun x => sd μ Y j * R μ H Y j * x) ∧
    μ.map (res μ H Y j) = (γ).map (fun x => sd μ Y j * cs (R μ H Y j) * x) ∧
    IndepFun (fun ω i => H j i ω) (res μ H Y j) μ ∧
    (sd μ Y j * R μ H Y j) ^ 2
      = w μ H Y j ⬝ᵥ (Matrix.of fun i k => cov[H j i, H j k; μ]) *ᵥ w μ H Y j := by
  have hP : IsProbabilityMeasure μ := (M.gauss j).isProbabilityMeasure
  obtain ⟨-, hind, hvar, hlaw, -⟩ := CompositeExt.gp_conditioning (M.mH j) (M.mY j) (M.gauss j)
    (M.gram j)
  change IndepFun (fun ω i => H j i ω) (fun ω => Y j ω - ∑ i, w μ H Y j i * H j i ω) μ at hind
  change cov[fun ω => Y j ω - ∑ i, w μ H Y j i * H j i ω,
    fun ω => Y j ω - ∑ i, w μ H Y j i * H j i ω; μ]
      = cov[Y j, Y j; μ] - ∑ i, w μ H Y j i * cov[H j i, Y j; μ] at hvar
  change μ.map (fun ω => Y j ω - ∑ i, w μ H Y j i * H j i ω) = _ at hlaw
  set e := fun ω => Y j ω - ∑ i, w μ H Y j i * H j i ω with he
  have hHv : HasGaussianLaw (fun ω i => H j i ω) μ := (M.gauss j).fst
  have hL2 : ∀ i, MemLp (H j i) 2 μ := fun i => (hHv.eval i).memLp_two
  have hY2 : MemLp (Y j) 2 μ := (M.gauss j).snd.memLp_two
  have hem : Measurable e :=
    (M.mY j).sub (Finset.measurable_fun_sum _ fun i _ => (M.mH j i).const_mul _)
  have hquad : w μ H Y j ⬝ᵥ (Matrix.of fun i k => cov[H j i, H j k; μ]) *ᵥ w μ H Y j
      = ∑ i, w μ H Y j i * cov[H j i, Y j; μ] := by rw [Kw M]; rfl
  have hv0 := M.var_pos j
  -- variance of the known part
  have hDL : HasGaussianLaw (fun ω => ∑ i, w μ H Y j i * H j i ω) μ := by
    let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun v => ∑ i, w μ H Y j i * v i
        map_add' := by intro a b; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro a b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    exact hHv.map_fun L
  have hDvar : Var[fun ω => ∑ i, w μ H Y j i * H j i ω; μ]
      = ∑ i, w μ H Y j i * cov[H j i, Y j; μ] := by
    have hs : (fun ω => ∑ i, w μ H Y j i * H j i ω) = ∑ i, fun ω => w μ H Y j i * H j i ω := by
      ext ω; simp
    rw [← covariance_self hDL.aemeasurable, ← hquad]
    conv_lhs => rw [hs]
    rw [covariance_sum_left (fun i => (hL2 i).const_mul _)
      (memLp_finsetSum' _ fun i _ => (hL2 i).const_mul _)]
    simp_rw [covariance_const_mul_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covariance_sum_right (fun i => (hL2 i).const_mul _) (hL2 i)]
    simp_rw [covariance_const_mul_right]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have hev : Var[e; μ] = Var[Y j; μ] - ∑ i, w μ H Y j i * cov[H j i, Y j; μ] := by
    rw [← covariance_self hem.aemeasurable, hvar, covariance_self (M.mY j).aemeasurable]
  have hR2 : Var[Y j; μ] * R μ H Y j ^ 2 = ∑ i, w μ H Y j i * cov[H j i, Y j; μ] := by
    rw [R, Real.sq_sqrt (div_nonneg _ hv0.le), hquad, mul_div_cancel₀ _ hv0.ne']
    rw [hquad, ← hDvar]; exact variance_nonneg _ _
  have hR1 : R μ H Y j ≤ 1 := by
    have h1 := variance_nonneg e μ
    rw [hev, ← hR2] at h1
    have h2 : R μ H Y j ^ 2 ≤ 1 := by
      by_contra hc; push_neg at hc
      nlinarith
    nlinarith [R_nonneg M j]
  have hcs : cs (R μ H Y j) ^ 2 = 1 - R μ H Y j ^ 2 := by
    have := cs_sq (abs_le.2 ⟨by linarith [R_nonneg M j], hR1⟩); linarith
  -- centring
  have iH : ∀ i, Integrable (H j i) μ := fun i => (hL2 i).integrable one_le_two
  have mean_sum : ∫ ω, ∑ i, w μ H Y j i * H j i ω ∂μ = ∑ i, w μ H Y j i * μ[H j i] := by
    rw [integral_finsetSum _ fun i _ => (iH i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have eD : D μ H Y j = fun ω => (∑ i, w μ H Y j i * H j i ω)
      - ∫ ω, ∑ i, w μ H Y j i * H j i ω ∂μ := by
    ext ω; rw [mean_sum, D, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have eres : res μ H Y j = fun ω => e ω - μ[e] := by
    ext ω
    have : μ[e] = μ[Y j] - ∫ ω, ∑ i, w μ H Y j i * H j i ω ∂μ :=
      integral_sub (hY2.integrable one_le_two) (integrable_finsetSum _ fun i _ => (iH i).const_mul _)
    rw [this, res, eD]; simp only [he]; ring
  have scale : ∀ a : ℝ, (γ).map (fun x => a * x) = gaussianReal 0 (a ^ 2).toNNReal := by
    intro a
    have := gaussianReal_map_const_mul (μ := 0) (v := 1) a
    rw [mul_zero, mul_one] at this; rw [this]; congr 1
    exact (Real.toNNReal_of_nonneg (sq_nonneg a)).symm
  have hsd := sd_sq M j
  refine ⟨hR1, ?_, ?_, ?_, by rw [mul_pow, hsd, hR2, hquad]⟩
  · have hl := hDL.map_eq_gaussianReal
    rw [eD, scale]
    have h1 := gaussianReal_map_sub_const (μ := ∫ ω, ∑ i, w μ H Y j i * H j i ω ∂μ)
      (v := (Var[fun ω => ∑ i, w μ H Y j i * H j i ω; μ]).toNNReal)
      (∫ ω, ∑ i, w μ H Y j i * H j i ω ∂μ)
    rw [← hl, Measure.map_map (by fun_prop)
      (Finset.measurable_fun_sum _ fun i _ => (M.mH j i).const_mul _), sub_self] at h1
    refine h1.trans ?_
    congr 1
    rw [hDvar, ← hR2, ← hsd]
    congr 1; ring
  · rw [eres, scale]
    have hlaw' : μ.map e = gaussianReal (μ[e]) (Var[e; μ]).toNNReal := hlaw
    have h1 := gaussianReal_map_sub_const (μ := μ[e]) (v := (Var[e; μ]).toNNReal) (μ[e])
    rw [← hlaw', Measure.map_map (by fun_prop) hem, sub_self] at h1
    refine h1.trans ?_
    congr 1
    rw [hev, ← hR2]
    have : Var[Y j; μ] - Var[Y j; μ] * R μ H Y j ^ 2 = (sd μ Y j * cs (R μ H Y j)) ^ 2 := by
      rw [mul_pow, hsd, hcs]; ring
    rw [this]
  · rw [eres]
    exact hind.comp measurable_id (measurable_id.sub_const _)

lemma mD (j : ι) : Measurable (D μ H Y j) :=
  Finset.measurable_fun_sum _ fun i _ => ((M.mH j i).sub_const _).const_mul _

lemma mres (j : ι) : Measurable (res μ H Y j) := ((M.mY j).sub_const _).sub (mD M j)

end One

variable [IsProbabilityMeasure μ]

/-- The residual vector is independent of the whole design, and both blocks have product laws. -/
lemma joint (M : Model μ H Y) :
    IndepFun (fun ω j i => H j i ω) (fun ω j => res μ H Y j ω) μ ∧
    μ.map (fun ω j => D μ H Y j ω) = (G ι).map (fun ξ j => sd μ Y j * R μ H Y j * ξ j) ∧
    μ.map (fun ω j => res μ H Y j ω)
      = (G ι).map (fun ζ j => sd μ Y j * cs (R μ H Y j) * ζ j) := by
  classical
  have mHj : ∀ j, Measurable (fun ω i => H j i ω) := fun j => measurable_pi_iff.2 (M.mH j)
  let F : ι → (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun j p =>
    (p.1, p.2 - μ[Y j] - ∑ i, w μ H Y j i * (p.1 i - μ[H j i]))
  have mF : ∀ j, Measurable (F j) := fun j => by fun_prop
  have hpair : iIndepFun (fun j ω => ((fun i => H j i ω), res μ H Y j ω)) μ := by
    have := M.indep.comp F mF
    exact this
  have mpair : ∀ j, Measurable fun ω => ((fun i => H j i ω), res μ H Y j ω) :=
    fun j => (mHj j).prodMk (mres M j)
  have law := (iIndepFun_iff_map_fun_eq_pi_map fun j => (mpair j).aemeasurable).1 hpair
  have pj : ∀ j, IsProbabilityMeasure (μ.map fun ω i => H j i ω) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (mHj j).aemeasurable).2 inferInstance
  have pr : ∀ j, IsProbabilityMeasure (μ.map (res μ H Y j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (mres M j).aemeasurable).2 inferInstance
  have hprod : ∀ j, μ.map (fun ω => ((fun i => H j i ω), res μ H Y j ω))
      = (μ.map fun ω i => H j i ω).prod (μ.map (res μ H Y j)) := fun j =>
    (one M j).2.2.2.1.map_prod_eq_prod_map_map (mHj j).aemeasurable (mres M j).aemeasurable
  simp_rw [hprod] at law
  have mp := measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ) ℝ ι
    (fun j => μ.map fun ω i => H j i ω) (fun j => μ.map (res μ H Y j))
  have mall : Measurable fun ω j => ((fun i => H j i ω), res μ H Y j ω) :=
    measurable_pi_iff.2 mpair
  have mA : Measurable fun ω j i => H j i ω := measurable_pi_iff.2 mHj
  have mB : Measurable fun ω j => res μ H Y j ω := measurable_pi_iff.2 (mres M)
  have hj : μ.map (fun ω => ((fun j i => H j i ω), fun j => res μ H Y j ω))
      = (Measure.pi fun j => μ.map fun ω i => H j i ω).prod
        (Measure.pi fun j => μ.map (res μ H Y j)) := by
    rw [← mp.map_eq, ← law, Measure.map_map mp.measurable mall]; rfl
  have l1 : μ.map (fun ω j i => H j i ω) = Measure.pi fun j => μ.map fun ω i => H j i ω := by
    have := congrArg (Measure.map Prod.fst) hj
    rwa [Measure.map_map measurable_fst (mA.prodMk mB), Measure.map_fst_prod, measure_univ,
      one_smul] at this
  have l2 : μ.map (fun ω j => res μ H Y j ω) = Measure.pi fun j => μ.map (res μ H Y j) := by
    have := congrArg (Measure.map Prod.snd) hj
    rwa [Measure.map_map measurable_snd (mA.prodMk mB), Measure.map_snd_prod, measure_univ,
      one_smul] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map mA.aemeasurable mB.aemeasurable, hj, l1, l2]
  · have hD : iIndepFun (fun j ω => D μ H Y j ω) μ := by
      have := M.indep.comp (fun j p => ∑ i, w μ H Y j i * (p.1 i - μ[H j i]))
        fun j => by fun_prop
      exact this
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j => (mD M j).aemeasurable).1 hD]
    simp_rw [(one M _).2.1]
    exact (Measure.pi_map_pi fun j => by fun_prop).symm
  · rw [l2]
    simp_rw [(one M _).2.2.1]
    exact (Measure.pi_map_pi fun j => by fun_prop).symm

lemma meas_affine (a b : ι → ℝ) : Measurable fun (z : ι → ℝ) j => a j + b j * z j :=
  measurable_pi_iff.2 fun j => ((measurable_pi_apply j).const_mul _).const_add _

lemma meas_scale (b : ι → ℝ) : Measurable fun (z : ι → ℝ) j => b j * z j :=
  measurable_pi_iff.2 fun j => (measurable_pi_apply j).const_mul _

/-- `g` in standardized units. -/
noncomputable def std (μ : Measure Ω) (Y : ι → Ω → ℝ) (g : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ :=
  g fun j => μ[Y j] + sd μ Y j * z j

/-- Law of the query vector. -/
lemma law_Y (M : Model μ H Y) :
    μ.map (fun ω j => Y j ω) = (G ι).map (fun z j => μ[Y j] + sd μ Y j * z j) := by
  have hY : iIndepFun Y μ := by
    have := M.indep.comp (fun _ p => p.2) fun _ => measurable_snd
    exact this
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun j => (M.mY j).aemeasurable).1 hY]
  have e : ∀ j, μ.map (Y j) = (γ).map fun x => μ[Y j] + sd μ Y j * x := by
    intro j
    rw [(M.gauss j).snd.map_eq_gaussianReal]
    have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (sd μ Y j)
    have h2 := gaussianReal_map_const_add (μ := 0) (v := (Var[Y j; μ]).toNNReal) (μ[Y j])
    have h3 : (γ).map (fun x => sd μ Y j * x) = gaussianReal 0 (Var[Y j; μ]).toNNReal := by
      rw [h1, mul_zero, mul_one, ← sd_sq M j]; congr 1
      exact (Real.toNNReal_of_nonneg (sq_nonneg _)).symm
    rw [← h3, Measure.map_map (by fun_prop) (by fun_prop)] at h2
    refine Eq.trans ?_ h2.symm
    rw [zero_add]
  simp_rw [e]
  exact (Measure.pi_map_pi fun j => by fun_prop).symm

lemma aesm_std (M : Model μ H Y) {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (std μ Y g) := hg.comp (by fun_prop)

lemma transfer (M : Model μ H Y) {k : (ι → ℝ) → ℝ} (hk : Measurable k) :
    ∫ ω, k (fun j => Y j ω) ∂μ = ∫ z, k (fun j => μ[Y j] + sd μ Y j * z j) ∂(G ι) := by
  have h1 := integral_map (μ := μ) (φ := fun ω j => Y j ω) (measurable_pi_iff.2 M.mY).aemeasurable
    hk.aestronglyMeasurable
  rw [law_Y M, integral_map (meas_affine _ _).aemeasurable hk.aestronglyMeasurable] at h1
  exact h1.symm

lemma memLp_std (M : Model μ H Y) {g : (ι → ℝ) → ℝ} (hg : Measurable g)
    (hf : MemLp (fun ω => g fun j => Y j ω) 2 μ) : MemLp (std μ Y g) 2 (G ι) := by
  have h1 := (memLp_map_measure_iff (μ := μ) (p := 2) (f := fun ω j => Y j ω) (g := g)
    hg.aestronglyMeasurable (measurable_pi_iff.2 M.mY).aemeasurable).2 hf
  rw [law_Y M] at h1
  exact (memLp_map_measure_iff hg.aestronglyMeasurable (meas_affine _ _).aemeasurable).1 h1

/-- Composite's prediction as a function of the known part `d`. -/
noncomputable def psi (μ : Measure Ω) (H : ι → Fin n → Ω → ℝ) (Y : ι → Ω → ℝ) (g : (ι → ℝ) → ℝ)
    (d : ι → ℝ) : ℝ :=
  ∫ ζ, g (fun j => μ[Y j] + d j + sd μ Y j * cs (R μ H Y j) * ζ j) ∂(G ι)

lemma psi_scaled (g : (ι → ℝ) → ℝ) (ξ : ι → ℝ) :
    psi μ H Y g (fun j => sd μ Y j * R μ H Y j * ξ j) = P (R μ H Y) (std μ Y g) ξ := by
  simp only [psi, P, std]
  congr 1; ext ζ; congr 1; ext j; ring

lemma measurable_psi {g : (ι → ℝ) → ℝ} (hg : Measurable g) : Measurable (psi μ H Y g) := by
  have : StronglyMeasurable fun p : (ι → ℝ) × (ι → ℝ) =>
      g fun j => μ[Y j] + p.1 j + sd μ Y j * cs (R μ H Y j) * p.2 j :=
    (hg.comp (by fun_prop)).stronglyMeasurable
  exact this.integral_prod_right'.measurable

lemma sigH_le (M : Model μ H Y) : sigH H ≤ m₀ :=
  (measurable_pi_iff.2 fun j => measurable_pi_iff.2 (M.mH j)).comap_le

/-- **GP conditioning for `f = g(h(x))`**: Composite's prediction is `ψ(D)`. -/
theorem condExp_eq (M : Model μ H Y) {g : (ι → ℝ) → ℝ} (hg : Measurable g)
    (hf : Integrable (fun ω => g fun j => Y j ω) μ) :
    μ[fun ω => g fun j => Y j ω | sigH H]
      =ᵐ[μ] fun ω => psi μ H Y g fun j => D μ H Y j ω := by
  obtain ⟨hind, -, hlaw⟩ := joint M
  have mA : Measurable fun ω j i => H j i ω :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 (M.mH j)
  have mB : Measurable fun ω j => res μ H Y j ω := measurable_pi_iff.2 (mres M)
  let k : (ι → Fin n → ℝ) × (ι → ℝ) → ℝ := fun p =>
    g fun j => μ[Y j] + (∑ i, w μ H Y j i * (p.1 j i - μ[H j i])) + p.2 j
  have hk : StronglyMeasurable k := (hg.comp (by fun_prop)).stronglyMeasurable
  have e : (fun ω => g fun j => Y j ω)
      = fun ω => k ((fun j i => H j i ω), fun j => res μ H Y j ω) := by
    ext ω; simp only [k, res, D]; congr 1; ext j; ring
  rw [e] at hf ⊢
  have h1 := condExp_prod_ae_eq_integral_condDistrib mA mB.aemeasurable hk hf
  have h2 := ae_of_ae_map mA.aemeasurable
    ((indepFun_iff_condDistrib_ae_eq_const mA.aemeasurable mB.aemeasurable).1 hind)
  filter_upwards [h1, h2] with ω a b
  have h3 := integral_map (μ := G ι) (f := fun y => k ((fun j i => H j i ω), y))
    (meas_scale fun j => sd μ Y j * cs (R μ H Y j)).aemeasurable
    (hk.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  rw [a, b, Kernel.const_apply, hlaw]
  exact h3

/-- Any mean over the known part is a mean over independent standard normals. -/
lemma transfer_D (M : Model μ H Y) {k : (ι → ℝ) → ℝ} (hk : Measurable k) :
    ∫ ω, k (fun j => D μ H Y j ω) ∂μ
      = ∫ ξ, k (fun j => sd μ Y j * R μ H Y j * ξ j) ∂(G ι) := by
  have h1 := integral_map (μ := μ) (φ := fun ω j => D μ H Y j ω)
    (measurable_pi_iff.2 (mD M)).aemeasurable hk.aestronglyMeasurable
  rw [(joint M).2.1, integral_map (meas_scale _).aemeasurable hk.aestronglyMeasurable] at h1
  exact h1.symm

/-- `ĝ_j = E[f (h_j(x) - m_j(x))] / s_j`. -/
noncomputable def gh (μ : Measure Ω) (Y : ι → Ω → ℝ) (g : (ι → ℝ) → ℝ) (j : ι) : ℝ :=
  (∫ ω, g (fun j => Y j ω) * (Y j ω - μ[Y j]) ∂μ) / sd μ Y j

lemma gh_eq (M : Model μ H Y) {g : (ι → ℝ) → ℝ} (hg : Measurable g) (j : ι) :
    gh μ Y g j = c1 (std μ Y g) j := by
  have h := transfer M (k := fun y => g y * (y j - μ[Y j])) (by fun_prop)
  rw [gh, h, c1, div_eq_iff (sd_pos M j).ne', ← integral_mul_const]
  congr 1; ext z; simp only [std]; ring

lemma mean_eq (M : Model μ H Y) {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ω, g (fun j => Y j ω) ∂μ = c0 (std μ Y g) := transfer M hg

lemma var_eq (M : Model μ H Y) {g : (ι → ℝ) → ℝ} (hg : Measurable g)
    (hf : MemLp (fun ω => g fun j => Y j ω) 2 μ) :
    Var[fun ω => g fun j => Y j ω; μ] = ∫ z, std μ Y g z ^ 2 ∂(G ι) - c0 (std μ Y g) ^ 2 := by
  rw [variance_eq_sub hf, mean_eq M hg]
  congr 1
  exact transfer M (k := fun y => g y ^ 2) (by fun_prop)

/-- **Theorem (size of the gain), from the Gaussian processes.** `𝓕` is any data coarser than
`H` (for example the scores). `σ_nl² = Var f - ∑ ĝ_j²`, and `Λ` is the root mean square of
`ℓ - E[ℓ | 𝓕]` with `ℓ = ∑ (ĝ_j/s_j) w_jᵀ(H_j - m_j(X))`, so `Λ² = E Var(ℓ | 𝓕)`. -/
theorem size_theorem (M : Model μ H Y) {𝓕 : MeasurableSpace Ω} (hF : 𝓕 ≤ sigH H)
    {g : (ι → ℝ) → ℝ} (hg : Measurable g) (hf : MemLp (fun ω => g fun j => Y j ω) 2 μ)
    {Rm : ℝ} (hR : ∀ j, R μ H Y j ≤ Rm) (h0 : 0 ≤ Rm) (h1 : Rm ≤ 1) :
    let f := fun ω => g fun j => Y j ω
    let l := fun ω => ∑ j, gh μ Y g j / sd μ Y j * D μ H Y j ω
    let Λ := Quantify.rms μ (l - μ[l | 𝓕])
    let σnl := √(Var[f; μ] - ∑ j, gh μ Y g j ^ 2)
    Quantify.gain μ 𝓕 (sigH H) f ≤ Rm ^ 2 * Var[f; μ] ∧
    (max (Λ - Rm ^ 2 * σnl) 0) ^ 2 ≤ Quantify.gain μ 𝓕 (sigH H) f ∧
    Quantify.gain μ 𝓕 (sigH H) f ≤ (Λ + Rm ^ 2 * σnl) ^ 2 := by
  intro f l Λ σnl
  have hφ := memLp_std M hg hf
  have hRa : ∀ j, |R μ H Y j| ≤ Rm := fun j => by rw [abs_of_nonneg (R_nonneg M j)]; exact hR j
  have hc := condExp_eq M hg (hf.integrable one_le_two)
  have hle := sigH_le M
  have hML := Quantify.memLp_ce (μ := μ) hf (sigH H)
  have hD2 : ∀ j, MemLp (D μ H Y j) 2 μ := by
    intro j
    exact memLp_finsetSum _ fun i _ =>
      ((((M.gauss j).fst.eval i).memLp_two).sub (memLp_const _)).const_mul _
  have hl : MemLp l 2 μ := memLp_finsetSum _ fun j _ => (hD2 j).const_mul _
  have hcst : MemLp (fun _ : Ω => c0 (std μ Y g)) 2 μ := memLp_const _
  constructor
  · -- first bound: `Δ ≤ Var E[f|H]`
    have h2 := Quantify.gain_eq_variance hF hle hf
    have h3 := variance_nonneg (μ[f | 𝓕]) μ
    have h4 : Var[μ[f | sigH H]; μ] ≤ Rm ^ 2 * Var[f; μ] := by
      rw [variance_eq_integral hML.aestronglyMeasurable.aemeasurable, integral_condExp hle, mean_eq M hg,
        var_eq M hg hf]
      refine le_trans (le_of_eq ?_) (total_part hRa h0 h1 hφ)
      have h5 := transfer_D M (k := fun d => (psi μ H Y g d - c0 (std μ Y g)) ^ 2)
        (((measurable_psi hg).sub_const _).pow_const 2)
      simp only [psi_scaled] at h5
      rw [← h5]
      exact integral_congr_ae (by filter_upwards [hc] with ω h; rw [h])
    linarith
  · set e : Ω → ℝ := fun ω => (μ[f | sigH H]) ω - c0 (std μ Y g) - l ω with he
    have he2 : MemLp e 2 μ := (hML.sub hcst).sub hl
    refine Quantify.two_sided (c₀ := c0 (std μ Y g)) hF hle hf hl he2 ?_ ?_
    · exact ae_of_all _ fun ω => by simp only [Pi.add_apply, he]; ring
    · have hvn : ∫ ω, e ω ^ 2 ∂μ ≤ (Rm ^ 2) ^ 2 * (Var[f; μ] - ∑ j, gh μ Y g j ^ 2) := by
        rw [var_eq M hg hf]
        simp_rw [gh_eq M hg]
        refine le_trans (le_of_eq ?_) (nonlinear_part hRa h0 h1 hφ)
        have h5 := transfer_D M (k := fun d => (psi μ H Y g d - (c0 (std μ Y g)
          + ∑ j, c1 (std μ Y g) j / sd μ Y j * d j)) ^ 2)
          (((measurable_psi hg).sub (by fun_prop)).pow_const 2)
        simp only [psi_scaled] at h5
        have e1 : ∀ ξ : ι → ℝ, ∑ j, c1 (std μ Y g) j / sd μ Y j * (sd μ Y j * R μ H Y j * ξ j)
            = ∑ j, c1 (std μ Y g) j * (R μ H Y j * ξ j) := fun ξ =>
          Finset.sum_congr rfl fun j _ => by
            have := (sd_pos M j).ne'
            field_simp
        simp_rw [e1] at h5
        rw [← h5]
        refine integral_congr_ae ?_
        filter_upwards [hc] with ω h
        have h' : (μ[f | sigH H]) ω = psi μ H Y g fun j => D μ H Y j ω := h
        simp only [he, l, h', gh_eq M hg]; ring
      have hsn : 0 ≤ Var[f; μ] - ∑ j, gh μ Y g j ^ 2 := by
        rw [var_eq M hg hf]; simp_rw [gh_eq M hg]
        rw [← rest_sq hφ]; exact integral_nonneg fun _ => sq_nonneg _
      calc Quantify.rms μ e ≤ √((Rm ^ 2) ^ 2 * (Var[f; μ] - ∑ j, gh μ Y g j ^ 2)) :=
            Real.sqrt_le_sqrt hvn
        _ = Rm ^ 2 * σnl := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

/-- **Exact formula** for the variance Composite explains (any design). -/
theorem explained_formula (M : Model μ H Y) {g : (ι → ℝ) → ℝ} (hg : Measurable g)
    (hf : MemLp (fun ω => g fun j => Y j ω) 2 μ) :
    HasSum (fun α : ι → ℕ => co (std μ Y g) α ^ 2 * ∏ j, R μ H Y j ^ (2 * α j))
      (∫ ω, (μ[fun ω => g fun j => Y j ω | sigH H]) ω ^ 2 ∂μ) := by
  have h := explained (r := R μ H Y) (fun j => by
    rw [abs_of_nonneg (R_nonneg M j)]; exact (one M j).1) (memLp_std M hg hf)
  have h5 := transfer_D M (k := fun d => psi μ H Y g d ^ 2) ((measurable_psi hg).pow_const 2)
  simp only [psi_scaled] at h5
  rw [← h5] at h
  convert h using 1
  exact integral_congr_ae (by
    filter_upwards [condExp_eq M hg (hf.integrable one_le_two)] with ω h; rw [h])

end SizeGP

#print axioms SizeGP.size_theorem
#print axioms SizeGP.explained_formula
