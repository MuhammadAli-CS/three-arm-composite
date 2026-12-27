/-
The averaging operator `P_r φ(u) = E φ(r u + √(1-r²) ζ)` in the Hermite basis, and the bounds
behind the two-sided bound on the gain.
-/
import Leanproj.Hermite2
import Mathlib.Probability.Distributions.Gaussian.Fernique

open MeasureTheory ProbabilityTheory Filter Topology Polynomial

namespace Herm

local notation "γ" => gaussianReal 0 1

variable {ι : Type*} [Fintype ι]

/-! ## Parseval -/

lemma sf_pos (α : ι → ℕ) : 0 < √(fac α) := Real.sqrt_pos.2 (fac_pos α)

/-- Normalized Hermite products as vectors of `L²`. -/
noncomputable def vv (α : ι → ℕ) : Lp ℝ 2 (G ι) := ((memLp_HH α).const_mul (√(fac α))⁻¹).toLp _

lemma inner_toLp {φ ψ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) (hψ : MemLp ψ 2 (G ι)) :
    inner ℝ (hφ.toLp φ) (hψ.toLp ψ) = ∫ z, φ z * ψ z ∂(G ι) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with z h1 h2
  rw [h1, h2]; simp [mul_comm]

lemma orthonormal_vv : Orthonormal ℝ (vv (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro α β
  rw [vv, vv, inner_toLp]
  have e : ∀ z, (√(fac α))⁻¹ * HH α z * ((√(fac β))⁻¹ * HH β z)
      = (√(fac α))⁻¹ * (√(fac β))⁻¹ * (HH α z * HH β z) := fun z => by ring
  simp_rw [e]
  rw [integral_const_mul, orth_HH]
  split_ifs with h
  · subst h
    have h1 := Real.mul_self_sqrt (fac_pos α).le
    have h2 := (sf_pos α).ne'
    field_simp
    nlinarith
  · simp

/-- Normalized coefficient of `φ`. -/
noncomputable def co (φ : (ι → ℝ) → ℝ) (α : ι → ℕ) : ℝ := (√(fac α))⁻¹ * ∫ z, φ z * HH α z ∂(G ι)

lemma inner_vv {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) (α : ι → ℕ) :
    inner ℝ (vv α) (hφ.toLp φ) = co φ α := by
  rw [vv, inner_toLp, co, ← integral_const_mul]
  congr 1; ext z; ring

lemma ortho_bot : (Submodule.span ℝ (Set.range (vv (ι := ι))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hfm : MemLp f 2 (G ι) := Lp.memLp f
  have h0 : ∀ α, ∫ z, f z * HH α z ∂(G ι) = 0 := by
    intro α
    have h1 := (Submodule.mem_orthogonal _ f).1 hf (vv α) (Submodule.subset_span ⟨α, rfl⟩)
    have h2 := inner_vv hfm α
    rw [Lp.toLp_coeFn, h1, co] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (inv_ne_zero (sf_pos α).ne')
  exact Lp.ext ((complete hfm h0).trans (Lp.coeFn_zero _ _ _).symm)

/-- **Parseval**, polarized. -/
theorem parseval_mul {φ ψ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) (hψ : MemLp ψ 2 (G ι)) :
    HasSum (fun α => co φ α * co ψ α) (∫ z, φ z * ψ z ∂(G ι)) := by
  have h := (HilbertBasis.mkOfOrthogonalEqBot orthonormal_vv ortho_bot).hasSum_inner_mul_inner
    (hφ.toLp φ) (hψ.toLp ψ)
  simp only [HilbertBasis.coe_mkOfOrthogonalEqBot] at h
  rw [inner_toLp] at h
  refine h.congr_fun ?_ |> fun h => h
  intro α
  rw [real_inner_comm, inner_vv, inner_vv]

theorem parseval {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) :
    HasSum (fun α => co φ α ^ 2) (∫ z, φ z ^ 2 ∂(G ι)) := by
  simpa [pow_two] using parseval_mul hφ hφ

/-! ## Rotations -/

/-- One pair of coordinates. -/
lemma mp_rot1 {r s : ℝ} (h : r ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => (r * p.1 + s * p.2, -s * p.1 + r * p.2))
      ((γ).prod γ) ((γ).prod γ) := by
  obtain ⟨θ, h1, h2⟩ : ∃ θ : ℝ, Real.cos θ = r ∧ Real.sin θ = s := by
    have hn : ‖(⟨r, s⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [h]
    have h0 : (⟨r, s⟩ : ℂ) ≠ 0 := by
      intro h; rw [h] at hn; simp at hn
    refine ⟨Complex.arg ⟨r, s⟩, ?_, ?_⟩
    · rw [Complex.cos_arg h0, hn, div_one]
    · rw [Complex.sin_arg, hn, div_one]
  have e : (fun p : ℝ × ℝ => (r * p.1 + s * p.2, -s * p.1 + r * p.2))
      = ContinuousLinearMap.rotation (E := ℝ) θ := by
    ext p <;> simp [ContinuousLinearMap.rotation_apply, h1, h2]
  rw [e]
  refine ⟨(ContinuousLinearMap.rotation (E := ℝ) θ).continuous.measurable, ?_⟩
  refine IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero (fun L => ?_) θ
  have e : (fun x : ℝ => L x) = fun x => L 1 * x := by
    ext x
    have := L.map_smul x (1 : ℝ)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    rw [this, mul_comm]
  change ∫ x, L x ∂γ = 0
  rw [e, integral_const_mul, integral_id_gaussianReal, mul_zero]

/-- The complement `√(1-r²)`. -/
noncomputable def cs (r : ℝ) : ℝ := √(1 - r ^ 2)

lemma cs_sq {r : ℝ} (h : |r| ≤ 1) : r ^ 2 + cs r ^ 2 = 1 := by
  have : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2 h
  rw [cs, Real.sq_sqrt (by linarith)]; ring

/-- `(u, ζ) ↦ (r u + s ζ, -s u + r ζ)`, coordinate by coordinate. -/
noncomputable def T (r : ι → ℝ) (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun j => r j * p.1 j + cs (r j) * p.2 j, fun j => -cs (r j) * p.1 j + r j * p.2 j)

lemma mp_T {r : ι → ℝ} (h : ∀ j, |r j| ≤ 1) :
    MeasurePreserving (T r) ((G ι).prod (G ι)) ((G ι).prod (G ι)) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => γ) (fun _ => γ)
  have h2 := measurePreserving_pi (fun _ : ι => (γ).prod γ) (fun _ : ι => (γ).prod γ)
    fun j => mp_rot1 (cs_sq (h j))
  exact (h1.comp h2).comp h1.symm

/-! ## The averaging operator -/

/-- `P_r φ(u) = E φ(r u + √(1-r²) ζ)`. -/
noncomputable def P (r : ι → ℝ) (φ : (ι → ℝ) → ℝ) (u : ι → ℝ) : ℝ :=
  ∫ ζ, φ (fun j => r j * u j + cs (r j) * ζ j) ∂(G ι)

/-- `∏ r_j^{α_j}`. -/
noncomputable def wt (r : ι → ℝ) (α : ι → ℕ) : ℝ := ∏ j, r j ^ α j

lemma avg_HH {r s : ι → ℝ} (h : ∀ j, r j ^ 2 + s j ^ 2 = 1) (α : ι → ℕ) (u : ι → ℝ) :
    ∫ ζ, HH α (fun j => r j * u j + s j * ζ j) ∂(G ι) = wt r α * HH α u := by
  simp only [HH, wt]
  rw [integral_fintype_prod_eq_prod (f := fun j x => (he (α j)).eval (r j * u j + s j * x)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => he_avg (h j) _ _

lemma memLp_T {r : ι → ℝ} (h : ∀ j, |r j| ≤ 1) {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) :
    MemLp (fun p : (ι → ℝ) × (ι → ℝ) => φ (fun j => r j * p.1 j + cs (r j) * p.2 j)) 2
      ((G ι).prod (G ι)) :=
  (hφ.comp_fst (G ι)).comp_measurePreserving (mp_T h)

lemma sq_int_le {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have h := variance_eq_sub hf
  have h2 := variance_nonneg f μ
  simp only [Pi.pow_apply] at h
  linarith

lemma memLp_P {r : ι → ℝ} (h : ∀ j, |r j| ≤ 1) {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) :
    MemLp (P r φ) 2 (G ι) := by
  have hT := memLp_T h hφ
  have hs := hT.integrable_sq
  have hm : AEStronglyMeasurable (P r φ) (G ι) := hT.aestronglyMeasurable.integral_prod_right'
  rw [memLp_two_iff_integrable_sq hm]
  refine hs.integral_prod_left.mono' (hm.pow 2) ?_
  filter_upwards [hs.prod_right_ae, hT.aestronglyMeasurable.prodMk_left] with u h1 h2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_int_le ((memLp_two_iff_integrable_sq h2).2 h1)

/-- `P_r` multiplies the coefficient of `H_α` by `∏ r_j^{α_j}`. -/
theorem co_P {r : ι → ℝ} (h : ∀ j, |r j| ≤ 1) {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι))
    (α : ι → ℕ) : co (P r φ) α = wt r α * co φ α := by
  have hT := memLp_T h hφ
  have hH := (memLp_HH α).comp_fst (G ι)
  set F : (ι → ℝ) × (ι → ℝ) → ℝ :=
    fun p => φ p.1 * HH α (fun j => r j * p.1 j + -cs (r j) * p.2 j) with hF
  have eF : (fun p : (ι → ℝ) × (ι → ℝ) =>
      φ (fun j => r j * p.1 j + cs (r j) * p.2 j) * HH α p.1) = F ∘ T r := by
    ext p
    simp only [hF, T, Function.comp]
    congr 2; ext j
    linear_combination (-(p.1 j)) * cs_sq (h j)
  have iFT : Integrable (F ∘ T r) ((G ι).prod (G ι)) := by
    rw [← eF]; exact hT.integrable_mul hH
  have mF : AEStronglyMeasurable F ((G ι).prod (G ι)) :=
    (hφ.comp_fst (G ι)).aestronglyMeasurable.mul ((continuous_HH α).comp (by fun_prop)).aestronglyMeasurable
  have iF : Integrable F ((G ι).prod (G ι)) := ((mp_T h).integrable_comp mF).1 iFT
  have key : ∫ u, P r φ u * HH α u ∂(G ι) = wt r α * ∫ z, φ z * HH α z ∂(G ι) := by
    calc ∫ u, P r φ u * HH α u ∂(G ι)
        = ∫ u, ∫ ζ, φ (fun j => r j * u j + cs (r j) * ζ j) * HH α u ∂(G ι) ∂(G ι) := by
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          exact (integral_mul_const _ _).symm
      _ = ∫ p, (F ∘ T r) p ∂((G ι).prod (G ι)) := by
          have i := iFT
          rw [← eF] at i ⊢
          rw [integral_prod _ i]
      _ = ∫ p, F p ∂((G ι).prod (G ι)) := by
          have := integral_map (mp_T h).aemeasurable (f := F) (by rw [(mp_T h).map_eq]; exact mF)
          rw [(mp_T h).map_eq] at this
          exact this.symm
      _ = ∫ z, φ z * (wt r α * HH α z) ∂(G ι) := by
          rw [integral_prod _ iF]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only [hF]
          rw [integral_const_mul, avg_HH (s := fun j => -cs (r j))
            fun j => by rw [neg_sq]; exact cs_sq (h j)]
      _ = _ := by rw [← integral_const_mul]; congr 1; ext z; ring
  rw [co, co, key]; ring

/-- **Exact formula** `E (P_r φ)² = ∑ ĝ_α² ∏ r_j^{2α_j}`. -/
theorem explained {r : ι → ℝ} (h : ∀ j, |r j| ≤ 1) {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) :
    HasSum (fun α => co φ α ^ 2 * ∏ j, r j ^ (2 * α j)) (∫ u, P r φ u ^ 2 ∂(G ι)) := by
  refine (parseval (memLp_P h hφ)).congr_fun ?_ |> fun h => h
  intro α
  rw [co_P h hφ, wt, mul_pow, ← Finset.prod_pow, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]

lemma abs_wt_le {r : ι → ℝ} {R : ℝ} (h : ∀ j, |r j| ≤ R) (h1 : R ≤ 1) {k : ℕ} {α : ι → ℕ}
    (hα : k ≤ ∑ j, α j) (h0 : 0 ≤ R) : |wt r α| ≤ R ^ k := by
  rw [wt, Finset.abs_prod]
  calc ∏ j, |r j ^ α j| ≤ ∏ j, R ^ α j :=
        by
          gcongr with j _
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h j) _
    _ = R ^ ∑ j, α j := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ k := pow_le_pow_of_le_one h0 h1 hα

/-- If `φ` has no terms of degree below `k`, averaging shrinks its mean square by `R^{2k}`. -/
theorem shrink {r : ι → ℝ} {R : ℝ} (h : ∀ j, |r j| ≤ R) (h0 : 0 ≤ R) (h1 : R ≤ 1)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) {k : ℕ}
    (hk : ∀ α : ι → ℕ, ∑ j, α j < k → ∫ z, φ z * HH α z ∂(G ι) = 0) :
    ∫ u, P r φ u ^ 2 ∂(G ι) ≤ (R ^ k) ^ 2 * ∫ z, φ z ^ 2 ∂(G ι) := by
  have hr : ∀ j, |r j| ≤ 1 := fun j => (h j).trans h1
  refine hasSum_le (fun α => ?_) (parseval (memLp_P hr hφ)) ((parseval hφ).mul_left _)
  rw [co_P hr hφ, mul_pow]
  by_cases hα : ∑ j, α j < k
  · simp [co, hk α hα]
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_wt_le h h1 (not_lt.1 hα) h0) 2

/-- The same for the covariance of `φ` with its average. -/
theorem shrink_cov {r : ι → ℝ} {R : ℝ} (h : ∀ j, |r j| ≤ R) (h0 : 0 ≤ R) (h1 : R ≤ 1)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) {k : ℕ}
    (hk : ∀ α : ι → ℕ, ∑ j, α j < k → ∫ z, φ z * HH α z ∂(G ι) = 0) :
    |∫ u, φ u * P r φ u ∂(G ι)| ≤ R ^ k * ∫ z, φ z ^ 2 ∂(G ι) := by
  have hr : ∀ j, |r j| ≤ 1 := fun j => (h j).trans h1
  have hs := parseval_mul hφ (memLp_P hr hφ)
  have hb := (parseval hφ).mul_left (R ^ k)
  have key : ∀ α, |co φ α * co (P r φ) α| ≤ R ^ k * co φ α ^ 2 := by
    intro α
    rw [co_P hr hφ, show co φ α * (wt r α * co φ α) = wt r α * co φ α ^ 2 by ring, abs_mul,
      abs_of_nonneg (sq_nonneg (co φ α))]
    by_cases hα : ∑ j, α j < k
    · simp [co, hk α hα]
    · exact mul_le_mul_of_nonneg_right (abs_wt_le h h1 (not_lt.1 hα) h0) (sq_nonneg _)
  rw [abs_le]
  exact ⟨by simpa using hasSum_le (fun α => (abs_le.1 (key α)).1) hb.neg hs,
    hasSum_le (fun α => (abs_le.1 (key α)).2) hs hb⟩

/-! ## Splitting off the constant and the linear part -/

lemma memLp_coord (j : ι) : MemLp (fun z : ι → ℝ => z j) 2 (G ι) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => γ) j)

lemma HH_zero : HH (0 : ι → ℕ) = fun _ => 1 := by ext z; simp [HH]

lemma HH_single [DecidableEq ι] (j : ι) : HH (Pi.single j 1) = fun z => z j := by
  ext z
  rw [HH, Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

lemma deg_lt_one {α : ι → ℕ} (h : ∑ j, α j < 1) : α = 0 := by
  have : ∑ j, α j = 0 := by omega
  ext j; exact Finset.sum_eq_zero_iff.1 this j (Finset.mem_univ j)

lemma deg_lt_two [DecidableEq ι] {α : ι → ℕ} (h : ∑ j, α j < 2) :
    α = 0 ∨ ∃ j, α = Pi.single j 1 := by
  by_cases h0 : ∑ j, α j < 1
  · exact Or.inl (deg_lt_one h0)
  right
  have h1 : ∑ j, α j = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra hc; push_neg at hc; simp [hc] at h1
  refine ⟨j, ?_⟩
  have h2 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
  have h3 : ∑ i ∈ Finset.univ.erase j, α i = 0 := by omega
  ext i
  by_cases hi : i = j
  · subst hi; rw [Pi.single_eq_same]; omega
  · rw [Pi.single_eq_of_ne hi]
    exact Finset.sum_eq_zero_iff.1 h3 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

/-- Mean of `φ`. -/
noncomputable def c0 (φ : (ι → ℝ) → ℝ) : ℝ := ∫ z, φ z ∂(G ι)

/-- Linear coefficient `ĝ_j = E φ(z) z_j`. -/
noncomputable def c1 (φ : (ι → ℝ) → ℝ) (j : ι) : ℝ := ∫ z, φ z * z j ∂(G ι)

/-- The part of `φ` of degree at least two. -/
noncomputable def rest (φ : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ := φ z - (c0 φ + ∑ j, c1 φ j * z j)

lemma memLp_lin (a : ι → ℝ) (b : ℝ) : MemLp (fun z : ι → ℝ => b + ∑ j, a j * z j) 2 (G ι) :=
  (memLp_const b).add (memLp_finsetSum _ fun j _ => (memLp_coord j).const_mul (a j))

lemma memLp_rest {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) : MemLp (rest φ) 2 (G ι) :=
  hφ.sub (memLp_lin _ _)

lemma int_coord (j : ι) : ∫ z : ι → ℝ, z j ∂(G ι) = 0 := by
  classical
  have h := orth_HH (Pi.single j 1 : ι → ℕ) 0
  rw [HH_single, HH_zero, ite_eq_right (by
    intro h; have := congrFun h j; simp at this)] at h
  simpa using h

lemma int_coord_mul [DecidableEq ι] (i j : ι) :
    ∫ z : ι → ℝ, z i * z j ∂(G ι) = if i = j then 1 else 0 := by
  have h := orth_HH (Pi.single i 1 : ι → ℕ) (Pi.single j 1)
  rw [HH_single, HH_single] at h
  rw [h]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, fac]
    refine Finset.prod_eq_one fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  · rw [ite_eq_right hij, ite_eq_right]
    intro h; have := congrFun h i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this; omega

lemma int_lin (a : ι → ℝ) (b : ℝ) : ∫ z : ι → ℝ, (b + ∑ j, a j * z j) ∂(G ι) = b := by
  have i : ∀ j, Integrable (fun z : ι → ℝ => a j * z j) (G ι) := fun j =>
    ((memLp_coord j).integrable one_le_two).const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => i j),
    integral_finsetSum _ fun j _ => i j]
  simp [integral_const_mul, int_coord]

lemma int_lin_mul [DecidableEq ι] (a : ι → ℝ) (b : ℝ) (k : ι) :
    ∫ z : ι → ℝ, (b + ∑ j, a j * z j) * z k ∂(G ι) = a k := by
  have i : ∀ j, Integrable (fun z : ι → ℝ => a j * (z j * z k)) (G ι) := fun j =>
    ((memLp_coord j).integrable_mul (memLp_coord k)).const_mul _
  have e : ∀ z : ι → ℝ, (b + ∑ j, a j * z j) * z k = b * z k + ∑ j, a j * (z j * z k) := by
    intro z; rw [add_mul, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [integral_add (((memLp_coord k).integrable one_le_two).const_mul _)
    (integrable_finsetSum _ fun j _ => i j), integral_finsetSum _ fun j _ => i j]
  simp [integral_const_mul, int_coord, int_coord_mul]

lemma rest_low {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) (α : ι → ℕ) (hα : ∑ j, α j < 2) :
    ∫ z, rest φ z * HH α z ∂(G ι) = 0 := by
  classical
  have hl := memLp_lin (c1 φ) (c0 φ)
  rcases deg_lt_two hα with rfl | ⟨k, rfl⟩
  · simp only [HH_zero, mul_one, rest]
    rw [integral_sub (hφ.integrable one_le_two) (hl.integrable one_le_two), int_lin, c0, sub_self]
  · simp only [HH_single, rest, sub_mul]
    have i1 : Integrable (fun z : ι → ℝ => φ z * z k) (G ι) := hφ.integrable_mul (memLp_coord k)
    have i2 : Integrable (fun z : ι → ℝ => (c0 φ + ∑ j, c1 φ j * z j) * z k) (G ι) :=
      hl.integrable_mul (memLp_coord k)
    rw [integral_sub i1 i2,
      int_lin_mul, c1, sub_self]

lemma int_lin_sq (a : ι → ℝ) (b : ℝ) :
    ∫ z : ι → ℝ, (b + ∑ j, a j * z j) ^ 2 ∂(G ι) = b ^ 2 + ∑ j, a j ^ 2 := by
  classical
  have hl := memLp_lin a b
  have e : ∀ z : ι → ℝ, (b + ∑ j, a j * z j) ^ 2
      = b * (b + ∑ j, a j * z j) + ∑ k, a k * ((b + ∑ j, a j * z j) * z k) := by
    intro z
    have : ∑ k, a k * ((b + ∑ j, a j * z j) * z k) = (b + ∑ j, a j * z j) * ∑ k, a k * z k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  have i : ∀ k, Integrable (fun z : ι → ℝ => a k * ((b + ∑ j, a j * z j) * z k)) (G ι) := fun k =>
    (hl.integrable_mul (memLp_coord k)).const_mul _
  simp_rw [e]
  rw [integral_add ((hl.integrable one_le_two).const_mul _) (integrable_finsetSum _ fun j _ => i j),
    integral_finsetSum _ fun j _ => i j]
  simp only [integral_const_mul, int_lin, int_lin_mul]
  simp [pow_two]

/-- `σ_nl² = Var φ - ∑ ĝ_j²`. -/
lemma rest_sq {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) :
    ∫ z, rest φ z ^ 2 ∂(G ι) = ∫ z, φ z ^ 2 ∂(G ι) - c0 φ ^ 2 - ∑ j, c1 φ j ^ 2 := by
  classical
  have hl := memLp_lin (c1 φ) (c0 φ)
  have hr := memLp_rest hφ
  have e : ∀ z, φ z ^ 2 = rest φ z ^ 2 + (c0 φ + ∑ j, c1 φ j * z j) ^ 2
      + 2 * (c0 φ * rest φ z + ∑ k, c1 φ k * (rest φ z * z k)) := by
    intro z
    have : ∑ k, c1 φ k * (rest φ z * z k) = rest φ z * ∑ k, c1 φ k * z k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, rest]; ring
  have i : ∀ k, Integrable (fun z : ι → ℝ => c1 φ k * (rest φ z * z k)) (G ι) := fun k =>
    (hr.integrable_mul (memLp_coord k)).const_mul _
  have i0 := (hr.integrable one_le_two).const_mul (c0 φ)
  have iS : Integrable (fun z : ι → ℝ => ∑ k, c1 φ k * (rest φ z * z k)) (G ι) :=
    integrable_finsetSum _ fun j _ => i j
  have z0 : ∫ z, rest φ z ∂(G ι) = 0 := by
    have := rest_low hφ 0 (by simp); simpa [HH_zero] using this
  have z1 : ∀ k, ∫ z, rest φ z * z k ∂(G ι) = 0 := fun k => by
    have := rest_low hφ (Pi.single k 1) (by simp); simpa [HH_single] using this
  have hcross : ∫ z, (c0 φ * rest φ z + ∑ k, c1 φ k * (rest φ z * z k)) ∂(G ι) = 0 := by
    rw [integral_add i0 iS, integral_finsetSum _ fun j _ => i j]
    simp [integral_const_mul, z0, z1]
  have h : ∫ z, φ z ^ 2 ∂(G ι) = ∫ z, rest φ z ^ 2 ∂(G ι) + (c0 φ ^ 2 + ∑ j, c1 φ j ^ 2) := by
    simp_rw [e]
    have h1 := hr.integrable_sq
    have h2 := hl.integrable_sq
    have h12 : Integrable (fun z => rest φ z ^ 2 + (c0 φ + ∑ j, c1 φ j * z j) ^ 2) (G ι) :=
      h1.add h2
    have h3 : Integrable (fun z => 2 * (c0 φ * rest φ z + ∑ k, c1 φ k * (rest φ z * z k)))
        (G ι) := (i0.add iS).const_mul 2
    rw [integral_add h12 h3, integral_add h1 h2, int_lin_sq,
      integral_const_mul, hcross]
    ring
  rw [h]; ring

lemma slice_int {r : ι → ℝ} (h : ∀ j, |r j| ≤ 1) {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) :
    ∀ᵐ u ∂(G ι), Integrable (fun ζ => φ (fun j => r j * u j + cs (r j) * ζ j)) (G ι) :=
  ((memLp_T h hφ).integrable one_le_two).prod_right_ae

/-- Averaging the linear part. -/
lemma P_rest {r : ι → ℝ} (h : ∀ j, |r j| ≤ 1) {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) :
    P r (rest φ) =ᵐ[G ι] fun u => P r φ u - (c0 φ + ∑ j, c1 φ j * (r j * u j)) := by
  filter_upwards [slice_int h hφ] with u hu
  have e : ∀ ζ : ι → ℝ, c0 φ + ∑ j, c1 φ j * (r j * u j + cs (r j) * ζ j)
      = (c0 φ + ∑ j, c1 φ j * (r j * u j)) + ∑ j, (c1 φ j * cs (r j)) * ζ j := by
    intro ζ; rw [add_assoc, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [P, rest, e]
  rw [integral_sub hu ((memLp_lin _ _).integrable one_le_two), int_lin]

/-- **Step 3 of the size theorem**: the nonlinear part of Composite's prediction has mean square
at most `R⁴ σ_nl²`. -/
theorem nonlinear_part {r : ι → ℝ} {R : ℝ} (h : ∀ j, |r j| ≤ R) (h0 : 0 ≤ R) (h1 : R ≤ 1)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) :
    ∫ u, (P r φ u - (c0 φ + ∑ j, c1 φ j * (r j * u j))) ^ 2 ∂(G ι)
      ≤ (R ^ 2) ^ 2 * (∫ z, φ z ^ 2 ∂(G ι) - c0 φ ^ 2 - ∑ j, c1 φ j ^ 2) := by
  rw [← rest_sq hφ]
  refine le_trans (le_of_eq ?_) (shrink h h0 h1 (memLp_rest hφ) (rest_low hφ))
  refine integral_congr_ae ?_
  filter_upwards [P_rest (fun j => (h j).trans h1) hφ] with u hu
  rw [hu]

/-- The first bound: `Var P_r φ ≤ R² Var φ`. -/
theorem total_part {r : ι → ℝ} {R : ℝ} (h : ∀ j, |r j| ≤ R) (h0 : 0 ≤ R) (h1 : R ≤ 1)
    {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι)) :
    ∫ u, (P r φ u - c0 φ) ^ 2 ∂(G ι) ≤ R ^ 2 * (∫ z, φ z ^ 2 ∂(G ι) - c0 φ ^ 2) := by
  have hc : MemLp (fun z => φ z - c0 φ) 2 (G ι) := hφ.sub (memLp_const _)
  have hv : ∫ z, (φ z - c0 φ) ^ 2 ∂(G ι) = ∫ z, φ z ^ 2 ∂(G ι) - c0 φ ^ 2 := by
    have e1 := variance_eq_sub hφ
    rw [variance_eq_integral hφ.aestronglyMeasurable.aemeasurable] at e1
    simpa [c0] using e1
  have hs := shrink h h0 h1 hc (k := 1) fun α hα => by
    rw [deg_lt_one hα]
    simp only [HH_zero, mul_one]
    rw [integral_sub (hφ.integrable one_le_two) (integrable_const _)]
    simp [c0]
  rw [hv, pow_one] at hs
  refine le_trans (le_of_eq ?_) hs
  refine integral_congr_ae ?_
  filter_upwards [slice_int (fun j => (h j).trans h1) hφ] with u hu
  simp only [P]
  rw [integral_sub hu (integrable_const _)]; simp

end Herm

#print axioms Herm.complete
#print axioms Herm.explained
#print axioms Herm.nonlinear_part
#print axioms Herm.total_part
