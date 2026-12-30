/-
Proposition 1 of note/vector/vector_theory.tex: with one observation and independent stationary
components the gain of a smooth rule is of order `τ⁴`.
-/
import Leanproj.Vector11

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace VectorH

variable {m : ℕ}

/-- Diagonal matrix. -/
noncomputable def dg (a : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ∑ j, a j • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single j (1 : ℝ))

lemma dg_eq (a : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    dg a u = ∑ j, (a j * u j) • EuclideanSpace.single j (1 : ℝ) := by
  simp [dg, smul_smul]

lemma dg_apply (a : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    dg a u i = a i * u i := by
  rw [dg_eq]; simp [Finset.sum_apply, Pi.single_apply]

lemma dg_single (a : Fin m → ℝ) (j : Fin m) :
    dg a (EuclideanSpace.single j (1 : ℝ)) = a j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  rw [dg_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma dg_tendsto {a : ℝ → Fin m → ℝ} {a0 : Fin m → ℝ} {l : Filter ℝ}
    (h : ∀ j, Tendsto (fun τ => a τ j) l (𝓝 (a0 j))) :
    Tendsto (fun τ => dg (a τ)) l (𝓝 (dg a0)) := by
  unfold dg
  exact tendsto_finsetSum _ fun j _ => (h j).smul_const _

/-! ## Second moments of the standard normal law -/

lemma memLp_inner_std (u : EuclideanSpace ℝ (Fin m)) :
    MemLp (fun w => ⟪u, w⟫) 2 (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have h := (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin m))) 2 (by simp))
  exact h.const_inner u

lemma sq_moment (u : EuclideanSpace ℝ (Fin m)) :
    ∫ w, ⟪u, w⟫ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) = ‖u‖ ^ 2 := by
  have h2 := variance_dual_stdGaussian (innerSL ℝ u)
  rw [variance_eq_integral (by fun_prop)] at h2
  simp only [integral_strongDual_stdGaussian, sub_zero, innerSL_apply_norm] at h2
  exact h2

lemma cross_moment (u v : EuclideanSpace ℝ (Fin m)) :
    ∫ w, ⟪u, w⟫ * ⟪v, w⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) = ⟪u, v⟫ := by
  have i1 := (memLp_inner_std u).integrable_sq
  have i2 := (memLp_inner_std v).integrable_sq
  have i3 := (memLp_inner_std (u + v)).integrable_sq
  have e : ∀ w : EuclideanSpace ℝ (Fin m), ⟪u, w⟫ * ⟪v, w⟫
      = 2⁻¹ * (⟪u + v, w⟫ ^ 2 - ⟪u, w⟫ ^ 2 - ⟪v, w⟫ ^ 2) := fun w => by
    rw [inner_add_left]; ring
  have i31 : Integrable (fun w => ⟪u + v, w⟫ ^ 2 - ⟪u, w⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := i3.sub i1
  simp_rw [e]
  rw [integral_const_mul, integral_sub i31 i2, integral_sub i3 i1, sq_moment, sq_moment, sq_moment,
    norm_add_sq_real]
  ring

lemma coord_expand (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    L w = ∑ i, w i * L (EuclideanSpace.single i 1) := by
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul]

lemma bil_smul (M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (a : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : M (a • u) (a • u) = a ^ 2 * M u u := by
  rw [map_smul, smul_eq_mul, show M (a • u) = a • M u from map_smul M a u]
  show a * (a * M u u) = _
  ring

/-- `E M(ω, ω) = ∑ M(e_j, e_j)`. -/
lemma trace_moment (M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    Integrable (fun w => M w w) (stdGaussian (EuclideanSpace ℝ (Fin m))) ∧
    ∫ w, M w w ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))
      = ∑ j, M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  have e : ∀ w : EuclideanSpace ℝ (Fin m), M w w = ∑ i, ∑ j,
      (⟪EuclideanSpace.single i (1 : ℝ), w⟫ * ⟪EuclideanSpace.single j (1 : ℝ), w⟫)
        * M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro w
    have h1 := coord_expand (M.flip w) w
    have h2 : M w w = ∑ i, w i * M (EuclideanSpace.single i 1) w := h1
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coord_expand (M (EuclideanSpace.single i 1)) w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]; ring
  have hi : ∀ i j : Fin m, Integrable (fun w : EuclideanSpace ℝ (Fin m) =>
      (⟪EuclideanSpace.single i (1 : ℝ), w⟫ * ⟪EuclideanSpace.single j (1 : ℝ), w⟫)
        * M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := fun i j =>
    ((memLp_inner_std _).integrable_mul (memLp_inner_std _)).mul_const _
  refine ⟨(integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j).congr
    (ae_of_all _ fun w => (e w).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ e),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, Finset.sum_eq_single i]
  · rw [integral_mul_const, cross_moment]; simp
  · intro j _ hj
    rw [integral_mul_const, cross_moment]
    simp [EuclideanSpace.inner_single_left, hj]
  · simp

/-! ## Polynomial growth -/

lemma growth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : E → F} (hφ : Differentiable ℝ φ) {G : ℝ} (hG0 : 0 ≤ G) {n : ℕ}
    (hG : ∀ y, ‖fderiv ℝ φ y‖ ≤ G * (1 + ‖y‖) ^ n) (y : E) :
    ‖φ y‖ ≤ (‖φ 0‖ + G) * (1 + ‖y‖) ^ (n + 1) := by
  have h := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ)
    (C := G * (1 + ‖y‖) ^ n) (fun x _ => hφ x) (fun x hx => by
      have hx' : ‖x‖ ≤ ‖y‖ := by simpa using hx
      exact (hG x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) n) hG0))
    (x := 0) (y := y) (by simp) (by simp)
  rw [sub_zero] at h
  have h1 : ‖φ y‖ ≤ ‖φ 0‖ + ‖φ y - φ 0‖ := by
    have := norm_add_le (φ 0) (φ y - φ 0); simpa using this
  have hy := norm_nonneg y
  have h2 : 1 ≤ (1 + ‖y‖) ^ (n + 1) := one_le_pow₀ (by linarith)
  have h3 : ‖φ 0‖ ≤ ‖φ 0‖ * (1 + ‖y‖) ^ (n + 1) := le_mul_of_one_le_right (norm_nonneg _) h2
  have h4 : G * (1 + ‖y‖) ^ n * ‖y‖ ≤ G * (1 + ‖y‖) ^ (n + 1) := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- The gain of `X` in terms of its conditional mean given the data. -/
lemma gain_of_ce {Ω : Type*} {𝓕 𝓗 m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {X C : Ω → ℝ} (hX : MemLp X 2 μ) (hC : C =ᵐ[μ] μ[X | 𝓗]) :
    Quantify.gain μ 𝓕 𝓗 X = err μ 𝓕 C := by
  have h4 : μ[X | 𝓕] =ᵐ[μ] μ[C | 𝓕] :=
    (condExp_condExp_of_le hFH hH).symm.trans (condExp_congr_ae hC.symm)
  rw [Quantify.gain_eq hFH hH hX]
  refine integral_congr_ae ?_
  filter_upwards [h4, hC] with q h5 h6
  rw [h5, ← h6]; ring

/-! ## Proposition 1 -/

variable {g : EuclideanSpace ℝ (Fin m) → ℝ}

/-- The value at distance `τ`: `h_j(x) = m_j + θ_j (y_j - m_j) + s_j √(1-θ_j²) ω_j`, where `y` is the
observation and `ω` standard normal. -/
noncomputable def fone (g : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m))
    (s : Fin m → ℝ) (θ : ℝ → Fin m → ℝ) (τ : ℝ)
    (q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  g (WithLp.toLp 2 fun j => c j + θ τ j * (q.1 j - c j) + s j * √(1 - θ τ j ^ 2) * q.2 j)

/-- `𝒟g(y) = ∑ κ_j [s_j² ∂_jj g(y) + (m_j - y_j) ∂_j g(y)]`. -/
noncomputable def Dgen (g : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m))
    (s κ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ j, κ j * (s j ^ 2 * fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) + (c j - y j) * fderiv ℝ g y (EuclideanSpace.single j 1))

/-- **Proposition 1.** One observation, independent components, `1 - θ_j ~ κ_j τ²`, `g` of class `C²`
with second derivatives of polynomial growth. The gain divided by `τ⁴` converges to
`E Var(𝒟g(H₁) | F)`. -/
theorem one_observation (ρ : Measure (EuclideanSpace ℝ (Fin m))) [IsGaussian ρ]
    (hg : ContDiff ℝ 2 g) {G : ℝ} {n : ℕ}
    (hG : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ G * (1 + ‖y‖) ^ n)
    (c : EuclideanSpace ℝ (Fin m)) (s κ : Fin m → ℝ) {θ : ℝ → Fin m → ℝ}
    (hθ1 : ∀ τ j, |θ τ j| ≤ 1)
    (hθ : ∀ j, Tendsto (fun τ => (1 - θ τ j) / τ ^ 2) (𝓝[>] 0) (𝓝 (κ j))) :
    MemLp (fun q : _ × EuclideanSpace ℝ (Fin m) => Dgen g c s κ q.1) 2
      (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) ∧
    Tendsto (fun τ => (τ ^ 4)⁻¹ * Quantify.gain (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
        (MeasurableSpace.comap (fun q => g q.1) inferInstance)
        (MeasurableSpace.comap Prod.fst inferInstance) (fone g c s θ τ)) (𝓝[>] 0)
      (𝓝 (err (ρ.prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
        (MeasurableSpace.comap (fun q => g q.1) inferInstance) fun q => Dgen g c s κ q.1)) := by
  set ν := stdGaussian (EuclideanSpace ℝ (Fin m)) with hν
  set μ := ρ.prod ν with hμ
  have hgc : Continuous g := hg.continuous
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg' : Continuous (fderiv ℝ g) := hg1.continuous
  have hg'' : Continuous (fderiv ℝ (fderiv ℝ g)) := hg1.continuous_fderiv one_ne_zero
  have hG0 : 0 ≤ G := by
    simpa using (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (hG 0)
  set C1 := ‖fderiv ℝ g 0‖ + G with hC1
  have hC10 : 0 ≤ C1 := by positivity
  have gr1 : ∀ y, ‖fderiv ℝ g y‖ ≤ C1 * (1 + ‖y‖) ^ (n + 1) :=
    growth (hg1.differentiable one_ne_zero) hG0 hG
  have gr0 : ∀ y, ‖g y‖ ≤ (‖g 0‖ + C1) * (1 + ‖y‖) ^ (n + 1 + 1) :=
    growth (hg.differentiable two_ne_zero) hC10 gr1
  have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  -- scaled coefficients
  let a : ℝ → Fin m → ℝ := fun τ j => (1 - θ τ j) / τ ^ 2
  let σ : ℝ → Fin m → ℝ := fun τ j => s j * √(a τ j * (1 + θ τ j))
  let σ0 : Fin m → ℝ := fun j => s j * √(κ j * 2)
  have hκ : ∀ j, 0 ≤ κ j := fun j => ge_of_tendsto (hθ j) (Eventually.of_forall fun τ =>
    div_nonneg (by linarith [(abs_le.1 (hθ1 τ j)).2]) (sq_nonneg _))
  have hθl : ∀ j, Tendsto (fun τ => θ τ j) (𝓝[>] 0) (𝓝 1) := by
    intro j
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hθ j).mul (hid.pow 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    field_simp; ring
  have hσ : ∀ j, Tendsto (fun τ => σ τ j) (𝓝[>] 0) (𝓝 (σ0 j)) := by
    intro j
    have h1 := ((hθ j).mul ((hθl j).const_add 1)).sqrt.const_mul (s j)
    simp only [σ, σ0, a]
    convert h1 using 3
    norm_num
  have hA : Tendsto (fun τ => dg (a τ)) (𝓝[>] 0) (𝓝 (dg κ)) := dg_tendsto hθ
  have hS : Tendsto (fun τ => dg (σ τ)) (𝓝[>] 0) (𝓝 (dg σ0)) := dg_tendsto hσ
  let ξ : ℝ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun τ q => τ • dg (a τ) (c - q.1) + dg (σ τ) q.2
  have hx : ∀ τ : ℝ, 0 < τ → ∀ q, fone g c s θ τ q = g (q.1 + τ • ξ τ q) := by
    intro τ hτ q
    have hsq : ∀ j, √(1 - θ τ j ^ 2) = τ * √(a τ j * (1 + θ τ j)) := by
      intro j
      have h1 : 1 - θ τ j ^ 2 = τ ^ 2 * (a τ j * (1 + θ τ j)) := by
        simp only [a]; field_simp; ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le]
    unfold fone
    congr 1
    ext j
    simp only [ξ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, dg_apply, smul_eq_mul, hsq, σ]
    simp only [a]
    field_simp
    ring
  -- the scaled remainder
  let Q : ℝ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ := fun τ q =>
    (τ ^ 2)⁻¹ * (g (q.1 + τ • ξ τ q) - g q.1 - τ * fderiv ℝ g q.1 (dg (σ τ) q.2))
  let Q0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ := fun q =>
    2⁻¹ * fderiv ℝ (fderiv ℝ g) q.1 (dg σ0 q.2) (dg σ0 q.2) + fderiv ℝ g q.1 (dg κ (c - q.1))
  have hξc : ∀ τ, Continuous (ξ τ) := fun τ => by simp only [ξ]; fun_prop
  have hZc : ∀ τ, Continuous fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      τ * fderiv ℝ g q.1 (dg (σ τ) q.2) := fun τ => by fun_prop
  have hQm : ∀ τ, Measurable (Q τ) := fun τ => by
    have h1 := hξc τ
    have h2 := hZc τ
    have h3 : Continuous (Q τ) := by simp only [Q]; fun_prop
    exact h3.measurable
  have hform : ∀ τ : ℝ, 0 < τ → ∀ q, ∃ t ∈ Ioo (0 : ℝ) 1, Q τ q
      = 2⁻¹ * fderiv ℝ (fderiv ℝ g) (q.1 + t • (τ • ξ τ q)) (ξ τ q) (ξ τ q)
        + fderiv ℝ g q.1 (dg (a τ) (c - q.1)) := by
    intro τ hτ q
    obtain ⟨t, ht, h⟩ := taylor_two hg q.1 (τ • ξ τ q)
    refine ⟨t, ht, ?_⟩
    have h1 : fderiv ℝ g q.1 (τ • ξ τ q) = τ ^ 2 * fderiv ℝ g q.1 (dg (a τ) (c - q.1))
        + τ * fderiv ℝ g q.1 (dg (σ τ) q.2) := by
      simp only [ξ, smul_add, map_add, map_smul, smul_eq_mul]; ring
    have h2 : fderiv ℝ (fderiv ℝ g) (q.1 + t • (τ • ξ τ q)) (τ • ξ τ q) (τ • ξ τ q)
        = τ ^ 2 * fderiv ℝ (fderiv ℝ g) (q.1 + t • (τ • ξ τ q)) (ξ τ q) (ξ τ q) :=
      bil_smul _ _ _
    rw [h1, h2] at h
    simp only [Q]
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity)]
    linarith
  -- bounds
  obtain ⟨K, hK, hKb⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q,
      ‖dg (a τ) (c - q.1)‖ ≤ K * ev q ∧ ‖dg (σ τ) q.2‖ ≤ K * ev q := by
    refine ⟨(‖dg κ‖ + 1) * (‖c‖ + 1) + (‖dg σ0‖ + 1), by positivity, ?_⟩
    filter_upwards [hA.norm.eventually_lt_const (lt_add_one _),
      hS.norm.eventually_lt_const (lt_add_one _)] with τ h1 h2 q
    have n1 := norm_nonneg q.1
    have n2 := norm_nonneg q.2
    have n3 := norm_nonneg c
    have hE := one_le_ev q
    have e1 : ‖c - q.1‖ ≤ (‖c‖ + 1) * ev q := by
      refine (norm_sub_le _ _).trans ?_
      unfold ev; nlinarith [mul_nonneg n3 n1, mul_nonneg n3 n2]
    have e2 : ‖q.2‖ ≤ ev q := by unfold ev; linarith
    have p1 : ‖dg (a τ) (c - q.1)‖ ≤ (‖dg κ‖ + 1) * ((‖c‖ + 1) * ev q) :=
      ((dg (a τ)).le_opNorm _).trans (mul_le_mul h1.le e1 (norm_nonneg _) (by positivity))
    have p2 : ‖dg (σ τ) q.2‖ ≤ (‖dg σ0‖ + 1) * ev q :=
      ((dg (σ τ)).le_opNorm _).trans (mul_le_mul h2.le e2 (norm_nonneg _) (by positivity))
    have p3 : 0 ≤ (‖dg σ0‖ + 1) * ev q := by positivity
    have p4 : 0 ≤ (‖dg κ‖ + 1) * ((‖c‖ + 1) * ev q) := by positivity
    constructor <;> nlinarith
  have hle1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ using hτ.2.le
  let L := 2⁻¹ * (G * (1 + 2 * K) ^ n * (2 * K) ^ 2) + C1 * K
  have hdom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q, |Q τ q| ≤ L * ev q ^ (n + 2) := by
    filter_upwards [hKb, hle1, self_mem_nhdsWithin] with τ h1 h2 h3 q
    have h3' : (0 : ℝ) < τ := h3
    obtain ⟨t, ht, h⟩ := hform τ h3' q
    obtain ⟨b1, b2⟩ := h1 q
    have hE := one_le_ev q
    have hE0 : 0 ≤ ev q := zero_le_one.trans hE
    have hy : 1 + ‖q.1‖ ≤ ev q := by unfold ev; linarith [norm_nonneg q.2]
    have hv : ‖ξ τ q‖ ≤ 2 * K * ev q := by
      have h5 : ‖τ • dg (a τ) (c - q.1)‖ ≤ ‖dg (a τ) (c - q.1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg h3'.le]
        exact mul_le_of_le_one_left (norm_nonneg _) h2
      calc ‖ξ τ q‖ ≤ ‖τ • dg (a τ) (c - q.1)‖ + ‖dg (σ τ) q.2‖ := norm_add_le _ _
        _ ≤ 2 * K * ev q := by linarith
    set v := ξ τ q
    have hxb : 1 + ‖q.1 + t • (τ • v)‖ ≤ (1 + 2 * K) * ev q := by
      have h5 : ‖t • (τ • v)‖ ≤ ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg h3'.le]
        have h6 : t * τ ≤ 1 := by nlinarith [ht.1, ht.2]
        calc t * (τ * ‖v‖) = (t * τ) * ‖v‖ := by ring
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
      linarith [norm_add_le q.1 (t • (τ • v))]
    have t1 : ‖fderiv ℝ (fderiv ℝ g) (q.1 + t • (τ • v)) v v‖
        ≤ (G * ((1 + 2 * K) * ev q) ^ n) * (2 * K * ev q) * (2 * K * ev q) := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      have h7 : ‖fderiv ℝ (fderiv ℝ g) (q.1 + t • (τ • v))‖ ≤ G * ((1 + 2 * K) * ev q) ^ n :=
        (hG _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxb n) hG0)
      have h8 : 0 ≤ 2 * K * ev q := by positivity
      exact mul_le_mul (mul_le_mul h7 hv (norm_nonneg _) (by positivity)) hv (norm_nonneg _)
        (by positivity)
    have t2 : ‖fderiv ℝ g q.1 (dg (a τ) (c - q.1))‖ ≤ (C1 * ev q ^ (n + 1)) * (K * ev q) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((gr1 _).trans ?_) b1 (norm_nonneg _) (by positivity))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy _) hC10
    rw [Real.norm_eq_abs] at t1 t2
    rw [h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    calc _ ≤ 2⁻¹ * ((G * ((1 + 2 * K) * ev q) ^ n) * (2 * K * ev q) * (2 * K * ev q))
          + (C1 * ev q ^ (n + 1)) * (K * ev q) := by linarith
      _ = L * ev q ^ (n + 2) := by simp only [L]; rw [mul_pow (1 + 2 * K)]; ring
  have hpolyL : ∀ (A : ℝ) (p : ℕ), Integrable (fun q => (A * ev q ^ p) ^ 2) μ := fun A p => by
    refine ((integrable_ev ρ ν (p * 2)).const_mul (A ^ 2)).congr (ae_of_all _ fun q => ?_)
    simp only; rw [pow_mul, ← mul_pow]
  have hpolyM : ∀ (A : ℝ) (p : ℕ), Measurable fun q : EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) => A * ev q ^ p := fun A p =>
    measurable_const.mul (measurable_ev.pow_const _)
  have hξl : ∀ q, Tendsto (fun τ => ξ τ q) (𝓝[>] 0) (𝓝 (dg σ0 q.2)) := by
    intro q
    have h1 := (hid.smul (clm_tendsto hA (tendsto_const_nhds (x := c - q.1)))).add
      (clm_tendsto hS (tendsto_const_nhds (x := q.2)))
    simp only [zero_smul, zero_add] at h1
    exact h1
  have hlim : ∀ q, Tendsto (fun τ => Q τ q) (𝓝[>] 0) (𝓝 (Q0 q)) := by
    intro q
    choose! t ht h using fun (τ : ℝ) (hτ : 0 < τ) => hform τ hτ q
    have hsmall : Tendsto (fun τ => t τ • (τ • ξ τ q)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun τ => τ * ‖ξ τ q‖) (𝓝[>] 0) (𝓝 0) := by
        simpa using hid.mul (hξl q).norm
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ' : (0 : ℝ) < τ := hτ
      have h2 := ht τ hτ'
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h2.1.le, Real.norm_of_nonneg hτ'.le]
      exact mul_le_of_le_one_left (by positivity) h2.2.le
    have hy : Tendsto (fun τ => q.1 + t τ • (τ • ξ τ q)) (𝓝[>] 0) (𝓝 q.1) := by
      simpa using hsmall.const_add q.1
    have l1 := clm_tendsto (clm_tendsto ((hg''.tendsto q.1).comp hy) (hξl q)) (hξl q)
    have l2 := clm_tendsto (tendsto_const_nhds (x := fderiv ℝ g q.1))
      (clm_tendsto hA (tendsto_const_nhds (x := c - q.1)))
    refine ((l1.const_mul 2⁻¹).add l2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (h τ hτ).symm
  obtain ⟨hQL, hQ0L, hconv⟩ := l2_dom (μ := μ) hQm (hpolyM L (n + 2)) (hpolyL L (n + 2)) hdom hlim
  -- σ-algebras
  have hle : MeasurableSpace.comap (Prod.fst : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
      → _) inferInstance ≤ (inferInstance : MeasurableSpace
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) := measurable_fst.comap_le
  have hFH : MeasurableSpace.comap (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      g q.1) inferInstance ≤ MeasurableSpace.comap Prod.fst inferInstance := by
    have : (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => g q.1)
        = g ∘ Prod.fst := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hgc.measurable.comap_le
  have hUF : StronglyMeasurable[MeasurableSpace.comap (fun q : EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) => g q.1) inferInstance]
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => g q.1) :=
    (comap_measurable _).stronglyMeasurable
  have hUL : MemLp (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => g q.1) 2 μ := by
    refine MemLp.mono' ((memLp_two_iff_integrable_sq
      (hpolyM (‖g 0‖ + C1) (n + 1 + 1)).aestronglyMeasurable).2 (hpolyL _ _))
      (hgc.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun q => (gr0 q.1).trans ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    unfold ev; linarith [norm_nonneg q.2]
  -- the first-order noise term has conditional mean zero
  have hZL : ∀ᶠ τ in 𝓝[>] (0 : ℝ), MemLp (fun q : EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) => τ * fderiv ℝ g q.1 (dg (σ τ) q.2)) 2 μ := by
    filter_upwards [hKb, hle1, self_mem_nhdsWithin] with τ h1 h2 h3
    have h3' : (0 : ℝ) < τ := h3
    refine MemLp.mono' ((memLp_two_iff_integrable_sq
      (hpolyM (C1 * K) (n + 2)).aestronglyMeasurable).2 (hpolyL _ _))
      (hZc τ).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    have hE0 : 0 ≤ ev q := zero_le_one.trans (one_le_ev q)
    have hy : 1 + ‖q.1‖ ≤ ev q := by unfold ev; linarith [norm_nonneg q.2]
    have t2 : ‖fderiv ℝ g q.1 (dg (σ τ) q.2)‖ ≤ (C1 * ev q ^ (n + 1)) * (K * ev q) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((gr1 _).trans ?_) (h1 q).2 (norm_nonneg _) (by positivity))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy _) hC10
    rw [norm_mul, Real.norm_of_nonneg h3'.le]
    calc _ ≤ ‖fderiv ℝ g q.1 (dg (σ τ) q.2)‖ := mul_le_of_le_one_left (norm_nonneg _) h2
      _ ≤ _ := t2
      _ = C1 * K * ev q ^ (n + 2) := by ring
  have hZ0 : ∀ τ, MemLp (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      τ * fderiv ℝ g q.1 (dg (σ τ) q.2)) 2 μ → μ[fun q : EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin m) => τ * fderiv ℝ g q.1 (dg (σ τ) q.2) |
          MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ] 0 := by
    intro τ hL
    refine (condExp_fst (hZc τ).measurable (hL.integrable one_le_two)).symm.trans
      (ae_of_all _ fun q => ?_)
    show ∫ w, τ * ((fderiv ℝ g q.1).comp (dg (σ τ))) w ∂ν = 0
    rw [integral_const_mul, integral_strongDual_stdGaussian, mul_zero]
  -- conditional mean of the limit
  have hQ0c : Continuous Q0 := by
    simp only [Q0]
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        fderiv ℝ (fderiv ℝ g) q.1 (dg σ0 q.2) (dg σ0 q.2) := by fun_prop
    fun_prop
  have hCH : (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => Dgen g c s κ q.1)
      =ᵐ[μ] μ[Q0 | MeasurableSpace.comap Prod.fst inferInstance] := by
    refine EventuallyEq.trans (ae_of_all _ fun q => ?_)
      (condExp_fst hQ0c.measurable (hQ0L.integrable one_le_two))
    let M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      (fderiv ℝ (fderiv ℝ g) q.1).bilinearComp (dg σ0) (dg σ0)
    obtain ⟨iM, hM⟩ := trace_moment M
    show Dgen g c s κ q.1 = ∫ w, (2⁻¹ * M w w + fderiv ℝ g q.1 (dg κ (c - q.1))) ∂ν
    rw [integral_add (iM.const_mul _) (integrable_const _), integral_const_mul, hM, dg_eq κ, map_sum]
    simp only [integral_const, probReal_univ, one_smul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Dgen]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : σ0 j ^ 2 = 2 * (κ j * s j ^ 2) := by
      simp only [σ0]; rw [mul_pow, Real.sq_sqrt (by linarith [hκ j])]; ring
    have h2 : M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)
        = σ0 j ^ 2 * fderiv ℝ (fderiv ℝ g) q.1 (EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1) := by
      show fderiv ℝ (fderiv ℝ g) q.1 (dg σ0 _) (dg σ0 _) = _
      rw [dg_single, bil_smul]
    rw [h2, h1, map_smul]
    simp only [PiLp.sub_apply, smul_eq_mul]
    ring
  have hDL := (memLp_congr_ae hCH).2 (Quantify.memLp_ce hQ0L _)
  refine ⟨hDL, ?_⟩
  have h1 := (err_tendsto (hFH.trans hle) hQ0L hQL hconv).sub (err_tendsto hle hQ0L hQL hconv)
  have h2 := gain_of_ce hFH hle hQ0L hCH
  change Tendsto _ _ (𝓝 (Quantify.gain μ _ _ Q0)) at h1
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [hQL, hZL, self_mem_nhdsWithin] with τ h3 h4 hτ
  have hτ' : (0 : ℝ) < τ := hτ
  have h5 : fone g c s θ τ = fun q => g q.1 + τ * fderiv ℝ g q.1 (dg (σ τ) q.2) + τ ^ 2 * Q τ q := by
    funext q
    rw [hx τ hτ' q]
    simp only [Q]
    rw [mul_inv_cancel_left₀ (by positivity)]; ring
  rw [gain_affine hFH hle h5 hUL hUF h4 (hZ0 τ h4) h3, show (τ ^ 2) ^ 2 = τ ^ 4 by ring,
    inv_mul_cancel_left₀ (by positivity)]
  rfl

end VectorH
#print axioms VectorH.one_observation
