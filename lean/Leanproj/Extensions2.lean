import Leanproj.ExtImports

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal

namespace CompositeExt

/-! ## Example 1: independent GPs and `g(y) = y₁ + y₂` -/

section Example1

/-- **Example 1, core.** If `ρ₁ u₁ + ρ₂ u₂` is Lebesgue-a.e. a function of `u₁ + u₂`,
then `ρ₁ = ρ₂`. (Translate by `(1, -1)`, which preserves Lebesgue measure and the sum.) -/
theorem eq_of_ae_fun_of_sum {ρ₁ ρ₂ : ℝ} {q : ℝ → ℝ}
    (h : ∀ᵐ u ∂(volume : Measure (ℝ × ℝ)), ρ₁ * u.1 + ρ₂ * u.2 = q (u.1 + u.2)) :
    ρ₁ = ρ₂ := by
  have h2 := (quasiMeasurePreserving_add_right (volume : Measure (ℝ × ℝ))
    ((1 : ℝ), (-1 : ℝ))).ae h
  obtain ⟨u, hu1, hu2⟩ := (h.and h2).exists
  simp only [Prod.fst_add, Prod.snd_add] at hu2
  have hs : u.1 + 1 + (u.2 + -1) = u.1 + u.2 := by ring
  rw [hs, ← hu1] at hu2
  linarith

/-- **Example 1.** Let `(h⁽¹⁾(x₁), h⁽²⁾(x₁))` be independent centred Gaussians with
positive variances. If the Composite posterior mean `ρ₁ u₁ + ρ₂ u₂` is almost surely a
function of the observed sum `u₁ + u₂`, then `ρ₁ = ρ₂`. -/
theorem example1 {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {ρ₁ ρ₂ : ℝ} {q : ℝ → ℝ}
    (h : ∀ᵐ u ∂((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)),
      ρ₁ * u.1 + ρ₂ * u.2 = q (u.1 + u.2)) :
    ρ₁ = ρ₂ := by
  have hac : (volume : Measure (ℝ × ℝ)) ≪ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) := by
    rw [Measure.volume_eq_prod]
    exact (gaussianReal_absolutelyContinuous' 0 hv₁).prod
      (gaussianReal_absolutelyContinuous' 0 hv₂)
  exact eq_of_ae_fun_of_sum (hac.ae_le h)

/-- **Example 1, kernel step.** For squared-exponential kernels with different
lengthscales, `ρ₁ ≠ ρ₂` at every `x ≠ x₁` (`d = x - x₁`). -/
theorem se_ratio_ne {d l₁ l₂ : ℝ} (hd : d ≠ 0) (h1 : l₁ ≠ 0) (h2 : l₂ ≠ 0)
    (hl : l₁ ^ 2 ≠ l₂ ^ 2) :
    Real.exp (-d ^ 2 / (2 * l₁ ^ 2)) ≠ Real.exp (-d ^ 2 / (2 * l₂ ^ 2)) := by
  intro h
  rw [Real.exp_eq_exp] at h
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hp1 : 2 * l₁ ^ 2 ≠ 0 := by positivity
  have hp2 : 2 * l₂ ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hp1 hp2] at h
  apply hl
  have : d ^ 2 * (2 * l₂ ^ 2) = d ^ 2 * (2 * l₁ ^ 2) := by linarith
  have := mul_left_cancel₀ hd2 this
  linarith

/-- **Proposition (independent GPs), core.** If `w₁ ⬝ u₁ + w₂ ⬝ u₂` is Lebesgue-a.e. a
function of `u₁ + u₂` on `ℝⁿ × ℝⁿ`, then `w₁ = w₂`. (Translate by `(eᵢ, -eᵢ)` for each `i`.) -/
lemma ae_translate_pi {n : ℕ} {P : (Fin n → ℝ) × (Fin n → ℝ) → Prop}
    (h : ∀ᵐ u ∂(volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))), P u)
    (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    ∀ᵐ u ∂(volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))), P (u + v) := by
  rw [Measure.volume_eq_prod] at h ⊢
  exact (measurePreserving_add_right ((volume : Measure (Fin n → ℝ)).prod volume)
    v).quasiMeasurePreserving.ae h

theorem eq_of_ae_fun_of_sum_vec {n : ℕ} {w₁ w₂ : Fin n → ℝ} {q : (Fin n → ℝ) → ℝ}
    (h : ∀ᵐ u ∂(volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))),
      w₁ ⬝ᵥ u.1 + w₂ ⬝ᵥ u.2 = q (u.1 + u.2)) :
    w₁ = w₂ := by
  set P : (Fin n → ℝ) × (Fin n → ℝ) → Prop := fun u => w₁ ⬝ᵥ u.1 + w₂ ⬝ᵥ u.2 = q (u.1 + u.2)
  have hall : ∀ᵐ u ∂(volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))), ∀ i : Fin n,
      P (u + (Pi.single i 1, -Pi.single i 1)) := by
    rw [ae_all_iff]
    exact fun i => ae_translate_pi h _
  obtain ⟨u, hu, hui⟩ := (h.and hall).exists
  funext i
  have h2 := hui i
  simp only [P, Prod.fst_add, Prod.snd_add, dotProduct_add, dotProduct_neg,
    dotProduct_single, mul_one] at h2
  have hs : u.1 + Pi.single i 1 + (u.2 + -Pi.single i 1) = u.1 + u.2 := by abel
  rw [hs, ← hu] at h2
  linarith

/-- **Proposition (independent GPs).** If the law `ν` of the centred data `(H₁, H₂)` is
equivalent to Lebesgue measure (true for a nondegenerate Gaussian) and the Composite posterior
mean `w₁ ⬝ H₁ + w₂ ⬝ H₂` is `ν`-a.e. a function of the observed sum `H₁ + H₂`, then
`w₁ = w₂`. Conversely, if `w₁ = w₂` the mean is that function of the sum. -/
theorem indep_gps_iff {n : ℕ} {ν : Measure ((Fin n → ℝ) × (Fin n → ℝ))}
    (hac : (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))) ≪ ν) {w₁ w₂ : Fin n → ℝ} :
    (∃ q : (Fin n → ℝ) → ℝ, ∀ᵐ u ∂ν, w₁ ⬝ᵥ u.1 + w₂ ⬝ᵥ u.2 = q (u.1 + u.2)) ↔ w₁ = w₂ := by
  constructor
  · rintro ⟨q, hq⟩
    exact eq_of_ae_fun_of_sum_vec (hac.ae_le hq)
  · rintro rfl
    exact ⟨fun s => w₁ ⬝ᵥ s, ae_of_all _ fun u => (dotProduct_add _ _ _).symm⟩

end Example1

/-! ## Proposition 4: observation noise -/

section Noise

/-- **Proposition 4(a), law step.** Independent `N(0, σ_h²)` and `N(0, s²)` noises add to
`N(0, σ_h² + s²)`, so the rescaled black-box noise `ε_y / α` (variance `σ_y²/α²`) has the
law of `ε_h + ε'`. -/
theorem prop4a {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {εh ε' : Ω → ℝ}
    {vh s2 : ℝ≥0} (hind : IndepFun εh ε' P) (hh : HasLaw εh (gaussianReal 0 vh) P)
    (h' : HasLaw ε' (gaussianReal 0 s2) P) :
    P.map (εh + ε') = gaussianReal 0 (vh + s2) := by
  simpa using gaussianReal_add_gaussianReal_of_indepFun hind hh h'

variable {n : ℕ}

lemma dot_mulVec_symm {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) (u w : Fin n → ℝ) :
    (K *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (K *ᵥ w) := by
  have hT : Kᵀ = K := by
    have := hK.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec, ← hT, vecMul_transpose, hT, dotProduct_comm]

lemma psd_dot_nonneg {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (u : Fin n → ℝ) :
    0 ≤ u ⬝ᵥ (K *ᵥ u) := by
  simpa using hK.dotProduct_mulVec_nonneg u

lemma dot_self_pos {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  simpa using (dotProduct_self_star_pos_iff (v := u)).2 hu

lemma isUnit_psd_add {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) {v : ℝ} (hv : 0 < v) :
    IsUnit (K + v • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [← mulVec_injective_iff_isUnit]
  intro y z hyz
  have hy : (K + v • 1) *ᵥ (y - z) = 0 := by rw [mulVec_sub, hyz, sub_self]
  by_contra hne
  have hne' : y - z ≠ 0 := sub_ne_zero.2 hne
  have h0 : (y - z) ⬝ᵥ ((K + v • 1) *ᵥ (y - z)) = 0 := by rw [hy, dotProduct_zero]
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at h0
  have := psd_dot_nonneg hK (y - z)
  have := dot_self_pos hne'
  nlinarith

lemma isHermitian_add_smul {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) (v : ℝ) :
    (K + v • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
  refine hK.add ?_
  simp [IsHermitian]

/-- **Proposition 4(b).** For `K ⪰ 0`, `0 < v₁ < v₂` and `k ≠ 0`,
`kᵀ (K + v₂ I)⁻¹ k < kᵀ (K + v₁ I)⁻¹ k`: the posterior variance
`k(x,x) - kᵀ (K + v I)⁻¹ k` is strictly increasing in the noise variance `v`. -/
theorem prop4b {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) {v₁ v₂ : ℝ}
    (h1 : 0 < v₁) (h12 : v₁ < v₂) {k : Fin n → ℝ} (hk : k ≠ 0) :
    k ⬝ᵥ ((K + v₂ • 1)⁻¹ *ᵥ k) < k ⬝ᵥ ((K + v₁ • 1)⁻¹ *ᵥ k) := by
  set A₁ := K + v₁ • (1 : Matrix (Fin n) (Fin n) ℝ)
  set A₂ := K + v₂ • (1 : Matrix (Fin n) (Fin n) ℝ)
  set c := v₂ - v₁ with hc
  have hcpos : 0 < c := by linarith
  have hu₁ : IsUnit A₁ := isUnit_psd_add hK h1
  have hu₂ : IsUnit A₂ := isUnit_psd_add hK (h1.trans h12)
  have hd₁ : IsUnit A₁.det := (isUnit_iff_isUnit_det A₁).1 hu₁
  have hd₂ : IsUnit A₂.det := (isUnit_iff_isUnit_det A₂).1 hu₂
  have hA₂ : A₂ = A₁ + c • 1 := by
    simp only [A₁, A₂, c, sub_smul]; abel
  set y := A₂⁻¹ *ᵥ k
  have hky : k = A₂ *ᵥ y := by
    simp only [y, mulVec_mulVec, mul_nonsing_inv _ hd₂, one_mulVec]
  have hy : y ≠ 0 := by
    intro h; apply hk; rw [hky, h, mulVec_zero]
  have hH₂ : A₂.IsHermitian := isHermitian_add_smul hK.1 v₂
  have hpsd₁ : A₁⁻¹.PosSemidef := by
    refine PosSemidef.inv (hK.add (PosSemidef.smul ?_ h1.le))
    exact PosSemidef.one
  -- A₁⁻¹ k = y + c A₁⁻¹ y
  have hA1k : A₁⁻¹ *ᵥ k = y + c • (A₁⁻¹ *ᵥ y) := by
    rw [hky, hA₂, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_mulVec,
      nonsing_inv_mul _ hd₁, one_mulVec, mulVec_smul]
  -- kᵀ A₂⁻¹ k = yᵀ A₂ y
  have hB : k ⬝ᵥ (A₂⁻¹ *ᵥ k) = y ⬝ᵥ (A₂ *ᵥ y) := by
    change k ⬝ᵥ y = _
    rw [hky, dot_mulVec_symm hH₂, dotProduct_comm]
  have haux : A₂ *ᵥ (A₁⁻¹ *ᵥ y) = y + c • (A₁⁻¹ *ᵥ y) := by
    rw [hA₂, add_mulVec, mulVec_mulVec, mul_nonsing_inv _ hd₁, one_mulVec, smul_mulVec,
      one_mulVec]
  -- kᵀ A₁⁻¹ k = yᵀ A₂ y + c (yᵀ y + c yᵀ A₁⁻¹ y)
  have hA : k ⬝ᵥ (A₁⁻¹ *ᵥ k) =
      y ⬝ᵥ (A₂ *ᵥ y) + c * (y ⬝ᵥ y + c * (y ⬝ᵥ (A₁⁻¹ *ᵥ y))) := by
    rw [hA1k, dotProduct_add, dotProduct_smul, smul_eq_mul, hky, dot_mulVec_symm hH₂,
      dot_mulVec_symm hH₂, haux, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hA, hB]
  have hyy := dot_self_pos hy
  have hq := psd_dot_nonneg hpsd₁ y
  have : 0 < c * (y ⬝ᵥ y + c * (y ⬝ᵥ (A₁⁻¹ *ᵥ y))) :=
    mul_pos hcpos (add_pos_of_pos_of_nonneg hyy (mul_nonneg hcpos.le hq))
  linarith

end Noise

/-! ## Small fixes -/

section Fixes

/-- **Theorem 3, `P_g = TZ`.** If `g(u) = g(u') ↔ u - u' ∈ TZ`, the essential periods of
`g` are exactly `TZ`. -/
theorem periods_eq {g : ℝ → ℝ} {T : ℝ}
    (hg : ∀ u u', g u = g u' ↔ ∃ k : ℤ, u - u' = k * T) :
    {d : ℝ | ∀ᵐ z ∂(volume : Measure ℝ), g (z + d) = g z} = {d | ∃ k : ℤ, d = k * T} := by
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h.exists
    obtain ⟨k, hk⟩ := (hg _ _).1 hz
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ae_of_all _ fun z => (hg _ _).2 ⟨k, by ring⟩

/-- **Theorem 3, translation step.** A property that holds for Lebesgue-a.e. `H` holds at
both `H` and `H + v` for Lebesgue-a.e. `H`. -/
theorem ae_and_translate {n : ℕ} {P : (Fin n → ℝ) → Prop}
    (h : ∀ᵐ H ∂(volume : Measure (Fin n → ℝ)), P H) (v : Fin n → ℝ) :
    ∀ᵐ H ∂(volume : Measure (Fin n → ℝ)), P H ∧ P (H + v) :=
  h.and ((quasiMeasurePreserving_add_right (volume : Measure (Fin n → ℝ)) v).ae h)

/-- **Section 4.2, folding step.** `|c + w u| = |c - w u|` for every `u` iff `c = 0` or
`w = 0`. -/
theorem abs_add_eq_abs_sub_iff (c w : ℝ) :
    (∀ u : ℝ, |c + w * u| = |c - w * u|) ↔ (c = 0 ∨ w = 0) := by
  constructor
  · intro h
    have h1 := h 1
    rw [mul_one, abs_eq_abs] at h1
    rcases h1 with h1 | h1
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl) u <;> simp [abs_neg]

/-- **Section 4.2, second-moment step.** For `ε ~ N(0, v)`, the law of `(a + ε)²`
determines `a²` (its mean is `a² + v`). -/
theorem sq_eq_of_map_sq_gaussian {v : ℝ≥0} {a b : ℝ}
    (h : (gaussianReal 0 v).map (fun x => (a + x) ^ 2) =
      (gaussianReal 0 v).map (fun x => (b + x) ^ 2)) :
    a ^ 2 = b ^ 2 := by
  have hm : ∀ c : ℝ, ∫ y, y ∂((gaussianReal 0 v).map (fun x => (c + x) ^ 2)) =
      c ^ 2 + ∫ x, x ^ 2 ∂(gaussianReal 0 v) := by
    intro c
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hi1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    have hi2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hmean : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
    have : (fun x : ℝ => (c + x) ^ 2) = fun x => (c ^ 2 + 2 * c * x) + x ^ 2 := by
      ext x; ring
    rw [this]
    have e1 : ∫ x, (c ^ 2 + 2 * c * x) + x ^ 2 ∂(gaussianReal 0 v) =
        ∫ x, (c ^ 2 + 2 * c * x) ∂(gaussianReal 0 v) + ∫ x, x ^ 2 ∂(gaussianReal 0 v) :=
      integral_add ((integrable_const _).add (hi1.const_mul _)) hi2
    have e2 : ∫ x, (c ^ 2 + 2 * c * x) ∂(gaussianReal 0 v) =
        ∫ _x, c ^ 2 ∂(gaussianReal 0 v) + ∫ x, 2 * c * x ∂(gaussianReal 0 v) :=
      integral_add (integrable_const _) (hi1.const_mul _)
    rw [e1, e2, integral_const_mul, hmean]
    simp
  have := hm a
  rw [h, hm b] at this
  linarith

/-- **Theorem 1, sufficiency for continuous `g`.** A continuous injective `g : ℝ → ℝ` is
strictly monotone or strictly antitone. -/
theorem thm1_injective_monotone {g : ℝ → ℝ} (hc : Continuous g) (hi : Function.Injective g) :
    StrictMono g ∨ StrictAnti g :=
  hc.strictMono_of_inj hi

end Fixes

end CompositeExt

#print axioms CompositeExt.example1
#print axioms CompositeExt.indep_gps_iff
#print axioms CompositeExt.se_ratio_ne
#print axioms CompositeExt.prop4a
#print axioms CompositeExt.prop4b
#print axioms CompositeExt.periods_eq
#print axioms CompositeExt.ae_and_translate
#print axioms CompositeExt.abs_add_eq_abs_sub_iff
#print axioms CompositeExt.sq_eq_of_map_sq_gaussian
#print axioms CompositeExt.thm1_injective_monotone
