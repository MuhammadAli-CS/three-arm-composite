/-
Lean check of `note/quantify_v3.tex`, formulas: the `z^m` example, sums of GPs, gates with one
observation, the limits close to a measured point, and the loss under a shared wrong model.
-/
import Leanproj.QImports
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix NNReal

namespace Quantify

/-! ## Example 2: `g(z) = z^m`, one observation -/

/-- Variance of a two-point law. -/
theorem two_point_variance (p a b : ℝ) :
    p * (a - (p * a + (1 - p) * b)) ^ 2 + (1 - p) * (b - (p * a + (1 - p) * b)) ^ 2
      = p * (1 - p) * (a - b) ^ 2 := by ring

/-- The sign probability `p = 1/(1+e^{-2x})` satisfies `p(1-p) = 1/(4 cosh² x)`. -/
theorem sign_prob (x : ℝ) :
    1 / (1 + Real.exp (-(2 * x))) * (1 - 1 / (1 + Real.exp (-(2 * x))))
      = 1 / (4 * Real.cosh x ^ 2) := by
  have h : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos x
  have h4 := Real.exp_pos (-x)
  rw [Real.cosh_eq, h]
  have e : Real.exp x = 1 / Real.exp (-x) := by field_simp; linarith
  rw [e]
  field_simp
  ring

/-- The posterior odds of the two signs: ratio of the `N(μ,s²)` densities at `r` and `-r`. -/
theorem sign_odds (m r s2 : ℝ) (hs : s2 ≠ 0) :
    Real.exp (-(r - m) ^ 2 / (2 * s2))
        / (Real.exp (-(r - m) ^ 2 / (2 * s2)) + Real.exp (-(-r - m) ^ 2 / (2 * s2)))
      = 1 / (1 + Real.exp (-(2 * (m * r / s2)))) := by
  have h : Real.exp (-(-r - m) ^ 2 / (2 * s2))
      = Real.exp (-(r - m) ^ 2 / (2 * s2)) * Real.exp (-(2 * (m * r / s2))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [h]
  have := Real.exp_pos (-(r - m) ^ 2 / (2 * s2))
  field_simp

/-- Second moment of `N(a, v)`: the posterior mean of `h(x)²`. -/
theorem second_moment (a : ℝ) (v : ℝ≥0) : ∫ y, y ^ 2 ∂(gaussianReal a v) = a ^ 2 + v := by
  have h := variance_eq_sub (μ := gaussianReal a v) (X := id) (memLp_id_gaussianReal 2)
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at h
  linarith

/-- The averaged gain for `m = 2`: `M± = (m' + ρ(±r - m))² + v`, `b = m' - ρ m`, `F = r²`. -/
theorem square_gain (m m' ρ r s2 v : ℝ) :
    1 / (1 + Real.exp (-(2 * (m * r / s2)))) * (1 - 1 / (1 + Real.exp (-(2 * (m * r / s2)))))
        * (((m' + ρ * (r - m)) ^ 2 + v) - ((m' + ρ * (-r - m)) ^ 2 + v)) ^ 2
      = 4 * (m' - ρ * m) ^ 2 * ρ ^ 2 * r ^ 2 / Real.cosh (m * r / s2) ^ 2 := by
  rw [sign_prob]
  have := Real.cosh_pos (m * r / s2)
  field_simp
  ring

/-- For `m = 2`, `V± = 4 a±² v + 2 v²`, so `V₊ - V₋ = 4 v (M₊ - M₋)`; and the realised difference
for the data set with sign `+` is `(1-p) R (p R - 4 v)` with `R = M₊ - M₋`. -/
theorem square_realised (p ap am v : ℝ) :
    (4 * ap ^ 2 * v + 2 * v ^ 2) - (4 * am ^ 2 * v + 2 * v ^ 2)
        = 4 * v * ((ap ^ 2 + v) - (am ^ 2 + v)) ∧
    p * (1 - p) * ((ap ^ 2 + v) - (am ^ 2 + v)) ^ 2
        + (p * (4 * ap ^ 2 * v + 2 * v ^ 2) + (1 - p) * (4 * am ^ 2 * v + 2 * v ^ 2))
        - (4 * ap ^ 2 * v + 2 * v ^ 2)
      = (1 - p) * ((ap ^ 2 + v) - (am ^ 2 + v)) * (p * ((ap ^ 2 + v) - (am ^ 2 + v)) - 4 * v) := by
  constructor <;> ring

/-- Even `m`: the leading term of the gain near the data. `L g(±r)` with `g(z) = z^m`,
`L g(z) = s² g''(z) + (μ - z) g'(z)`. -/
theorem power_generator_diff (k : ℕ) (m r s2 : ℝ) :
    (s2 * ((2 * k + 2) * (2 * k + 1) * r ^ (2 * k)) + (m - r) * ((2 * k + 2) * r ^ (2 * k + 1)))
      - (s2 * ((2 * k + 2) * (2 * k + 1) * (-r) ^ (2 * k))
          + (m - -r) * ((2 * k + 2) * (-r) ^ (2 * k + 1)))
      = 2 * m * (2 * k + 2) * r ^ (2 * k + 1) := by
  have h1 : (-r) ^ (2 * k) = r ^ (2 * k) := Even.neg_pow (even_two_mul k) r
  have h2 : (-r) ^ (2 * k + 1) = -r ^ (2 * k + 1) := Odd.neg_pow (odd_two_mul_add_one k) r
  rw [h1, h2]; ring

/-! ## Proposition 4: sums of independent GPs -/

section Sums

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `(K₁⁻¹ + K₂⁻¹)⁻¹ = K₁ (K₁+K₂)⁻¹ K₂`. -/
lemma parallel_sum {K₁ K₂ : Matrix n n ℝ} (h1 : IsUnit K₁.det) (h2 : IsUnit K₂.det)
    (hS : IsUnit (K₁ + K₂).det) :
    (K₁⁻¹ + K₂⁻¹)⁻¹ = K₁ * (K₁ + K₂)⁻¹ * K₂ := by
  apply Matrix.inv_eq_left_inv
  have e : K₁⁻¹ + K₂⁻¹ = K₂⁻¹ * (K₁ + K₂) * K₁⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul _ h2, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h1, Matrix.mul_one, add_comm]
  calc K₁ * (K₁ + K₂)⁻¹ * K₂ * (K₁⁻¹ + K₂⁻¹)
      = K₁ * (K₁ + K₂)⁻¹ * (K₂ * K₂⁻¹) * (K₁ + K₂) * K₁⁻¹ := by
        rw [e]; simp only [Matrix.mul_assoc]
    _ = K₁ * ((K₁ + K₂)⁻¹ * (K₁ + K₂)) * K₁⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ h2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hS, Matrix.mul_one, Matrix.mul_nonsing_inv _ h1]

/-- **Sums.** Explained variance given `H` minus explained variance given `F`, for
`f = h₁ + h₂`, with kriging weights `w₁, w₂`: the right-hand quadratic form. -/
theorem sum_gain {K₁ K₂ : Matrix n n ℝ} (p1 : K₁.PosDef) (p2 : K₂.PosDef) (w₁ w₂ : n → ℝ) :
    w₁ ⬝ᵥ K₁ *ᵥ w₁ + w₂ ⬝ᵥ K₂ *ᵥ w₂
        - (K₁ *ᵥ w₁ + K₂ *ᵥ w₂) ⬝ᵥ (K₁ + K₂)⁻¹ *ᵥ (K₁ *ᵥ w₁ + K₂ *ᵥ w₂)
      = (w₁ - w₂) ⬝ᵥ (K₁⁻¹ + K₂⁻¹)⁻¹ *ᵥ (w₁ - w₂) := by
  have pS := p1.add p2
  have u1 : IsUnit K₁.det := p1.det_pos.ne'.isUnit
  have u2 : IsUnit K₂.det := p2.det_pos.ne'.isUnit
  have uS : IsUnit (K₁ + K₂).det := pS.det_pos.ne'.isUnit
  have t1 : K₁ᵀ = K₁ := by simpa using p1.isHermitian.eq
  have t2 : K₂ᵀ = K₂ := by simpa using p2.isHermitian.eq
  set T := (K₁ + K₂)⁻¹ with hT
  have a1 : K₁ * T * K₁ + K₁ * T * K₂ = K₁ := by
    rw [← Matrix.mul_add, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uS, Matrix.mul_one]
  have a2 : K₂ * T * K₁ + K₂ * T * K₂ = K₂ := by
    rw [← Matrix.mul_add, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uS, Matrix.mul_one]
  have a3 : K₁ * T * K₁ + K₂ * T * K₁ = K₁ := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, Matrix.mul_nonsing_inv _ uS, Matrix.one_mul]
  have sw : K₂ * T * K₁ = K₁ * T * K₂ := by
    have := a1.trans a3.symm
    exact (add_left_cancel this).symm
  rw [parallel_sum u1 u2 uS, ← hT]
  have mv : ∀ (A B : Matrix n n ℝ) (x y : n → ℝ), Aᵀ = A →
      (A *ᵥ x) ⬝ᵥ T *ᵥ (B *ᵥ y) = x ⬝ᵥ (A * T * B) *ᵥ y := by
    intro A B x y hA
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hA,
      ← Matrix.dotProduct_mulVec, Matrix.mul_assoc]
  have q1 : w₁ ⬝ᵥ K₁ *ᵥ w₁ = w₁ ⬝ᵥ (K₁ * T * K₁) *ᵥ w₁ + w₁ ⬝ᵥ (K₁ * T * K₂) *ᵥ w₁ := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, a1]
  have q2 : w₂ ⬝ᵥ K₂ *ᵥ w₂ = w₂ ⬝ᵥ (K₂ * T * K₁) *ᵥ w₂ + w₂ ⬝ᵥ (K₂ * T * K₂) *ᵥ w₂ := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, a2]
  rw [q1, q2, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    mv K₁ K₁ _ _ t1, mv K₁ K₂ _ _ t1, mv K₂ K₁ _ _ t2, mv K₂ K₂ _ _ t2, sw,
    Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  ring

/-- The gain is zero exactly when the two kriging weights agree. -/
theorem sum_gain_eq_zero_iff {K₁ K₂ : Matrix n n ℝ} (p1 : K₁.PosDef) (p2 : K₂.PosDef)
    (w₁ w₂ : n → ℝ) :
    (w₁ - w₂) ⬝ᵥ (K₁⁻¹ + K₂⁻¹)⁻¹ *ᵥ (w₁ - w₂) = 0 ↔ w₁ = w₂ := by
  have hP : ((K₁⁻¹ + K₂⁻¹)⁻¹).PosDef := (p1.inv.add p2.inv).inv
  constructor
  · intro h
    by_contra hne
    have := hP.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    simp only [star_trivial] at this
    exact absurd h this.ne'
  · rintro rfl; simp

end Sums

/-! ## Proposition 5: gates with one observation -/

/-- Variance explained by one bit `F` with `P(F=1) = p₁`, when `P(f=1) = p` and
`P(f=F=1) = c`: `M_F` is `c/p₁` or `(p-c)/(1-p₁)`. -/
theorem bit_explained {p p₁ c : ℝ} (h0 : p₁ ≠ 0) (h1 : p₁ ≠ 1) :
    p₁ * (c / p₁ - p) ^ 2 + (1 - p₁) * ((p - c) / (1 - p₁) - p) ^ 2
      = (c - p₁ * p) ^ 2 / (p₁ * (1 - p₁)) := by
  have h2 : 1 - p₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  field_simp
  ring

/-! ## Proposition 6: close to a measured point -/

lemma ratio_bounds (q : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    0 ≤ (1 - ρ ^ q) / (1 - ρ) ∧ (1 - ρ ^ q) / (1 - ρ) ≤ q := by
  have hd : 0 < 1 - ρ := by linarith
  have hg : (1 - ρ ^ q) / (1 - ρ) = ∑ i ∈ Finset.range q, ρ ^ i := by
    rw [div_eq_iff hd.ne', geom_sum_mul_neg]
  rw [hg]
  refine ⟨Finset.sum_nonneg fun i _ => pow_nonneg h0 i, ?_⟩
  calc ∑ i ∈ Finset.range q, ρ ^ i ≤ ∑ _i ∈ Finset.range q, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ h0 h1.le
    _ = q := by simp

lemma ratio_tendsto (q : ℕ) :
    Tendsto (fun ρ : ℝ => (1 - ρ ^ q) / (1 - ρ)) (𝓝[<] 1) (𝓝 q) := by
  have h : Tendsto (fun ρ : ℝ => ∑ i ∈ Finset.range q, ρ ^ i) (𝓝[<] 1) (𝓝 q) := by
    have hc : Continuous fun ρ : ℝ => ∑ i ∈ Finset.range q, ρ ^ i := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hd : 1 - ρ ≠ 0 := by have : ρ < 1 := hρ; linarith
  rw [eq_div_iff hd, geom_sum_mul_neg]

lemma near_one : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 ≤ ρ ∧ ρ < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ρ h1 h0
  exact ⟨(Set.mem_Ioi.1 h0).le, h1⟩

/-- **Smooth rules.** With Hermite coefficients `c_q`, `∑ q² c_q² < ∞`, the squared `L²` distance
between `(M(H) - f(x₁))/(1-ρ)` and `L g(h(x₁))` tends to zero. -/
theorem smooth_limit {c : ℕ → ℝ} (hc : Summable fun q : ℕ => (q : ℝ) ^ 2 * c q ^ 2) :
    Tendsto (fun ρ : ℝ => ∑' q : ℕ, c q ^ 2 * (q - (1 - ρ ^ q) / (1 - ρ)) ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
    (f := fun (ρ : ℝ) (q : ℕ) => c q ^ 2 * (q - (1 - ρ ^ q) / (1 - ρ)) ^ 2)
    (g := fun _ => (0 : ℝ)) hc ?_ ?_
  · simpa using h
  · intro q
    have := ((tendsto_const_nhds (x := (q : ℝ))).sub (ratio_tendsto q)).pow 2
    simpa using this.const_mul (c q ^ 2)
  · filter_upwards [near_one] with ρ hρ q
    obtain ⟨b0, b1⟩ := ratio_bounds q hρ.1 hρ.2
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- **Variance.** `E V(H) / (1-ρ) → 2 ∑ q c_q²`, where `E V(H) = ∑ c_q² (1 - ρ^{2q})`. -/
theorem variance_limit {c : ℕ → ℝ} (hc : Summable fun q : ℕ => (q : ℝ) * c q ^ 2) :
    Tendsto (fun ρ : ℝ => ∑' q : ℕ, c q ^ 2 * ((1 - ρ ^ (2 * q)) / (1 - ρ)))
      (𝓝[<] 1) (𝓝 (∑' q : ℕ, 2 * ((q : ℝ) * c q ^ 2))) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun q => 2 * ((q : ℝ) * c q ^ 2))
    (hc.mul_left 2) ?_ ?_
  · intro q
    have := (ratio_tendsto (2 * q)).const_mul (c q ^ 2)
    refine this.trans (le_of_eq ?_)
    congr 1; push_cast; ring
  · filter_upwards [near_one] with ρ hρ q
    obtain ⟨b0, b1⟩ := ratio_bounds (2 * q) hρ.1 hρ.2
    rw [Real.norm_of_nonneg (by positivity)]
    push_cast at b1
    nlinarith [sq_nonneg (c q)]

/-- **One gate.** `B r` stands for `Φ₂(z,z;r)`. Given `(p - B r)/√(1-r) → κ` as `r → 1⁻`
(in the note `κ = φ(z)/√π`), the gain `(B(ρ²) - p²) - (B ρ - p²)²/(p(1-p))` divided by `√(1-ρ)`
tends to `(2 - √2) κ`. -/
theorem gate_limit {B : ℝ → ℝ} {p κ : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hB : Tendsto (fun r => (p - B r) / √(1 - r)) (𝓝[<] 1) (𝓝 κ)) :
    Tendsto (fun ρ => ((B (ρ ^ 2) - p ^ 2) - (B ρ - p ^ 2) ^ 2 / (p * (1 - p))) / √(1 - ρ))
      (𝓝[<] 1) (𝓝 ((2 - √2) * κ)) := by
  have hp2 : 1 - p ≠ 0 := sub_ne_zero.2 (Ne.symm hp1)
  have hsq : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_pow 2).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using this
    · filter_upwards [near_one] with ρ hρ
      exact pow_lt_one₀ hρ.1 hρ.2 two_ne_zero
  have h1 := hB.comp hsq
  have hs2 : Tendsto (fun ρ : ℝ => √(1 + ρ)) (𝓝[<] 1) (𝓝 √2) := by
    have hc : Continuous fun ρ : ℝ => √(1 + ρ) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    convert this using 2; norm_num
  have hs0 : Tendsto (fun ρ : ℝ => √(1 - ρ)) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous fun ρ : ℝ => √(1 - ρ) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  -- gain/√t = 2 q/√t - (p - B(ρ²))/√t - (q/√t)² √t / (p(1-p)), with q = p - B ρ
  have hlim : Tendsto (fun ρ => 2 * ((p - B ρ) / √(1 - ρ))
      - (p - B (ρ ^ 2)) / √(1 - ρ ^ 2) * √(1 + ρ)
      - ((p - B ρ) / √(1 - ρ)) ^ 2 * √(1 - ρ) / (p * (1 - p)))
      (𝓝[<] 1) (𝓝 (2 * κ - κ * √2 - κ ^ 2 * 0 / (p * (1 - p)))) :=
    ((hB.const_mul 2).sub (h1.mul hs2)).sub (((hB.pow 2).mul hs0).div_const _)
  have e : 2 * κ - κ * √2 - κ ^ 2 * 0 / (p * (1 - p)) = (2 - √2) * κ := by ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [near_one] with ρ hρ
  have a1 : 0 < 1 - ρ := by linarith [hρ.2]
  have a2 : 0 < 1 + ρ := by linarith [hρ.1]
  have b1 : √(1 - ρ) ≠ 0 := (Real.sqrt_pos.2 a1).ne'
  have b2 : √(1 + ρ) ≠ 0 := (Real.sqrt_pos.2 a2).ne'
  have hfac : √(1 - ρ ^ 2) = √(1 - ρ) * √(1 + ρ) := by
    rw [← Real.sqrt_mul a1.le]; congr 1; ring
  rw [hfac]
  field_simp
  ring

/-! ## Example 8: a loss under a shared wrong model -/

/-- `a, b` are `h₁(x₁), h₂(x₁)`: uncorrelated, unit second moments. Composite's prediction
`(ρ+δ)a + (ρ-δ)b` is at squared distance exactly `2δ²` from the true posterior mean `ρ(a+b)`,
which is what BlackBox-Induced predicts. -/
theorem shared_wrong_model {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {a b : Ω → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (h1 : ∫ ω, a ω ^ 2 ∂μ = 1) (h2 : ∫ ω, b ω ^ 2 ∂μ = 1)
    (h3 : ∫ ω, a ω * b ω ∂μ = 0) (ρ δ : ℝ) :
    ∫ ω, (((ρ + δ) * a ω + (ρ - δ) * b ω) - ρ * (a ω + b ω)) ^ 2 ∂μ = 2 * δ ^ 2 := by
  have i1 := ha.integrable_sq
  have i2 := hb.integrable_sq
  have i3 : Integrable (fun ω => a ω * b ω) μ := ha.integrable_mul hb
  have e : ∀ ω, (((ρ + δ) * a ω + (ρ - δ) * b ω) - ρ * (a ω + b ω)) ^ 2
      = (δ ^ 2 * a ω ^ 2 + δ ^ 2 * b ω ^ 2) - 2 * δ ^ 2 * (a ω * b ω) := by intro ω; ring
  simp_rw [e]
  have i12 : Integrable (fun ω => δ ^ 2 * a ω ^ 2 + δ ^ 2 * b ω ^ 2) μ :=
    (i1.const_mul _).add (i2.const_mul _)
  rw [integral_sub i12 (i3.const_mul _),
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, h1, h2, h3]
  ring

end Quantify
