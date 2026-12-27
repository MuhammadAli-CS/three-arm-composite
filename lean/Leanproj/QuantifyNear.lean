/-
Lean check of the arguments for predicting close to a measured point, as written in
`note/near_data_onepage.tex` and Proposition 6 of `note/quantify_v4.tex`:
the Taylor argument for smooth rules and the direct argument for one gate.
-/
import Leanproj.Quantify
import Leanproj.QuantifyAlg

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Quantify

/-! ## Smooth rules -/

/-- Second-order Taylor formula. -/
lemma taylor_two {g g' g'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x)
    (h2 : ∀ x, HasDerivAt g' (g'' x) x) (z d : ℝ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, g (z + d) - g z - g' z * d = g'' (z + θ * d) / 2 * d ^ 2 := by
  have a : ∀ u : ℝ, HasDerivAt (fun u : ℝ => z + u * d) d u := fun u => by
    simpa using ((hasDerivAt_id u).mul_const d).const_add z
  have b : ∀ u : ℝ, HasDerivAt (fun u : ℝ => g' z * (u * d)) (g' z * d) u := fun u => by
    simpa using ((hasDerivAt_id u).mul_const d).const_mul (g' z)
  have p : ∀ u : ℝ, HasDerivAt (fun u : ℝ => g (z + u * d) - g' z * (u * d))
      (g' (z + u * d) * d - g' z * d) u := fun u =>
    (HasDerivAt.comp u (h1 (z + u * d)) (a u)).sub (b u)
  have q : ∀ u : ℝ, HasDerivAt (fun u : ℝ => g' (z + u * d)) (g'' (z + u * d) * d) u := fun u =>
    HasDerivAt.comp u (h2 (z + u * d)) (a u)
  have sq : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := fun u => by
    simpa using hasDerivAt_pow 2 u
  obtain ⟨c, hc, e1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ (zero_lt_one' ℝ)
    (fun x _ => (p x).continuousAt.continuousWithinAt) (fun x _ => p x) _ _
    (fun x _ => (sq x).continuousAt.continuousWithinAt) (fun x _ => sq x)
  obtain ⟨θ, hθ, e2⟩ := exists_hasDerivAt_eq_slope _ _ hc.1
    (fun x _ => (q x).continuousAt.continuousWithinAt) (fun x _ => q x)
  have hc0 : c ≠ 0 := hc.1.ne'
  refine ⟨θ, ⟨hθ.1, hθ.2.trans hc.2⟩, ?_⟩
  rw [eq_div_iff (by simpa using hc0)] at e2
  simp only [one_mul, zero_mul, add_zero, mul_zero, sub_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at e1 e2
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc0)
  linear_combination -e1 - d * e2

section Smooth

variable (g g' g'' : ℝ → ℝ) (m s : ℝ)

/-- The step `δ = h(x) - h(x₁)` given `h(x₁) = z`, with `t = 1 - ρ` and standard normal `n`. -/
noncomputable def del (t z n : ℝ) : ℝ := t * (m - z) + s * √(t * (2 - t)) * n

/-- Composite's prediction given `h(x₁) = z`. -/
noncomputable def pred (t z : ℝ) : ℝ := ∫ n, g (z + del m s t z n) ∂(gaussianReal 0 1)

/-- `L g(z) = s² g''(z) + (μ - z) g'(z)`. -/
def Lop (z : ℝ) : ℝ := s ^ 2 * g'' z + (m - z) * g' z

/-- Second-order remainder divided by `t`. -/
noncomputable def rem (t z n : ℝ) : ℝ :=
  (g (z + del m s t z n) - g z - g' z * del m s t z n) / t

/-- Polynomial envelope. -/
def env (z n : ℝ) : ℝ := (1 + |m| + 2 * |z|) * (1 + 2 * |s| * |n|)

variable {g g' g'' m s}

lemma del_eq {t : ℝ} (h0 : 0 ≤ t) (z n : ℝ) :
    del m s t z n = √t * (√t * (m - z) + s * √(2 - t) * n) := by
  have := Real.mul_self_sqrt h0
  rw [del, Real.sqrt_mul h0]
  linear_combination (-(m - z)) * this

lemma core_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (z n : ℝ) :
    |√t * (m - z) + s * √(2 - t) * n| ≤ |m| + |z| + 2 * |s| * |n| := by
  have a : √t ≤ 1 := Real.sqrt_le_one.2 h1
  have b : √(2 - t) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have c : |m - z| ≤ |m| + |z| := abs_sub m z
  calc _ ≤ |√t * (m - z)| + |s * √(2 - t) * n| := abs_add_le _ _
    _ = √t * |m - z| + √(2 - t) * (|s| * |n|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    _ ≤ 1 * (|m| + |z|) + 2 * (|s| * |n|) := by
        gcongr
    _ = _ := by ring

lemma core_le_env (z n : ℝ) : 1 + |z| + (|m| + |z| + 2 * |s| * |n|) ≤ env m s z n := by
  unfold env
  have : 0 ≤ (|m| + 2 * |z|) * (2 * |s| * |n|) := by positivity
  nlinarith

lemma abs_del_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (z n : ℝ) :
    |del m s t z n| ≤ |m| + |z| + 2 * |s| * |n| := by
  rw [del_eq h0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have a : √t ≤ 1 := Real.sqrt_le_one.2 h1
  calc _ ≤ 1 * |√t * (m - z) + s * √(2 - t) * n| := by gcongr
    _ ≤ _ := by rw [one_mul]; exact core_le h0 h1 z n

lemma del_sq_div {t : ℝ} (h0 : 0 < t) (z n : ℝ) :
    del m s t z n ^ 2 / t = (√t * (m - z) + s * √(2 - t) * n) ^ 2 := by
  rw [del_eq h0.le, mul_pow, Real.sq_sqrt h0.le]; field_simp

lemma rem_bound (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k)
    {t : ℝ} (h0 : 0 < t) (ht : t ≤ 1) (z n : ℝ) :
    |rem g g' m s t z n| ≤ C * env m s z n ^ (k + 2) := by
  obtain ⟨θ, hθ, e⟩ := taylor_two h1 h2 z (del m s t z n)
  have hE := core_le_env (m := m) (s := s) z n
  have e' : rem g g' m s t z n = g'' (z + θ * del m s t z n) / 2
      * (√t * (m - z) + s * √(2 - t) * n) ^ 2 := by
    rw [rem, e, mul_div_assoc, del_sq_div h0]
  have b1 : 1 + |z + θ * del m s t z n| ≤ env m s z n := by
    have h3 : |θ * del m s t z n| ≤ |del m s t z n| := by
      rw [abs_mul, abs_of_pos hθ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hθ.2.le
    linarith [abs_add_le z (θ * del m s t z n), abs_del_le (m := m) (s := s) h0.le ht z n]
  have b2 : |√t * (m - z) + s * √(2 - t) * n| ≤ env m s z n := by
    linarith [core_le (m := m) (s := s) h0.le ht z n, abs_nonneg z]
  have hE0 : 0 ≤ env m s z n := by unfold env; positivity
  rw [e', abs_mul, abs_div, abs_two, abs_pow, pow_add]
  calc _ ≤ (C * env m s z n ^ k) * env m s z n ^ 2 := by
        gcongr
        have := (hg (z + θ * del m s t z n)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b1 k) hC)
        linarith [abs_nonneg (g'' (z + θ * del m s t z n))]
    _ = _ := by ring

lemma rem_tendsto (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    (hc : Continuous g'') (z n : ℝ) :
    Tendsto (fun t => rem g g' m s t z n) (𝓝[>] 0) (𝓝 (s ^ 2 * g'' z * n ^ 2)) := by
  choose θ hθ e using fun t => taylor_two h1 h2 z (del m s t z n)
  have hd : Tendsto (fun t => del m s t z n) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun t => del m s t z n := by unfold del; fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [del] using this
  have hd' : Tendsto (fun t => θ t * del m s t z n) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (by simpa using hd.norm)
    rw [norm_mul, Real.norm_of_nonneg (hθ t).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ t).2.le
  have a1 : Tendsto (fun t => g'' (z + θ t * del m s t z n) / 2) (𝓝[>] 0) (𝓝 (g'' z / 2)) := by
    have := (hc.tendsto (z + 0)).comp (hd'.const_add z)
    simpa using this.div_const 2
  have a2 : Tendsto (fun t : ℝ => (√t * (m - z) + s * √(2 - t) * n) ^ 2) (𝓝[>] 0)
      (𝓝 ((s * √2 * n) ^ 2)) := by
    have c : Continuous fun t : ℝ => (√t * (m - z) + s * √(2 - t) * n) ^ 2 := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have a3 := a1.mul a2
  have e3 : g'' z / 2 * (s * √2 * n) ^ 2 = s ^ 2 * g'' z * n ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [e3] at a3
  refine a3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [rem, e t, mul_div_assoc, del_sq_div ht]

/-- Gaussians have all moments, in the form used for the dominating functions. -/
lemma integrable_poly (a : ℝ) (v : ℝ≥0) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (j : ℕ) :
    Integrable (fun z : ℝ => (A + B * |z|) ^ j) (gaussianReal a v) := by
  have h0 : MemLp (fun z : ℝ => |z|) (j : ℝ≥0∞) (gaussianReal a v) :=
    (memLp_id_gaussianReal' (μ := a) (v := v) (j : ℝ≥0∞) (ENNReal.natCast_ne_top j)).norm
  have hc : MemLp (fun _ : ℝ => A) (j : ℝ≥0∞) (gaussianReal a v) := memLp_const A
  have h : MemLp (fun z : ℝ => A + B * |z|) (j : ℝ≥0∞) (gaussianReal a v) :=
    hc.add (h0.const_mul B)
  have h1 : Integrable (fun z : ℝ => ‖A + B * |z|‖ ^ j) (gaussianReal a v) :=
    h.integrable_norm_pow'
  refine h1.congr (ae_of_all _ fun z => ?_)
  have hn : ‖A + B * |z|‖ = A + B * |z| := Real.norm_of_nonneg (by positivity)
  simp only [hn]

lemma integrable_env_pow (z : ℝ) (j : ℕ) :
    Integrable (fun n => env m s z n ^ j) (gaussianReal 0 1) := by
  simp only [env, mul_pow]
  exact (integrable_poly 0 1 zero_le_one (by positivity) j).const_mul _

lemma continuous_rem (hg : Continuous g) (hg' : Continuous g') (t : ℝ) :
    Continuous fun p : ℝ × ℝ => rem g g' m s t p.1 p.2 := by
  unfold rem del; fun_prop

lemma integrable_rem (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k)
    {t : ℝ} (h0 : 0 < t) (ht : t ≤ 1) (z : ℝ) :
    Integrable (fun n => rem g g' m s t z n) (gaussianReal 0 1) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have c : Continuous fun n => rem g g' m s t z n := by unfold rem del; fun_prop
  exact ((integrable_env_pow z (k + 2)).const_mul C).mono' c.aestronglyMeasurable
    (ae_of_all _ fun n => rem_bound h1 h2 hC hg h0 ht z n)

/-- `(M(z) - g(z))/t = (μ - z) g'(z) + E[remainder]`. -/
lemma pred_eq (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k)
    {t : ℝ} (h0 : 0 < t) (ht : t ≤ 1) (z : ℝ) :
    (pred g m s t z - g z) / t
      = (m - z) * g' z + ∫ n, rem g g' m s t z n ∂(gaussianReal 0 1) := by
  have iid : Integrable (fun n : ℝ => n) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have ir := integrable_rem (m := m) (s := s) h1 h2 hC hg h0 ht z
  have e : ∀ n, g (z + del m s t z n) = (g z + g' z * (t * (m - z)))
      + ((g' z * (s * √(t * (2 - t)))) * n + t * rem g g' m s t z n) := by
    intro n
    have : t * rem g g' m s t z n = g (z + del m s t z n) - g z - g' z * del m s t z n := by
      rw [rem]; field_simp
    rw [this, del]; ring
  have : pred g m s t z = (g z + g' z * (t * (m - z)))
      + t * ∫ n, rem g g' m s t z n ∂(gaussianReal 0 1) := by
    rw [pred]; simp_rw [e]
    have i12 : Integrable (fun n => g' z * (s * √(t * (2 - t))) * n + t * rem g g' m s t z n)
        (gaussianReal 0 1) := (iid.const_mul _).add (ir.const_mul _)
    rw [integral_add (integrable_const _) i12,
      integral_add (iid.const_mul _) (ir.const_mul _), integral_const_mul, integral_const_mul,
      integral_id_gaussianReal]
    simp
  rw [this]; field_simp; ring

lemma mean_rem_tendsto (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    (hc : Continuous g'') {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k)
    (z : ℝ) :
    Tendsto (fun t => ∫ n, rem g g' m s t z n ∂(gaussianReal 0 1)) (𝓝[>] 0)
      (𝓝 (s ^ 2 * g'' z)) := by
  have hlim : ∫ n, s ^ 2 * g'' z * n ^ 2 ∂(gaussianReal 0 1) = s ^ 2 * g'' z := by
    rw [integral_const_mul, second_moment]; simp
  rw [← hlim]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  refine tendsto_integral_filter_of_dominated_convergence (fun n => C * env m s z n ^ (k + 2))
    ?_ ?_ ((integrable_env_pow z (k + 2)).const_mul C) (ae_of_all _ fun n => rem_tendsto h1 h2 hc z n)
  · filter_upwards [hev] with t ht
    exact (integrable_rem h1 h2 hC hg ht.1 ht.2 z).aestronglyMeasurable
  · filter_upwards [hev] with t ht
    exact ae_of_all _ fun n => rem_bound h1 h2 hC hg ht.1 ht.2 z n

/-- **Step 1, pointwise**: `(M(z) - g(z))/t → L g(z)`. -/
theorem expand_pointwise (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    (hc : Continuous g'') {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k)
    (z : ℝ) :
    Tendsto (fun t => (pred g m s t z - g z) / t) (𝓝[>] 0) (𝓝 (Lop g' g'' m s z)) := by
  have h := (mean_rem_tendsto (m := m) (s := s) h1 h2 hc hC hg z).const_add ((m - z) * g' z)
  rw [show (m - z) * g' z + s ^ 2 * g'' z = Lop g' g'' m s z by unfold Lop; ring] at h
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact (pred_eq h1 h2 hC hg ht.1 ht.2 z).symm

/-- **Step 1, in mean square** over `h(x₁) ~ N(a, v)`. -/
theorem expand_L2 (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    (hc : Continuous g'') {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k)
    (a : ℝ) (v : ℝ≥0) :
    Tendsto (fun t => ∫ z, ((pred g m s t z - g z) / t - Lop g' g'' m s z) ^ 2
      ∂(gaussianReal a v)) (𝓝[>] 0) (𝓝 0) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  set K : ℝ := ∫ n, (1 + 2 * |s| * |n|) ^ (k + 2) ∂(gaussianReal 0 1) with hK
  have hK0 : 0 ≤ K := integral_nonneg fun n => by positivity
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  have e : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z, (pred g m s t z - g z) / t - Lop g' g'' m s z
      = ∫ n, rem g g' m s t z n ∂(gaussianReal 0 1) - s ^ 2 * g'' z := by
    intro t h0 ht z
    rw [pred_eq h1 h2 hC hg h0 ht z, Lop]; ring
  have bd : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z,
      ‖((pred g m s t z - g z) / t - Lop g' g'' m s z) ^ 2‖
        ≤ (C * K + s ^ 2 * C) ^ 2 * (1 + |m| + 2 * |z|) ^ (2 * (k + 2)) := by
    intro t h0 ht z
    have hA : 1 ≤ 1 + |m| + 2 * |z| := by linarith [abs_nonneg m, abs_nonneg z]
    have b1 : |∫ n, rem g g' m s t z n ∂(gaussianReal 0 1)|
        ≤ C * K * (1 + |m| + 2 * |z|) ^ (k + 2) := by
      refine (abs_integral_le_integral_abs).trans ?_
      calc _ ≤ ∫ n, C * env m s z n ^ (k + 2) ∂(gaussianReal 0 1) :=
            integral_mono (integrable_rem h1 h2 hC hg h0 ht z).abs
              ((integrable_env_pow z (k + 2)).const_mul C)
              fun n => rem_bound h1 h2 hC hg h0 ht z n
        _ = _ := by
            simp only [env, mul_pow]
            rw [integral_const_mul, integral_const_mul, hK]; ring
    have b2 : |s ^ 2 * g'' z| ≤ s ^ 2 * C * (1 + |m| + 2 * |z|) ^ (k + 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hg z).trans ?_) (sq_nonneg s)
      refine mul_le_mul_of_nonneg_left ?_ hC
      calc (1 + |z|) ^ k ≤ (1 + |m| + 2 * |z|) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg m, abs_nonneg z]) k
        _ ≤ _ := pow_le_pow_right₀ hA (by omega)
    rw [e h0 ht, Real.norm_eq_abs, abs_pow, mul_comm 2 (k + 2), pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc _ ≤ _ := abs_sub _ _
      _ ≤ _ := add_le_add b1 b2
      _ = _ := by ring
  have hint : Integrable (fun z : ℝ => (C * K + s ^ 2 * C) ^ 2
      * (1 + |m| + 2 * |z|) ^ (2 * (k + 2))) (gaussianReal a v) :=
    (integrable_poly a v (by positivity) zero_le_two _).const_mul _
  have h := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal a v)
    (l := 𝓝[>] (0 : ℝ)) (f := fun _ => (0 : ℝ))
    (F := fun t z => ((pred g m s t z - g z) / t - Lop g' g'' m s z) ^ 2) _
    ?_ (by filter_upwards [hev] with t ht using ae_of_all _ (bd ht.1 ht.2)) hint ?_
  · simpa using h
  · filter_upwards [hev] with t ht
    have hs : StronglyMeasurable fun z => ∫ n, rem g g' m s t z n ∂(gaussianReal 0 1) :=
      ((continuous_rem (m := m) (s := s) cg cg' t).stronglyMeasurable).integral_prod_right'
    have : (fun z => ((pred g m s t z - g z) / t - Lop g' g'' m s z) ^ 2)
        = fun z => (∫ n, rem g g' m s t z n ∂(gaussianReal 0 1) - s ^ 2 * g'' z) ^ 2 := by
      ext z; rw [e ht.1 ht.2]
    rw [this]
    exact ((hs.sub (hc.stronglyMeasurable.const_mul _)).pow 2).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    have := ((expand_pointwise (m := m) (s := s) h1 h2 hc hC hg z).sub_const
      (Lop g' g'' m s z)).pow 2
    simpa using this

end Smooth

section Gain

variable {Ω : Type*} {𝓕 𝓗 m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Step 2.** If `M_t(H) = G + t L + t E_t`, where `G` is known from `F` and `E_t → 0` in mean
square, then `Δ_t / t² → E Var(L | F)`. -/
theorem gain_div_sq_tendsto (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {f E : ℝ → Ω → ℝ} {G L : Ω → ℝ}
    (hf : ∀ t, MemLp (f t) 2 μ) (hG : MemLp G 2 μ) (hGm : StronglyMeasurable[𝓕] G)
    (hL : MemLp L 2 μ)
    (hM : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ[f t | 𝓗] =ᵐ[μ] fun ω => G ω + t * L ω + t * E t ω)
    (hE : Tendsto (fun t => ∫ ω, E t ω ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => gain μ 𝓕 𝓗 (f t) / t ^ 2) (𝓝[>] 0) (𝓝 (∫ ω, (Var[L; μ | 𝓕]) ω ∂μ)) := by
  have hF := hFH.trans hH
  set r := rms μ (L - μ[L | 𝓕]) with hr
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |√(gain μ 𝓕 𝓗 (f t)) / t - r| ≤ √(∫ ω, E t ω ^ 2 ∂μ) := by
    filter_upwards [hM, self_mem_nhdsWithin] with t ht h0
    have h0 : 0 < t := h0
    have hE2 : MemLp (E t) 2 μ := by
      have h := (((memLp_ce (hf t) 𝓗).sub hG).sub (hL.const_mul t)).const_mul t⁻¹
      refine h.ae_eq ?_
      filter_upwards [ht] with ω hω
      simp only [Pi.sub_apply, hω]; field_simp; ring
    have hl : MemLp (G + fun ω => t * L ω) 2 μ := hG.add (hL.const_mul t)
    have h := sqrt_gain_sub_le (c₀ := 0) (B := t * √(∫ ω, E t ω ^ 2 ∂μ)) hFH hH (hf t) hl
      (hE2.const_mul t) (by
        filter_upwards [ht] with ω hω
        simp only [Pi.add_apply, hω]; ring)
      (le_of_eq (by
        rw [rms]; simp_rw [mul_pow]
        rw [integral_const_mul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq h0.le]))
    have e : rms μ ((G + fun ω => t * L ω) - μ[G + fun ω => t * L ω | 𝓕]) = t * r := by
      have a1 := condExp_add (hG.integrable one_le_two)
        ((hL.const_mul t).integrable one_le_two) 𝓕
      have a2 := condExp_smul (μ := μ) t L 𝓕
      have a3 := condExp_of_stronglyMeasurable hF hGm (hG.integrable one_le_two)
      have : (G + fun ω => t * L ω) - μ[G + fun ω => t * L ω | 𝓕]
          =ᵐ[μ] fun ω => t * (L - μ[L | 𝓕]) ω := by
        filter_upwards [a1, a2] with ω b1 b2
        have b2' : (μ[fun ω => t * L ω | 𝓕]) ω = t * (μ[L | 𝓕]) ω := b2
        simp only [Pi.sub_apply, b1, Pi.add_apply, a3, b2']; ring
      rw [rms_congr this, hr, rms, rms]; simp_rw [mul_pow]
      rw [integral_const_mul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq h0.le]
    rw [e] at h
    have : √(gain μ 𝓕 𝓗 (f t)) / t - r = (√(gain μ 𝓕 𝓗 (f t)) - t * r) / t := by field_simp
    rw [this, abs_div, abs_of_pos h0, div_le_iff₀ h0, mul_comm _ t]; exact h
  have hsq : Tendsto (fun t => √(∫ ω, E t ω ^ 2 ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hE
    rw [Real.sqrt_zero] at this
    exact this
  have hlim : Tendsto (fun t => √(gain μ 𝓕 𝓗 (f t)) / t) (𝓝[>] 0) (𝓝 r) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) key hsq)
  have h2 := hlim.pow 2
  have er : r ^ 2 = ∫ ω, (Var[L; μ | 𝓕]) ω ∂μ := by
    rw [hr, rms, Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _), condVar,
      integral_condExp hF]
    rfl
  rw [er] at h2
  refine h2.congr fun t => ?_
  rw [div_pow, Real.sq_sqrt (gain_nonneg hFH hH (hf t))]

/-- **Smooth rules, assembled.** `Z = h(x₁) ~ N(m, v)`; the hypothesis `hM` is GP conditioning,
`E[f(x) | H] = M_t(Z)`. Then `Δ/t² → E Var(L g(Z) | F)`. -/
theorem smooth_gain (hFH : 𝓕 ≤ 𝓗) (hH : 𝓗 ≤ m₀) {g g' g'' : ℝ → ℝ} {m s : ℝ} {v : ℝ≥0}
    (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    (hc : Continuous g'') {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k)
    {f : ℝ → Ω → ℝ} {Z : Ω → ℝ} (hZ : Measurable Z) (law : μ.map Z = gaussianReal m v)
    (hf : ∀ t, MemLp (f t) 2 μ) (hG : MemLp (fun ω => g (Z ω)) 2 μ)
    (hGm : StronglyMeasurable[𝓕] fun ω => g (Z ω))
    (hL : MemLp (fun ω => Lop g' g'' m s (Z ω)) 2 μ)
    (hM : ∀ t, μ[f t | 𝓗] =ᵐ[μ] fun ω => pred g m s t (Z ω)) :
    Tendsto (fun t => gain μ 𝓕 𝓗 (f t) / t ^ 2) (𝓝[>] 0)
      (𝓝 (∫ ω, (Var[fun ω => Lop g' g'' m s (Z ω); μ | 𝓕]) ω ∂μ)) := by
  refine gain_div_sq_tendsto (E := fun t ω =>
    (pred g m s t (Z ω) - g (Z ω)) / t - Lop g' g'' m s (Z ω)) hFH hH hf hG hGm hL ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
    filter_upwards [hM t] with ω hω
    rw [hω]; field_simp; ring
  · have h := expand_L2 (m := m) (s := s) h1 h2 hc hC hg m v
    have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
    have cg' : Continuous g' := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
    refine h.congr fun t => ?_
    rw [← law, integral_map hZ.aemeasurable]
    have mp : StronglyMeasurable (pred g m s t) := by
      have c : Continuous fun p : ℝ × ℝ => g (p.1 + del m s t p.1 p.2) := by
        unfold del; fun_prop
      exact c.stronglyMeasurable.integral_prod_right'
    have mL : Continuous (Lop g' g'' m s) := by unfold Lop; fun_prop
    exact ((((mp.sub cg.stronglyMeasurable).div stronglyMeasurable_const).sub
      mL.stronglyMeasurable).pow 2).aestronglyMeasurable

end Gain

end Quantify
