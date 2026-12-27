/-
Composite's remaining variance close to a measured point, for a smooth rule:
`E Var(f(x) | h(x₁)) / t → 2 s² E g'(h(x₁))²`, by the mean value argument of
`note/near_data_onepage.tex`, Part (a), Step 3.
-/
import Leanproj.QuantifyNear

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Quantify

lemma mean_value {g g' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x) (z d : ℝ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, g (z + d) - g z = g' (z + θ * d) * d := by
  have a : ∀ u : ℝ, HasDerivAt (fun u : ℝ => z + u * d) d u := fun u => by
    simpa using ((hasDerivAt_id u).mul_const d).const_add z
  have q : ∀ u : ℝ, HasDerivAt (fun u : ℝ => g (z + u * d)) (g' (z + u * d) * d) u := fun u =>
    HasDerivAt.comp u (h1 (z + u * d)) (a u)
  obtain ⟨θ, hθ, e⟩ := exists_hasDerivAt_eq_slope _ _ (zero_lt_one' ℝ)
    (fun x _ => (q x).continuousAt.continuousWithinAt) (fun x _ => q x)
  refine ⟨θ, hθ, ?_⟩
  simp only [one_mul, zero_mul, add_zero, sub_zero, div_one] at e
  exact e.symm

section

variable (g : ℝ → ℝ) (m s : ℝ)

/-- `(g(z+δ) - g(z))/√t`. -/
noncomputable def inc (t z n : ℝ) : ℝ := (g (z + del m s t z n) - g z) / √t

variable {g m s} {g' : ℝ → ℝ}

lemma inc_eq {t : ℝ} (h0 : 0 < t) {z n θ : ℝ}
    (e : g (z + del m s t z n) - g z = g' (z + θ * del m s t z n) * del m s t z n) :
    inc g m s t z n = g' (z + θ * del m s t z n) * (√t * (m - z) + s * √(2 - t) * n) := by
  have : √t ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  rw [inc, e]
  nth_rewrite 2 [del_eq h0.le]
  field_simp

lemma inc_bound (h1 : ∀ x, HasDerivAt g (g' x) x) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hg : ∀ x, |g' x| ≤ C * (1 + |x|) ^ k) {t : ℝ} (h0 : 0 < t) (ht : t ≤ 1) (z n : ℝ) :
    |inc g m s t z n| ≤ C * env m s z n ^ (k + 1) := by
  obtain ⟨θ, hθ, e⟩ := mean_value h1 z (del m s t z n)
  have hE := core_le_env (m := m) (s := s) z n
  have b1 : 1 + |z + θ * del m s t z n| ≤ env m s z n := by
    have h3 : |θ * del m s t z n| ≤ |del m s t z n| := by
      rw [abs_mul, abs_of_pos hθ.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hθ.2.le
    linarith [abs_add_le z (θ * del m s t z n), abs_del_le (m := m) (s := s) h0.le ht z n]
  have b2 : |√t * (m - z) + s * √(2 - t) * n| ≤ env m s z n := by
    linarith [core_le (m := m) (s := s) h0.le ht z n, abs_nonneg z]
  have hE0 : 0 ≤ env m s z n := by unfold env; positivity
  rw [inc_eq h0 e, abs_mul, pow_succ, ← mul_assoc]
  exact mul_le_mul ((hg _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) b1 k) hC)) b2 (abs_nonneg _) (by positivity)

lemma inc_tendsto (h1 : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') (z n : ℝ) :
    Tendsto (fun t => inc g m s t z n) (𝓝[>] 0) (𝓝 (g' z * (s * √2 * n))) := by
  choose θ hθ e using fun t => mean_value h1 z (del m s t z n)
  have hd : Tendsto (fun t => del m s t z n) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun t => del m s t z n := by unfold del; fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [del] using this
  have hd' : Tendsto (fun t => θ t * del m s t z n) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (by simpa using hd.norm)
    rw [norm_mul, Real.norm_of_nonneg (hθ t).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ t).2.le
  have a1 : Tendsto (fun t => g' (z + θ t * del m s t z n)) (𝓝[>] 0) (𝓝 (g' z)) := by
    have := (hc.tendsto (z + 0)).comp (hd'.const_add z)
    rw [add_zero] at this
    exact this
  have a2 : Tendsto (fun t : ℝ => √t * (m - z) + s * √(2 - t) * n) (𝓝[>] 0)
      (𝓝 (s * √2 * n)) := by
    have c : Continuous fun t : ℝ => √t * (m - z) + s * √(2 - t) * n := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine (a1.mul a2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (inc_eq ht (e t)).symm

/-- **Step 3**: average remaining variance over `h(x₁) ~ N(a, v)`. -/
theorem remaining_variance (h1 : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ x, |g' x| ≤ C * (1 + |x|) ^ k) (a : ℝ) (v : ℝ≥0) :
    Tendsto (fun t => (∫ z, Var[fun n => g (z + del m s t z n); gaussianReal 0 1]
      ∂(gaussianReal a v)) / t) (𝓝[>] 0)
      (𝓝 (∫ z, 2 * s ^ 2 * g' z ^ 2 ∂(gaussianReal a v))) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  have ci : ∀ t, Continuous fun p : ℝ × ℝ => inc g m s t p.1 p.2 := fun t => by
    unfold inc del; fun_prop
  have cz : ∀ t z, Continuous fun n => inc g m s t z n := fun t z => by
    unfold inc del; fun_prop
  have sqb : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z n,
      ‖inc g m s t z n ^ 2‖ ≤ C ^ 2 * env m s z n ^ (2 * (k + 1)) := by
    intro t h0 ht z n
    rw [Real.norm_eq_abs, abs_pow, mul_comm 2, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (inc_bound h1 hC hg h0 ht z n) 2
  have ibd : ∀ z, Integrable (fun n => C ^ 2 * env m s z n ^ (2 * (k + 1))) (gaussianReal 0 1) :=
    fun z => (integrable_env_pow z _).const_mul _
  have mem : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z,
      MemLp (fun n => inc g m s t z n) 2 (gaussianReal 0 1) := by
    intro t h0 ht z
    rw [memLp_two_iff_integrable_sq (cz t z).aestronglyMeasurable]
    exact (ibd z).mono' ((cz t z).pow 2).aestronglyMeasurable (ae_of_all _ (sqb h0 ht z))
  -- variance of the increment
  have ev : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z,
      Var[fun n => g (z + del m s t z n); gaussianReal 0 1] / t
        = ∫ n, inc g m s t z n ^ 2 ∂(gaussianReal 0 1)
          - (∫ n, inc g m s t z n ∂(gaussianReal 0 1)) ^ 2 := by
    intro t h0 ht z
    have hs : √t ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have e1 : (fun n => g (z + del m s t z n)) = fun n => √t * inc g m s t z n + g z := by
      ext n; rw [inc]; field_simp; ring
    have e2 := variance_eq_sub (mem h0 ht z)
    rw [e1, variance_add_const
      ((cz t z).const_mul _ |>.aestronglyMeasurable), variance_const_mul, Real.sq_sqrt h0.le,
      mul_div_cancel_left₀ _ h0.ne', e2]
    rfl
  have lim : ∀ z, Tendsto (fun t => Var[fun n => g (z + del m s t z n); gaussianReal 0 1] / t)
      (𝓝[>] 0) (𝓝 (2 * s ^ 2 * g' z ^ 2)) := by
    intro z
    have l1 : Tendsto (fun t => ∫ n, inc g m s t z n ^ 2 ∂(gaussianReal 0 1)) (𝓝[>] 0)
        (𝓝 (∫ n, (g' z * (s * √2 * n)) ^ 2 ∂(gaussianReal 0 1))) :=
      tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun t => ((cz t z).pow 2).aestronglyMeasurable)
        (by filter_upwards [hev] with t ht using ae_of_all _ (sqb ht.1 ht.2 z)) (ibd z)
        (ae_of_all _ fun n => (inc_tendsto h1 hc z n).pow 2)
    have l2 : Tendsto (fun t => ∫ n, inc g m s t z n ∂(gaussianReal 0 1)) (𝓝[>] 0)
        (𝓝 (∫ n, g' z * (s * √2 * n) ∂(gaussianReal 0 1))) :=
      tendsto_integral_filter_of_dominated_convergence (fun n => C * env m s z n ^ (k + 1))
        (Eventually.of_forall fun t => (cz t z).aestronglyMeasurable)
        (by filter_upwards [hev] with t ht using ae_of_all _ (inc_bound h1 hC hg ht.1 ht.2 z))
        ((integrable_env_pow z _).const_mul _) (ae_of_all _ fun n => inc_tendsto h1 hc z n)
    have i1 : ∫ n, (g' z * (s * √2 * n)) ^ 2 ∂(gaussianReal 0 1) = 2 * s ^ 2 * g' z ^ 2 := by
      have : ∀ n : ℝ, (g' z * (s * √2 * n)) ^ 2 = (2 * s ^ 2 * g' z ^ 2) * n ^ 2 := by
        intro n
        have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        linear_combination (g' z ^ 2 * s ^ 2 * n ^ 2) * h2
      simp_rw [this]
      rw [integral_const_mul, second_moment]; simp
    have i2 : ∫ n, g' z * (s * √2 * n) ∂(gaussianReal 0 1) = 0 := by
      rw [integral_const_mul, integral_const_mul, integral_id_gaussianReal]; simp
    rw [i1] at l1; rw [i2] at l2
    have l := l1.sub (l2.pow 2)
    rw [zero_pow two_ne_zero, sub_zero] at l
    refine l.congr' ?_
    filter_upwards [hev] with t ht
    exact (ev ht.1 ht.2 z).symm
  set K : ℝ := ∫ n, (1 + 2 * |s| * |n|) ^ (2 * (k + 1)) ∂(gaussianReal 0 1) with hK
  have bd : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z,
      ‖Var[fun n => g (z + del m s t z n); gaussianReal 0 1] / t‖
        ≤ C ^ 2 * K * (1 + |m| + 2 * |z|) ^ (2 * (k + 1)) := by
    intro t h0 ht z
    rw [Real.norm_of_nonneg (div_nonneg (variance_nonneg _ _) h0.le), ev h0 ht z]
    calc _ ≤ ∫ n, inc g m s t z n ^ 2 ∂(gaussianReal 0 1) := sub_le_self _ (sq_nonneg _)
      _ ≤ ∫ n, C ^ 2 * env m s z n ^ (2 * (k + 1)) ∂(gaussianReal 0 1) :=
          integral_mono (mem h0 ht z).integrable_sq (ibd z)
            fun n => (le_abs_self _).trans (sqb h0 ht z n)
      _ = _ := by
          simp only [env, mul_pow]
          rw [integral_const_mul, integral_const_mul, hK]; ring
  simp_rw [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_
    (by filter_upwards [hev] with t ht using ae_of_all _ (bd ht.1 ht.2))
    ((integrable_poly a v (by positivity) zero_le_two _).const_mul _) (ae_of_all _ lim)
  filter_upwards [hev] with t ht
  have s1 : StronglyMeasurable fun z => ∫ n, inc g m s t z n ^ 2 ∂(gaussianReal 0 1) :=
    ((ci t).pow 2).stronglyMeasurable.integral_prod_right'
  have s2 : StronglyMeasurable fun z => ∫ n, inc g m s t z n ∂(gaussianReal 0 1) :=
    (ci t).stronglyMeasurable.integral_prod_right'
  simp_rw [ev ht.1 ht.2]
  exact (s1.sub (s2.pow 2)).aestronglyMeasurable

end

end Quantify
