/-
Close to a measured point: both parts of the theorem from the Gaussian process, and the limits
in powers of the distance `ε` for the squared-exponential kernel.

`Z = h(x₁)`; `Y θ` is `h(x)` at a query point whose correlation with `h(x₁)` is `θ`.
-/
import Leanproj.GateGen
import Leanproj.QuantifyNear
import Leanproj.QuantifyVar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

namespace SizeGP

open Herm Quantify

local notation "γ" => gaussianReal 0 1

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A GP with constant mean `m` and variance `s²`, observed at one point, queried at points with
correlation `θ ∈ (0,1)` to it. -/
structure Near (μ : Measure Ω) (Z : Ω → ℝ) (Y : ℝ → Ω → ℝ) (m s : ℝ) : Prop where
  mZ : Measurable Z
  mY : ∀ θ, Measurable (Y θ)
  s_pos : 0 < s
  meanZ : μ[Z] = m
  varZ : Var[Z; μ] = s ^ 2
  gauss : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, HasGaussianLaw (fun ω => (Z ω, Y θ ω)) μ
  meanY : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, μ[Y θ] = m
  varY : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, Var[Y θ; μ] = s ^ 2
  cov : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, cov[Z, Y θ; μ] = θ * s ^ 2

variable {Z : Ω → ℝ} {Y : ℝ → Ω → ℝ} {m s : ℝ}

/-- One design point, one component. -/
abbrev HZ (Z : Ω → ℝ) : Unit → Fin 1 → Ω → ℝ := fun _ _ => Z

lemma Near.model (N : Near μ Z Y m s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Model μ (HZ Z) (fun _ => Y θ) := by
  refine ⟨fun _ _ => N.mZ, fun _ => N.mY θ, fun _ => ?_, iIndepFun.of_subsingleton, fun _ => ?_,
    fun _ => by rw [N.varY θ hθ]; exact pow_pos N.s_pos 2⟩
  · let L : ℝ × ℝ →L[ℝ] (Fin 1 → ℝ) × ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun p => (fun _ => p.1, p.2)
        map_add' := by intro a b; ext <;> simp
        map_smul' := by intro a b; ext <;> simp }
    exact (N.gauss θ hθ).map_fun L
  · rw [Matrix.det_fin_one, Matrix.of_apply, covariance_self N.mZ.aemeasurable, N.varZ]
    exact (pow_pos N.s_pos 2).ne'.isUnit

lemma Near.sdY (N : Near μ Z Y m s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    sd μ (fun _ : Unit => Y θ) () = s := by
  rw [sd, N.varY θ hθ, Real.sqrt_sq N.s_pos.le]

lemma Near.sdZ (N : Near μ Z Y m s) : sd μ (fun j : Unit => HZ Z j 0) () = s := by
  rw [sd]; change √(Var[Z; μ]) = s; rw [N.varZ, Real.sqrt_sq N.s_pos.le]

lemma Near.th_eq (N : Near μ Z Y m s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    th μ (HZ Z) (fun _ => Y θ) () = θ := by
  have := N.s_pos.ne'
  rw [th, N.sdZ, N.sdY hθ]; change cov[Z, Y θ; μ] / _ = _
  rw [N.cov θ hθ]; field_simp

lemma Near.R_eq (N : Near μ Z Y m s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    R μ (HZ Z) (fun _ => Y θ) () = θ := by
  have h := R_sq_one (N.model hθ) ()
  rw [N.th_eq hθ] at h
  exact (pow_left_inj₀ (R_nonneg (N.model hθ) ()) hθ.1.le two_ne_zero).1 h

lemma Near.w_eq (N : Near μ Z Y m s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    w μ (HZ Z) (fun _ => Y θ) () 0 = θ := by
  have := N.s_pos.ne'
  rw [w_one (N.model hθ)]; change cov[Z, Y θ; μ] / Var[Z; μ] = _
  rw [N.cov θ hθ, N.varZ]; field_simp

lemma sigH_HZ : sigH (HZ Z) = MeasurableSpace.comap Z inferInstance := by
  refine le_antisymm ?_ ?_
  · rintro U ⟨T, hT, rfl⟩
    exact ⟨(fun (x : ℝ) (_ : Unit) (_ : Fin 1) => x) ⁻¹' T,
      (measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_id) hT, rfl⟩
  · rintro U ⟨T, hT, rfl⟩
    exact ⟨(fun v : Unit → Fin 1 → ℝ => v () 0) ⁻¹' T, (by fun_prop :
      Measurable fun v : Unit → Fin 1 → ℝ => v () 0) hT, rfl⟩

lemma toUnit' (f : ℝ → ℝ) (hf : Measurable f) : ∫ z, f (z ()) ∂(G Unit) = ∫ x, f x ∂γ := by
  have h := measurePreserving_eval (fun _ : Unit => γ) ()
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

/-- **GP conditioning at one point**: `E[g(h(x)) | h(x₁)] = E g(Z + δ)` with
`δ = t(m-Z) + s√(t(2-t)) N`, `t = 1-θ`. -/
lemma Near.condExp (N : Near μ Z Y m s) {g : ℝ → ℝ} (hg : Measurable g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hf : Integrable (fun ω => g (Y θ ω)) μ) :
    μ[fun ω => g (Y θ ω) | MeasurableSpace.comap Z inferInstance]
      =ᵐ[μ] fun ω => pred g m s (1 - θ) (Z ω) := by
  have M := N.model hθ
  have h := condExp_eq M (g := fun y => g (y ())) (by fun_prop) hf
  rw [sigH_HZ] at h
  refine h.trans (ae_of_all _ fun ω => ?_)
  simp only [psi, pred]
  rw [toUnit' (fun x => g (μ[Y θ] + D μ (HZ Z) (fun _ => Y θ) () ω
    + sd μ (fun _ => Y θ) () * cs (R μ (HZ Z) (fun _ => Y θ) ()) * x)) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  congr 1
  have hD : D μ (HZ Z) (fun _ => Y θ) () ω = θ * (Z ω - m) := by
    rw [D, Fin.sum_univ_one, N.w_eq hθ]; change θ * (Z ω - μ[Z]) = _; rw [N.meanZ]
  rw [hD, N.meanY θ hθ, N.sdY hθ, N.R_eq hθ, del, cs,
    show (1 - θ) * (2 - (1 - θ)) = 1 - θ ^ 2 by ring]
  ring

/-! ## Polynomial growth -/

lemma memLp_growth {a : ℝ} {v : ℝ≥0} (N : ℕ) :
    MemLp (fun x : ℝ => (1 + |x|) ^ N) 2 (gaussianReal a v) := by
  have h : MemLp (fun x : ℝ => 1 + |x|) (2 * N + 1 : ℕ) (gaussianReal a v) :=
    (memLp_const 1).add (memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)).abs
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h2 : MemLp (fun x : ℝ => 1 + |x|) (2 * N : ℕ) (gaussianReal a v) :=
    h.mono_exponent (by exact_mod_cast Nat.le_succ _)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have := h2.integrable_norm_pow (by omega)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm]

lemma growth_g {g g' g'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x)
    (h2 : ∀ x, HasDerivAt g' (g'' x) x) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k) :
    (∀ x, |g x| ≤ (|g 0| + |g' 0| + C) * (1 + |x|) ^ (k + 2)) ∧
    ∀ x, |g' x| ≤ (|g' 0| + C) * (1 + |x|) ^ (k + 1) := by
  have mono : ∀ (c x : ℝ), 0 ≤ c → c ≤ 1 → (1 + |c * x|) ^ k ≤ (1 + |x|) ^ k := by
    intro c x h0 h1
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg x]
  constructor
  · intro x
    obtain ⟨c, hc, e⟩ := taylor_two h1 h2 0 x
    simp only [zero_add] at e
    have hx := abs_nonneg x
    have hp : (1 : ℝ) ≤ (1 + |x|) ^ k := one_le_pow₀ (by linarith)
    have b := (hg (c * x)).trans (mul_le_mul_of_nonneg_left (mono c x hc.1.le hc.2.le) hC)
    have e2 : g x = g 0 + g' 0 * x + g'' (c * x) / 2 * x ^ 2 := by linarith
    have t1 : |g x| ≤ |g 0| + |g' 0| * |x| + C * (1 + |x|) ^ k / 2 * |x| ^ 2 := by
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
      · rw [abs_mul]
      · rw [abs_mul, abs_div, abs_pow, abs_two]; gcongr
    have q1 : (1 : ℝ) ≤ (1 + |x|) ^ (k + 2) := one_le_pow₀ (by linarith)
    have q2 : |x| ≤ (1 + |x|) ^ (k + 2) := by rw [pow_add]; nlinarith
    have q3 : (1 + |x|) ^ k / 2 * |x| ^ 2 ≤ (1 + |x|) ^ (k + 2) := by rw [pow_add]; nlinarith
    calc |g x| ≤ |g 0| * 1 + |g' 0| * |x| + C * ((1 + |x|) ^ k / 2 * |x| ^ 2) := by
          rw [mul_one]; convert t1 using 2; ring
      _ ≤ |g 0| * (1 + |x|) ^ (k + 2) + |g' 0| * (1 + |x|) ^ (k + 2)
          + C * (1 + |x|) ^ (k + 2) := by gcongr
      _ = _ := by ring
  · intro x
    have b : ∀ y ∈ Set.uIcc 0 x, ‖g'' y‖ ≤ C * (1 + |x|) ^ k := by
      intro y hy
      refine (hg y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC)
      have := Set.abs_sub_left_of_mem_uIcc hy
      simp only [sub_zero] at this; linarith
    have h := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (h2 y).hasDerivWithinAt) b Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
    have hx := abs_nonneg x
    have hp : (1 : ℝ) ≤ (1 + |x|) ^ (k + 1) := one_le_pow₀ (by linarith)
    have q : (1 + |x|) ^ k * |x| ≤ (1 + |x|) ^ (k + 1) := by
      rw [pow_succ]; gcongr; linarith
    calc |g' x| = |g' 0 + (g' x - g' 0)| := by ring_nf
      _ ≤ |g' 0| + |g' x - g' 0| := abs_add_le _ _
      _ ≤ |g' 0| * 1 + C * ((1 + |x|) ^ k * |x|) := by rw [mul_one]; linarith
      _ ≤ |g' 0| * (1 + |x|) ^ (k + 1) + C * (1 + |x|) ^ (k + 1) := by gcongr
      _ = _ := by ring

lemma memLp_of_growth {X : Ω → ℝ} {a : ℝ} {v : ℝ≥0} (hX : Measurable X)
    (law : μ.map X = gaussianReal a v) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} {k : ℕ}
    (h : ∀ x, |f x| ≤ C * (1 + |x|) ^ k) : MemLp (fun ω => f (X ω)) 2 μ := by
  have h1 : MemLp f 2 (gaussianReal a v) :=
    ((memLp_growth k).const_mul C).mono hf.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact (h x).trans (le_abs_self _))
  rw [← law] at h1
  exact (memLp_map_measure_iff hf.aestronglyMeasurable hX.aemeasurable).1 h1

lemma Near.lawZ (N : Near μ Z Y m s) : μ.map Z = gaussianReal m (s ^ 2).toNNReal := by
  have h : HasGaussianLaw Z μ := (N.gauss (1 / 2) (by norm_num)).fst
  rw [h.map_eq_gaussianReal, N.meanZ, N.varZ]

lemma Near.lawY (N : Near μ Z Y m s) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    μ.map (Y θ) = gaussianReal m (s ^ 2).toNNReal := by
  have h : HasGaussianLaw (Y θ) μ := (N.gauss θ hθ).snd
  rw [h.map_eq_gaussianReal, N.meanY θ hθ, N.varY θ hθ]

lemma one_sub_tendsto : Tendsto (fun θ : ℝ => 1 - θ) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous fun θ : ℝ => 1 - θ := by fun_prop
    have := (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with θ h
    have h : θ < 1 := h
    exact sub_pos.2 h

lemma ev_Ioo : ∀ᶠ θ : ℝ in 𝓝[<] 1, θ ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT one_pos

/-- The score at the measured point. -/
abbrev sigG (Z : Ω → ℝ) (g : ℝ → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => g (Z ω)) inferInstance

lemma sigG_le {g : ℝ → ℝ} (hg : Measurable g) :
    sigG Z g ≤ MeasurableSpace.comap Z inferInstance := by
  rintro U ⟨T, hT, rfl⟩; exact ⟨g ⁻¹' T, hg hT, rfl⟩

/-- **Theorem (close to a measured point), part (a), the gain, from the GP.** -/
theorem near_smooth (N : Near μ Z Y m s) {g g' g'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x)
    (h2 : ∀ x, HasDerivAt g' (g'' x) x) (hc : Continuous g'') {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k) :
    Tendsto (fun θ => gain μ (sigG Z g) (MeasurableSpace.comap Z inferInstance)
        (fun ω => g (Y θ ω)) / (1 - θ) ^ 2) (𝓝[<] 1)
      (𝓝 (∫ ω, (Var[fun ω => Lop g' g'' m s (Z ω); μ | sigG Z g]) ω ∂μ)) := by
  classical
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  obtain ⟨b0, b1⟩ := growth_g h1 h2 hC hg
  have mZ2 : MemLp (fun ω => g (Z ω)) 2 μ := memLp_of_growth N.mZ N.lawZ cg.measurable b0
  have mL : MemLp (fun ω => Lop g' g'' m s (Z ω)) 2 μ := by
    refine memLp_of_growth N.mZ N.lawZ (by unfold Lop; fun_prop)
      (C := s ^ 2 * C + (1 + |m|) * (|g' 0| + C)) (k := k + 2) fun x => ?_
    have hx := abs_nonneg x
    have p1 : (1 : ℝ) ≤ (1 + |x|) := by linarith
    have q1 : (1 + |x|) ^ k ≤ (1 + |x|) ^ (k + 2) := pow_le_pow_right₀ p1 (by omega)
    have q2 : |m - x| ≤ (1 + |m|) * (1 + |x|) := by
      have := abs_sub m x; nlinarith [abs_nonneg m]
    rw [Lop]
    calc _ ≤ s ^ 2 * |g'' x| + |m - x| * |g' x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
      _ ≤ s ^ 2 * (C * (1 + |x|) ^ (k + 2))
          + ((1 + |m|) * (1 + |x|)) * ((|g' 0| + C) * (1 + |x|) ^ (k + 1)) := by
          gcongr
          · exact (hg x).trans (by gcongr)
          · exact b1 x
      _ = _ := by ring
  have hle : MeasurableSpace.comap Z inferInstance ≤ m₀ := N.mZ.comap_le
  -- the family in `t = 1 - θ`, cut off outside `(0,1)`
  let f : ℝ → Ω → ℝ := fun t => if 1 - t ∈ Set.Ioo (0 : ℝ) 1 then fun ω => g (Y (1 - t) ω) else 0
  have hf : ∀ t, MemLp (f t) 2 μ := by
    intro t
    by_cases ht : 1 - t ∈ Set.Ioo (0 : ℝ) 1
    · simp only [f, ite_eq_left ht]
      exact memLp_of_growth (N.mY _) (N.lawY ht) cg.measurable b0
    · simp only [f, ite_eq_right ht]; exact MemLp.zero
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 - t ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsG : StronglyMeasurable[sigG Z g] fun ω => g (Z ω) :=
    (comap_measurable (fun ω => g (Z ω))).stronglyMeasurable
  have key := gain_div_sq_tendsto (E := fun t ω =>
    (pred g m s t (Z ω) - g (Z ω)) / t - Lop g' g'' m s (Z ω)) (sigG_le cg.measurable) hle hf
    mZ2 hsG mL ?_ ?_
  · refine (key.comp one_sub_tendsto).congr' ?_
    filter_upwards [ev_Ioo] with θ hθ
    simp only [Function.comp, f, sub_sub_cancel, ite_eq_left hθ]
  · filter_upwards [ht1, self_mem_nhdsWithin] with t ht h0
    have h0 : t ≠ 0 := (Set.mem_Ioi.1 h0).ne'
    have hft := hf t
    simp only [f, ite_eq_left ht] at hft ⊢
    filter_upwards [N.condExp cg.measurable ht (hft.integrable one_le_two)] with ω hω
    rw [hω, sub_sub_cancel]; field_simp; ring
  · have h := expand_L2 (m := m) (s := s) h1 h2 hc hC hg m (s ^ 2).toNNReal
    refine h.congr fun t => ?_
    rw [← N.lawZ, integral_map N.mZ.aemeasurable]
    have mp : StronglyMeasurable (pred g m s t) := by
      have c : Continuous fun p : ℝ × ℝ => g (p.1 + del m s t p.1 p.2) := by
        unfold del; fun_prop
      exact c.stronglyMeasurable.integral_prod_right'
    have mL : Continuous (Lop g' g'' m s) := by unfold Lop; fun_prop
    exact ((((mp.sub cg.stronglyMeasurable).div stronglyMeasurable_const).sub
      mL.stronglyMeasurable).pow 2).aestronglyMeasurable

/-- **Part (a), Composite's remaining variance**, from the GP. -/
theorem near_remaining (N : Near μ Z Y m s) {g g' g'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x)
    (h2 : ∀ x, HasDerivAt g' (g'' x) x) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hg : ∀ x, |g'' x| ≤ C * (1 + |x|) ^ k) :
    Tendsto (fun θ => (∫ ω, (Var[fun ω => g (Y θ ω); μ | MeasurableSpace.comap Z inferInstance]) ω
        ∂μ) / (1 - θ)) (𝓝[<] 1) (𝓝 (2 * s ^ 2 * ∫ ω, g' (Z ω) ^ 2 ∂μ)) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  obtain ⟨b0, b1⟩ := growth_g h1 h2 hC hg
  have hle : MeasurableSpace.comap Z inferInstance ≤ m₀ := N.mZ.comap_le
  have key := (remaining_variance (m := m) (s := s) h1 cg' (by positivity) b1 m
    (s ^ 2).toNNReal).comp one_sub_tendsto
  have e : ∫ z, 2 * s ^ 2 * g' z ^ 2 ∂(gaussianReal m (s ^ 2).toNNReal)
      = 2 * s ^ 2 * ∫ ω, g' (Z ω) ^ 2 ∂μ := by
    rw [integral_const_mul, ← N.lawZ, integral_map N.mZ.aemeasurable (by fun_prop)]
  rw [e] at key
  refine key.congr' ?_
  filter_upwards [ev_Ioo] with θ hθ
  simp only [Function.comp]
  congr 1
  have hf : MemLp (fun ω => g (Y θ ω)) 2 μ := memLp_of_growth (N.mY _) (N.lawY hθ) cg.measurable b0
  have cY := N.condExp cg.measurable hθ (hf.integrable one_le_two)
  have cY2 := N.condExp (g := fun x => g x ^ 2) (by fun_prop) hθ hf.integrable_sq
  have cont : ∀ z, Continuous fun n => g (z + del m s (1 - θ) z n) := fun z => by
    unfold del; fun_prop
  have c : Continuous fun p : ℝ × ℝ => g (p.1 + del m s (1 - θ) p.1 p.2) := by
    unfold del; fun_prop
  -- finite second moments of the slices
  have hslice : ∀ z, MemLp (fun n => g (z + del m s (1 - θ) z n)) 2 γ := by
    intro z
    refine ((memLp_growth (a := 0) (v := 1) (k + 2)).const_mul ((|g 0| + |g' 0| + C)
      * (1 + |z| + |(1 - θ) * (m - z)| + |s * √((1 - θ) * (2 - (1 - θ)))|) ^ (k + 2))).mono
      (cont z).aestronglyMeasurable (ae_of_all _ fun n => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine ((b0 _).trans ?_).trans (le_abs_self _)
    rw [mul_assoc, ← mul_pow]
    have hn := abs_nonneg n
    have t : |z + del m s (1 - θ) z n|
        ≤ |z| + (|(1 - θ) * (m - z)| + |s * √((1 - θ) * (2 - (1 - θ)))| * |n|) := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [del, ← abs_mul]; exact abs_add_le _ _
    gcongr
    nlinarith [abs_nonneg z, abs_nonneg ((1 - θ) * (m - z)),
      abs_nonneg (s * √((1 - θ) * (2 - (1 - θ))))]
  have hvar : ∀ z, Var[fun n => g (z + del m s (1 - θ) z n); γ]
      = pred (fun x => g x ^ 2) m s (1 - θ) z - pred g m s (1 - θ) z ^ 2 := by
    intro z; rw [variance_eq_sub (hslice z)]; rfl
  simp_rw [hvar]
  have a1 : StronglyMeasurable (pred (fun x => g x ^ 2) m s (1 - θ)) :=
    (c.pow 2).stronglyMeasurable.integral_prod_right' (ν := γ)
  have a2 : StronglyMeasurable (pred g m s (1 - θ)) :=
    c.stronglyMeasurable.integral_prod_right' (ν := γ)
  have h3 := integral_map (μ := μ) N.mZ.aemeasurable
    (f := fun z => pred (fun x => g x ^ 2) m s (1 - θ) z - pred g m s (1 - θ) z ^ 2)
    (a1.sub (a2.pow 2)).aestronglyMeasurable
  rw [← N.lawZ, h3]
  refine integral_congr_ae ?_
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hle hf, cY, cY2] with ω a b d
  rw [a, Pi.sub_apply, Pi.pow_apply, b]
  exact congrArg (· - _) d.symm

/-- **Part (b)**, the gate, from the GP: any threshold `a`, mean `m`, scale `s`; here
`c = (a-m)/s = Φ⁻¹(p)`. -/
theorem near_gate (N : Near μ Z Y m s) (a : ℝ) :
    Tendsto (fun θ => gain μ (MeasurableSpace.comap (fun ω => Z ω ≤ a) ⊤)
        (MeasurableSpace.comap Z inferInstance)
        (fun ω => (Set.Iic a).indicator (1 : ℝ → ℝ) (Y θ ω)) / √(1 - θ)) (𝓝[<] 1)
      (𝓝 ((2 - √2) * (phi ((a - m) / s) / √Real.pi))) := by
  set c := (a - m) / s
  have hB : Tendsto (fun r => (pp c - Phi2 c c r) / √(1 - r)) (𝓝[<] 1)
      (𝓝 (phi c / √Real.pi)) := by
    refine (q_tendsto c).congr' ?_
    filter_upwards [ev_Ioo] with r hr
    rw [Phi2_self c hr.1.le hr.2.le]; ring
  refine (gate_limit (pp_pos c).ne' (pp_lt_one c).ne hB).congr' ?_
  filter_upwards [ev_Ioo] with θ hθ
  congr 1
  have M := N.model hθ
  have h := gate_formula M (fun _ => a)
  have z1 : zz μ (fun _ : Unit => Y θ) (fun _ => a) () = c := by
    rw [zz, N.sdY hθ, N.meanY θ hθ]
  have z2 : zz μ (fun j : Unit => HZ Z j 0) (fun _ => a) () = c := by
    rw [zz, N.sdZ]; change (a - μ[Z]) / s = c; rw [N.meanZ]
  simp only [Finset.univ_unique, Finset.prod_singleton, PUnit.default_eq_unit, z1, z2,
    N.th_eq hθ] at h
  rw [sigH_HZ] at h
  have e1 : (fun ω => gate (fun _ : Unit => a) fun _ => Y θ ω)
      = fun ω => (Set.Iic a).indicator (1 : ℝ → ℝ) (Y θ ω) := by
    ext ω; rw [gate_prod]; simp
  have e2 : sigBit (HZ Z) (fun _ => a) = MeasurableSpace.comap (fun ω => Z ω ≤ a) ⊤ := by
    have h0 : (fun ω => ω ∈ {ω | ∀ j : Unit, HZ Z j 0 ω ≤ (fun _ => a) j}) = fun ω => Z ω ≤ a := by
      ext ω; exact ⟨fun h => h (), fun h _ => h⟩
    exact congrArg (MeasurableSpace.comap · ⊤) h0
  rw [e1, e2] at h
  rw [h]; ring

/-! ## Powers of the distance, squared-exponential kernel -/

/-- Correlation of the squared-exponential kernel at distance `ε`. -/
noncomputable def se (lam ε : ℝ) : ℝ := Real.exp (-ε ^ 2 / (2 * lam ^ 2))

lemma se_ratio {lam : ℝ} (hl : 0 < lam) :
    Tendsto (fun ε => (1 - se lam ε) / ε ^ 2) (𝓝[>] 0) (𝓝 (1 / (2 * lam ^ 2))) := by
  have hd : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u / (2 * lam ^ 2))) (1 / (2 * lam ^ 2)) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => -u / (2 * lam ^ 2)) (-1 / (2 * lam ^ 2)) 0 :=
      (hasDerivAt_neg 0).div_const _
    have := (h1.exp).const_sub 1
    convert this using 1; simp; ring
  have ht := hd.tendsto_slope_zero_right
  have hs : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_pow (M := ℝ) 2).tendsto 0
      rw [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε h; exact pow_pos (Set.mem_Ioi.1 h) 2
  refine (ht.comp hs).congr fun ε => ?_
  simp [se, Function.comp, div_eq_inv_mul]

lemma se_tendsto {lam : ℝ} (hl : 0 < lam) : Tendsto (se lam) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous (se lam) := by unfold se; fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [se] using this
  · filter_upwards [self_mem_nhdsWithin] with ε h
    have h : 0 < ε := h
    refine Real.exp_lt_one_iff.2 ?_
    rw [neg_div]; exact neg_neg_of_pos (by positivity)

/-- `L(θ)/(1-θ)² → ℓ` becomes `L/ε⁴ → ℓ/(4λ⁴)`: the smooth gain is `O(ε⁴)`. -/
theorem to_eps_four {lam : ℝ} (hl : 0 < lam) {A : ℝ → ℝ} {ℓ : ℝ}
    (h : Tendsto (fun θ => A θ / (1 - θ) ^ 2) (𝓝[<] 1) (𝓝 ℓ)) :
    Tendsto (fun ε => A (se lam ε) / ε ^ 4) (𝓝[>] 0) (𝓝 (ℓ / (4 * lam ^ 4))) := by
  have := (h.comp (se_tendsto hl)).mul ((se_ratio hl).pow 2)
  rw [show ℓ * (1 / (2 * lam ^ 2)) ^ 2 = ℓ / (4 * lam ^ 4) by field_simp; ring] at this
  refine this.congr' ?_
  filter_upwards [(se_tendsto hl).eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with ε h1 h0
  have h1 : 1 - se lam ε ≠ 0 := (sub_pos.2 (Set.mem_Iio.1 h1)).ne'
  have h0 : ε ≠ 0 := (Set.mem_Ioi.1 h0).ne'
  simp only [Function.comp]; field_simp

/-- The remaining variance is of order `ε²`. -/
theorem to_eps_two {lam : ℝ} (hl : 0 < lam) {A : ℝ → ℝ} {ℓ : ℝ}
    (h : Tendsto (fun θ => A θ / (1 - θ)) (𝓝[<] 1) (𝓝 ℓ)) :
    Tendsto (fun ε => A (se lam ε) / ε ^ 2) (𝓝[>] 0) (𝓝 (ℓ / (2 * lam ^ 2))) := by
  have := (h.comp (se_tendsto hl)).mul (se_ratio hl)
  rw [mul_one_div] at this
  refine this.congr' ?_
  filter_upwards [(se_tendsto hl).eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with ε h1 h0
  have h1 : 1 - se lam ε ≠ 0 := (sub_pos.2 (Set.mem_Iio.1 h1)).ne'
  have h0 : ε ≠ 0 := (Set.mem_Ioi.1 h0).ne'
  simp only [Function.comp]; field_simp

/-- A gate's gain is of order `ε`. -/
theorem to_eps_one {lam : ℝ} (hl : 0 < lam) {A : ℝ → ℝ} {ℓ : ℝ}
    (h : Tendsto (fun θ => A θ / √(1 - θ)) (𝓝[<] 1) (𝓝 ℓ)) :
    Tendsto (fun ε => A (se lam ε) / ε) (𝓝[>] 0) (𝓝 (ℓ / (√2 * lam))) := by
  have := (h.comp (se_tendsto hl)).mul (se_ratio hl).sqrt
  rw [show ℓ * √(1 / (2 * lam ^ 2)) = ℓ / (√2 * lam) by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hl.le, mul_one_div]] at this
  refine this.congr' ?_
  filter_upwards [(se_tendsto hl).eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with ε h1 h0
  have h1 : 0 < 1 - se lam ε := sub_pos.2 (Set.mem_Iio.1 h1)
  have h2 := (Real.sqrt_pos.2 h1).ne'
  have h0 : 0 < ε := h0
  simp only [Function.comp]
  rw [Real.sqrt_div h1.le, Real.sqrt_sq h0.le]
  field_simp

end SizeGP

#print axioms SizeGP.near_smooth
#print axioms SizeGP.near_remaining
#print axioms SizeGP.near_gate
#print axioms SizeGP.to_eps_four
#print axioms SizeGP.to_eps_one
