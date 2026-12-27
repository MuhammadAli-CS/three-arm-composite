/-
Vector-valued intermediates, probabilistic part: Gaussian averaging in `ℝᵐ`, the Fubini step,
Theorem 1 from the factorization of the posterior, and the comparison with a fixed GP on `f`
(note/vector/vector_theory.tex, Theorem 1 and Theorem 5(b)).
The residual is written `R ζ` with `ζ` standard Gaussian and `R` invertible, so `V = R Rᵀ`.
-/
import Leanproj.Vector1

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace VectorH

variable {m : ℕ}

local notation "𝔼m" => EuclideanSpace ℝ (Fin m)

/-! ## Uniqueness of moment generating functions on a finite-dimensional space -/

section MGF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two finite measures with finite and equal exponential integrals are equal. -/
theorem ext_of_expIntegral {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ s : E, Integrable (fun z => Real.exp ⟪s, z⟫) μ)
    (_hν : ∀ s : E, Integrable (fun z => Real.exp ⟪s, z⟫) ν)
    (h : ∀ s : E, ∫ z, Real.exp ⟪s, z⟫ ∂μ = ∫ z, Real.exp ⟪s, z⟫ ∂ν) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun θ => ?_)
  set X : E → ℝ := fun z => ⟪θ, z⟫ with hX
  have hsm : ∀ (t : ℝ) (z : E), Real.exp (t * X z) = Real.exp ⟪t • θ, z⟫ := fun t z => by
    simp [hX, inner_smul_left]
  have hmgf : mgf X μ = mgf X ν := by
    funext t
    simp only [mgf, hsm]
    exact h _
  have hsetμ : integrableExpSet X μ = univ := by
    ext t; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true, hsm]; exact hμ _
  have h0 : μ = 0 ↔ ν = 0 := by
    have h1 := h 0
    simp only [inner_zero_left, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at h1
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, h1]
  have hC := eqOn_complexMGF_of_mgf' hmgf h0
  rw [hsetμ, interior_univ] at hC
  have h2 := hC (x := Complex.I) (by simp)
  simp only [complexMGF] at h2
  simp only [charFun_apply]
  convert h2 using 3 <;> · simp [hX, real_inner_comm, mul_comm]

end MGF

/-! ## The standard Gaussian on `ℝᵐ` and its shifts -/

/-- Standard Gaussian density up to the constant. -/
noncomputable def w0 (z : 𝔼m) : ℝ := Real.exp (-‖z‖ ^ 2 / 2)

lemma w0_pos (z : 𝔼m) : 0 < w0 z := Real.exp_pos _

lemma w0_shift (s z : 𝔼m) : w0 (z - s) = Real.exp (-‖s‖ ^ 2 / 2) * (Real.exp ⟪s, z⟫ * w0 z) := by
  simp only [w0, ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real, real_inner_comm]
  ring

lemma continuous_w0 : Continuous (w0 (m := m)) := by unfold w0; fun_prop

lemma integrable_exp_w0 (s : 𝔼m) : Integrable (fun z : 𝔼m => Real.exp ⟪s, z⟫ * w0 z) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := 𝔼m) (b := 1/2)
    (by norm_num) 1 s).norm
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Complex.norm_exp, w0, ← Real.exp_add]
  congr 1
  simp [← Complex.ofReal_pow]
  ring

/-- `P_ψ(s) = ∫ ψ(s + z) w₀(z) dz`: Gaussian averaging (unnormalized). -/
noncomputable def smooth (ψ : 𝔼m → ℝ) (s : 𝔼m) : ℝ := ∫ z, ψ (s + z) * w0 z

lemma smooth_eq (ψ : 𝔼m → ℝ) (s : 𝔼m) :
    smooth ψ s = Real.exp (-‖s‖ ^ 2 / 2) * ∫ z, Real.exp ⟪s, z⟫ * (ψ z * w0 z) := by
  have h1 : smooth ψ s = ∫ z, ψ z * w0 (z - s) := by
    rw [smooth, ← integral_sub_right_eq_self (fun z => ψ (s + z) * w0 z) s]
    simp
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [w0_shift]; ring

/-- **Gaussian averaging is injective.** If all averages of `ψ` vanish, `ψ = 0` a.e. -/
theorem ae_zero_of_smooth {ψ : 𝔼m → ℝ} (hψ : Measurable ψ)
    (hint : ∀ s : 𝔼m, Integrable fun z => Real.exp ⟪s, z⟫ * (ψ z * w0 z))
    (h : ∀ s, smooth ψ s = 0) : ∀ᵐ z ∂(volume : Measure 𝔼m), ψ z = 0 := by
  have hzero : ∀ s : 𝔼m, ∫ z, Real.exp ⟪s, z⟫ * (ψ z * w0 z) = 0 := fun s => by
    have := h s
    rw [smooth_eq] at this
    exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos _).ne'
  set k : 𝔼m → ℝ := fun z => ψ z * w0 z with hk
  have hkm : Measurable k := hψ.mul continuous_w0.measurable
  have hk1 : Integrable k := by simpa using hint 0
  set p : 𝔼m → ℝ≥0 := fun z => (k z).toNNReal
  set q : 𝔼m → ℝ≥0 := fun z => (-k z).toNNReal
  have hp : Measurable p := hkm.real_toNNReal
  have hq : Measurable q := hkm.neg.real_toNNReal
  have hfin : ∀ (r : 𝔼m → ℝ), Integrable r →
      IsFiniteMeasure ((volume : Measure 𝔼m).withDensity fun z => ((r z).toNNReal : ℝ≥0∞)) :=
    fun r hr => isFiniteMeasure_withDensity_ofReal hr.2
  have := hfin k hk1
  have := hfin (fun z => -k z) hk1.neg
  have hip : ∀ s : 𝔼m, Integrable (fun z => (p z : ℝ) * Real.exp ⟪s, z⟫) := fun s => by
    refine (hint s).mono (by fun_prop) (ae_of_all _ fun z => ?_)
    simp only [p, norm_mul, Real.norm_eq_abs, Real.coe_toNNReal', Real.abs_exp]
    rw [mul_comm]
    gcongr
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    rw [← abs_mul]; exact le_abs_self _
  have hiq : ∀ s : 𝔼m, Integrable (fun z => (q z : ℝ) * Real.exp ⟪s, z⟫) := fun s => by
    refine (hint s).mono (by fun_prop) (ae_of_all _ fun z => ?_)
    simp only [q, norm_mul, Real.norm_eq_abs, Real.coe_toNNReal', Real.abs_exp]
    rw [mul_comm]
    gcongr
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    rw [← abs_mul]; exact neg_le_abs _
  have heq : (volume : Measure 𝔼m).withDensity (fun z => (p z : ℝ≥0∞))
      = (volume : Measure 𝔼m).withDensity (fun z => (q z : ℝ≥0∞)) := by
    refine ext_of_expIntegral (fun s => ?_) (fun s => ?_) (fun s => ?_)
    · rw [integrable_withDensity_iff_integrable_smul hp]; exact hip s
    · rw [integrable_withDensity_iff_integrable_smul hq]; exact hiq s
    · rw [integral_withDensity_eq_integral_smul hp, integral_withDensity_eq_integral_smul hq,
        ← sub_eq_zero]
      simp only [NNReal.smul_def, smul_eq_mul]
      rw [← integral_sub (hip s) (hiq s), ← hzero s]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [p, q, Real.coe_toNNReal']
      rw [← sub_mul, max_zero_sub_eq_self]; simp only [hk]; ring
  have hae := (withDensity_eq_iff (by fun_prop) (by fun_prop)
    (by have := measure_ne_top ((volume : Measure 𝔼m).withDensity fun z => (p z : ℝ≥0∞)) univ
        rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this)).1 heq
  filter_upwards [hae] with z hz
  have hz' : (p z : ℝ) = q z := by exact_mod_cast hz
  simp only [p, q, Real.coe_toNNReal'] at hz'
  have hkz : k z = 0 := by rw [← max_zero_sub_eq_self (k z), hz', sub_self]
  exact (mul_eq_zero.1 hkz).resolve_right (w0_pos z).ne'

/-- Gaussian averages of bounded measurable functions are continuous. -/
lemma integrable_bdd {ψ : 𝔼m → ℝ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ z, |ψ z| ≤ C) (s : 𝔼m) :
    Integrable fun z => Real.exp ⟪s, z⟫ * (ψ z * w0 z) := by
  have := (integrable_exp_w0 s).bdd_mul (c := C) hψ.aestronglyMeasurable (ae_of_all _ hC)
  exact this.congr (ae_of_all _ fun z => by ring)

lemma exp_inner_le {s s₀ z : 𝔼m} (h : ‖s - s₀‖ ≤ 1) :
    Real.exp ⟪s, z⟫ ≤ Real.exp ⟪s₀, z⟫ * Real.exp ‖z‖ := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : ⟪s, z⟫ = ⟪s₀, z⟫ + ⟪s - s₀, z⟫ := by rw [inner_sub_left]; ring
  have h2 := real_inner_le_norm (s - s₀) z
  nlinarith [norm_nonneg z]

lemma integrable_env (s₀ : 𝔼m) :
    Integrable fun z : 𝔼m => Real.exp ⟪s₀, z⟫ * Real.exp ‖z‖ * w0 z := by
  -- compare with a wider Gaussian
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := 𝔼m) (b := 1/4)
    (by norm_num) 1 s₀).norm.const_mul (Real.exp 1)
  refine h.mono (by unfold w0; fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by unfold w0; positivity), Real.norm_of_nonneg (by positivity)]
  simp only [Complex.norm_exp, w0, ← Real.exp_add]
  rw [Real.exp_le_exp]
  simp [← Complex.ofReal_pow]
  nlinarith [sq_nonneg (‖z‖ - 2)]

lemma continuous_smooth {ψ : 𝔼m → ℝ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ z, |ψ z| ≤ C) :
    Continuous (smooth ψ) := by
  have h1 : smooth ψ = fun s => Real.exp (-‖s‖ ^ 2 / 2) * ∫ z, Real.exp ⟪s, z⟫ * (ψ z * w0 z) :=
    funext (smooth_eq ψ)
  rw [h1]
  refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.2 fun s₀ => ?_)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine continuousAt_of_dominated (bound := fun z => C * (Real.exp ⟪s₀, z⟫ * Real.exp ‖z‖ * w0 z))
    (Eventually.of_forall fun s => ((integrable_bdd hψ hC s).1)) ?_
    ((integrable_env s₀).const_mul C) (ae_of_all _ fun z => by fun_prop)
  filter_upwards [Metric.closedBall_mem_nhds s₀ one_pos] with s hs
  refine ae_of_all _ fun z => ?_
  have hs' : ‖s - s₀‖ ≤ 1 := by simpa [dist_eq_norm] using hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_of_pos (w0_pos z)]
  calc Real.exp ⟪s, z⟫ * (|ψ z| * w0 z)
      ≤ (Real.exp ⟪s₀, z⟫ * Real.exp ‖z‖) * (C * w0 z) := by
        have h1 := exp_inner_le (z := z) hs'
        have h2 := mul_le_mul_of_nonneg_right (hC z) (w0_pos z).le
        have h3 : 0 ≤ |ψ z| * w0 z := mul_nonneg (abs_nonneg _) (w0_pos z).le
        exact mul_le_mul h1 h2 h3 (by positivity)
    _ = _ := by ring

/-! ## Step 1: equal scores move the prediction by a period -/

/-- Composite's conditional CDF as a function of its posterior mean `R s`
(unnormalized; the constant does not matter). -/
noncomputable def Mt (g : 𝔼m → ℝ) (t : ℝ) (s : 𝔼m) : ℝ :=
  smooth (indicator {y | g y ≤ t} fun _ => (1 : ℝ)) s

lemma ind_bdd (S : Set 𝔼m) (z : 𝔼m) : |indicator S (fun _ => (1 : ℝ)) z| ≤ 1 := by
  by_cases h : z ∈ S <;> simp [h]

theorem period_of_shift {g : 𝔼m → ℝ} (hg : Measurable g) {d : 𝔼m}
    (h : ∀ (t : ℚ) (s : 𝔼m), Mt g t (s + d) = Mt g t s) :
    ∀ᵐ z ∂(volume : Measure 𝔼m), g (z + d) = g z := by
  have hq : ∀ t : ℚ, ∀ᵐ z ∂(volume : Measure 𝔼m), (g (z + d) ≤ t ↔ g z ≤ t) := by
    intro t
    set S : Set 𝔼m := {y | g y ≤ (t : ℝ)}
    have hS : MeasurableSet S := measurableSet_le hg measurable_const
    set ψ : 𝔼m → ℝ := fun z => indicator S (fun _ => (1 : ℝ)) (z + d)
      - indicator S (fun _ => (1 : ℝ)) z with hψd
    have hi : Measurable (indicator S fun _ => (1 : ℝ)) := measurable_const.indicator hS
    have hi' : Measurable fun z => indicator S (fun _ => (1 : ℝ)) (z + d) :=
      hi.comp (measurable_add_const d)
    have hψ : Measurable ψ := hi'.sub hi
    have hb : ∀ z, |ψ z| ≤ 2 := fun z => by
      have h1 := ind_bdd S (z + d); have h2 := ind_bdd S z
      rw [abs_le] at *; constructor <;> simp only [hψd] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hshiftint : ∀ (χ : 𝔼m → ℝ), Measurable χ → (∀ z, |χ z| ≤ 1) →
        Integrable fun z => χ z * w0 z := fun χ hχ hb => by
      simpa using integrable_bdd hχ hb 0
    have h0 : ∀ s, smooth ψ s = 0 := by
      intro s
      have h1 := h t s
      simp only [Mt, smooth] at h1
      simp only [smooth, hψd, sub_mul]
      rw [integral_sub]
      · rw [← sub_eq_zero] at h1
        rw [← h1]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [S]
        rw [show s + z + d = s + d + z by abel]
      · exact hshiftint (fun z => indicator S (fun _ => (1 : ℝ)) (s + z + d))
          (hi'.comp (measurable_const_add s)) fun z => ind_bdd _ _
      · exact hshiftint (fun z => indicator S (fun _ => (1 : ℝ)) (s + z))
          (hi.comp (measurable_const_add s)) fun z => ind_bdd _ _
    filter_upwards [ae_zero_of_smooth hψ (integrable_bdd hψ hb) h0] with z hz
    simp only [hψd] at hz
    by_cases h1 : z + d ∈ S <;> by_cases h2 : z ∈ S <;> simp [h1, h2] at hz <;>
      simp only [S, mem_ofPred_eq] at h1 h2 <;> simp [h1, h2]
  rw [← ae_all_iff] at hq
  filter_upwards [hq] with z hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact absurd ((hz q).1 h1.le) (not_le.2 h2)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact absurd ((hz q).2 h1.le) (not_le.2 h2)

variable {k : ℕ}

/-- The posterior mean `c + ∑ᵢ Wᵢ zᵢ`. -/
noncomputable def pm (c : 𝔼m) (W : Fin (k + 1) → 𝔼m →ₗ[ℝ] 𝔼m) (z : Fin (k + 1) → 𝔼m) : 𝔼m :=
  c + ∑ i, W i (z i)

lemma pm_insert (c : 𝔼m) (W : Fin (k + 1) → 𝔼m →ₗ[ℝ] 𝔼m) (i : Fin (k + 1)) (u : 𝔼m)
    (y : Fin k → 𝔼m) :
    pm c W (Fin.insertNth i u y) = c + W i u + ∑ l, W (i.succAbove l) (y l) := by
  rw [pm, Fin.sum_univ_succAbove _ i]
  simp [add_assoc]

lemma scores_insert {g : 𝔼m → ℝ} (i : Fin (k + 1)) {u u' : 𝔼m} (h : g u = g u')
    (y : Fin k → 𝔼m) :
    g ∘ (Fin.insertNth i u y : Fin (k + 1) → 𝔼m) = g ∘ (Fin.insertNth i u' y) := by
  funext l
  refine Fin.succAboveCases i ?_ (fun l => ?_) l <;> simp [h]

/-- **Step 1.** If Composite's conditional CDFs are a.e. functions of the scores, and `W j` is
onto for some `j ≠ i`, equal scores in coordinate `i` move the mean by an essential period. -/
theorem fibre_of_factor {g : 𝔼m → ℝ} (hg : Measurable g) (c : 𝔼m)
    (W : Fin (k + 1) → 𝔼m →ₗ[ℝ] 𝔼m) {i j : Fin (k + 1)} (hij : j ≠ i)
    (hj : Function.Surjective (W j))
    (hfact : ∀ t : ℚ, ∃ q : (Fin (k + 1) → ℝ) → ℝ,
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → 𝔼m)), Mt g t (pm c W z) = q (g ∘ z)) :
    ∃ A : Set 𝔼m, (∀ᵐ u ∂(volume : Measure 𝔼m), u ∈ A) ∧ ∀ u ∈ A, ∀ u' ∈ A, g u = g u' →
      ∀ᵐ z ∂(volume : Measure 𝔼m), g (z + W i (u - u')) = g z := by
  choose q hq using hfact
  have hall : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → 𝔼m)),
      ∀ t : ℚ, Mt g t (pm c W z) = q t (g ∘ z) := ae_all_iff.2 hq
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => 𝔼m) i
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => (volume : Measure 𝔼m)) i
  rw [← volume_pi, ← volume_pi] at hmp
  have hsymm : ∀ p : 𝔼m × (Fin k → 𝔼m), e.symm p = Fin.insertNth i p.1 p.2 := fun p => rfl
  have hae2 := Measure.ae_ae_of_ae_prod (hmp.symm.quasiMeasurePreserving.ae hall)
  refine ⟨{u | ∀ᵐ y ∂(volume : Measure (Fin k → 𝔼m)),
    ∀ t : ℚ, Mt g t (pm c W (e.symm (u, y))) = q t (g ∘ e.symm (u, y))}, hae2, ?_⟩
  intro u hu u' hu' hgu
  refine period_of_shift hg fun t s => ?_
  set L : (Fin k → 𝔼m) → 𝔼m := fun y => ∑ l, W (i.succAbove l) (y l)
  have hWc : ∀ l, Continuous (W l) := fun l => (W l).continuous_of_finiteDimensional
  have hL : Continuous L :=
    continuous_finsetSum _ fun l _ => (hWc _).comp (continuous_apply l)
  have hae : (fun y => Mt g t (c + W i u + L y)) =ᵐ[(volume : Measure (Fin k → 𝔼m))]
      fun y => Mt g t (c + W i u' + L y) := by
    filter_upwards [hu, hu'] with y hy hy'
    have h1 := hy t
    have h2 := hy' t
    simp only [hsymm, pm_insert] at h1 h2
    rw [scores_insert i hgu y] at h1
    exact h1.trans h2.symm
  have hS : MeasurableSet {y | g y ≤ (t : ℝ)} := measurableSet_le hg measurable_const
  have hMc : Continuous (Mt g t) :=
    continuous_smooth (measurable_const.indicator hS) (ind_bdd _)
  have hcu : ∀ v : 𝔼m, Continuous fun y => Mt g t (c + W i v + L y) := fun v =>
    hMc.comp (continuous_const.add hL)
  have heq := (Continuous.ae_eq_iff_eq volume (hcu u) (hcu u')).1 hae
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨v, hv⟩ := hj (s - c - W i u')
  have hLy : L (Pi.single j' v) = s - c - W i u' := by
    simp only [L]
    rw [Finset.sum_eq_single j' (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, hj', hv]
  have := congrFun heq (Pi.single j' v)
  simp only [hLy] at this
  rw [map_sub, show s + (W i u - W i u') = c + W i u + (s - c - W i u') by abel, this]
  congr 1; abel

/-- **Theorem 1 (vector converse), forward direction, from the factorization of the posterior.**
Here the coordinates are chosen so that the residual is standard Gaussian. -/
theorem vector_converse {g : 𝔼m → ℝ} (hc : Continuous g)
    (hN : ∀ y a : 𝔼m, ∀ s : Set ℝ, volume s = 0 → volume ((fun r => g (y + r • a)) '' s) = 0)
    (hnc : ∃ y z, g y ≠ g z) (c : 𝔼m) (W : Fin (k + 1) → 𝔼m →ₗ[ℝ] 𝔼m) {i j : Fin (k + 1)}
    (hij : i ≠ j) (hi : Function.Bijective (W i)) (hj : Function.Bijective (W j))
    (hfact : ∀ t : ℚ, ∃ q : (Fin (k + 1) → ℝ) → ℝ,
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → 𝔼m)), Mt g t (pm c W z) = q (g ∘ z)) :
    ∃ a : 𝔼m, a ≠ 0 ∧ (∃ φ : ℝ → ℝ, (StrictMono φ ∨ StrictAnti φ) ∧ ∀ y, g y = φ ⟪a, y⟫) ∧
      ∀ l, ∃ w : ℝ, ∀ y, ⟪a, W l y⟫ = w * ⟪a, y⟫ := by
  have hA : ∀ l, ∃ A : Set 𝔼m, (∀ᵐ u ∂(volume : Measure 𝔼m), u ∈ A) ∧ FibreCond g A (W l) := by
    intro l
    obtain ⟨l', hl', hs⟩ : ∃ l', l' ≠ l ∧ Function.Surjective (W l') := by
      by_cases h : i = l
      · exact ⟨j, by rw [← h]; exact hij.symm, hj.2⟩
      · exact ⟨i, h, hi.2⟩
    obtain ⟨A, hA, h⟩ := fibre_of_factor hc.measurable c W hl' hs hfact
    refine ⟨A, hA, fun u hu u' hu' hg => ?_⟩
    have := (Continuous.ae_eq_iff_eq volume (by fun_prop) hc).1 (h u hu u' hu' hg)
    exact fun z => congrFun this z
  choose A hAae hAf using hA
  have hAll : ∀ᵐ u ∂(volume : Measure 𝔼m), u ∈ ⋂ l, A l := by
    simpa only [mem_iInter] using ae_all_iff.2 hAae
  have hf : ∀ l, FibreCond g (⋂ l, A l) (W l) := fun l u hu u' hu' =>
    hAf l u (mem_iInter.1 hu l) u' (mem_iInter.1 hu' l)
  obtain ⟨a, ha, ⟨φ, hφc, hφi, hφ⟩, hal⟩ := vector_core hc hN hnc hAll hi.1 (hf i)
  exact ⟨a, ha, ⟨φ, hφc.strictMono_of_inj hφi, hφ⟩, fun l => hal _ (hf l)⟩

/-! ## Corollary 2: plateaus and hard gates -/

/-- **Corollary 2.** If `g` takes one value on a set of positive measure and Composite's
conditional CDFs are a.e. functions of the scores, then `g` is a.e. constant. So for every hard
gate that is not a.e. constant, seeing `h` helps. -/
theorem plateau {g : 𝔼m → ℝ} (hg : Measurable g) (c : 𝔼m)
    (W : Fin (k + 1) → 𝔼m →ₗ[ℝ] 𝔼m) {i j : Fin (k + 1)} (hij : j ≠ i)
    (hi : Function.Bijective (W i)) (hj : Function.Surjective (W j)) {κ : ℝ}
    (hκ : 0 < (volume : Measure 𝔼m) {y | g y = κ})
    (hfact : ∀ t : ℚ, ∃ q : (Fin (k + 1) → ℝ) → ℝ,
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → 𝔼m)), Mt g t (pm c W z) = q (g ∘ z)) :
    ∃ b, ∀ᵐ y ∂(volume : Measure 𝔼m), g y = b := by
  obtain ⟨A, hA, hper⟩ := fibre_of_factor hg c W hij hj hfact
  -- essential periods are closed under addition
  set P : Set 𝔼m := {d | ∀ᵐ z ∂(volume : Measure 𝔼m), g (z + d) = g z}
  have hadd : ∀ a ∈ P, ∀ b ∈ P, a + b ∈ P := by
    intro a ha b hb
    have h1 := (quasiMeasurePreserving_add_right (volume : Measure 𝔼m) a).ae hb
    filter_upwards [ha, h1] with z hz hz1
    rw [← add_assoc, hz1, hz]
  have hnsmul : ∀ d ∈ P, ∀ n : ℕ, (n + 1) • d ∈ P := by
    intro d hd n
    induction n with
    | zero => simpa using hd
    | succ n ih => rw [succ_nsmul]; exact hadd _ ih _ hd
  -- differences of the plateau contain a ball (Steinhaus)
  have hAc : (volume : Measure 𝔼m) Aᶜ = 0 := by rwa [ae_iff] at hA
  obtain ⟨S, hSsub, hSm, hSeq⟩ := (measurableSet_eq_fun hg (measurable_const (a := κ))
    |>.nullMeasurableSet.inter (NullMeasurableSet.of_compl
      (NullMeasurableSet.of_null hAc))).exists_measurable_subset_ae_eq
  have hSpos : 0 < (volume : Measure 𝔼m) S := by
    rw [measure_congr hSeq, measure_inter_conull hAc]; exact hκ
  have hst := Measure.sub_mem_nhds_zero_of_addHaar_pos (volume : Measure 𝔼m) S hSm hSpos
  set We : 𝔼m ≃ₗ[ℝ] 𝔼m := LinearEquiv.ofBijective (W i) hi
  have hall : ∀ d : 𝔼m, d ∈ P := by
    intro d
    have hcont : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • We.symm d) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (We.symm d)
    obtain ⟨n, hn⟩ := (hcont.eventually hst).exists
    obtain ⟨u, hu, u', hu', huu⟩ := Set.mem_sub.1 hn
    have h1 := hper u (hSsub hu).2 u' (hSsub hu').2 ((hSsub hu).1.trans (hSsub hu').1.symm)
    have h2 : W i (u - u') = (1 / ((n : ℝ) + 1)) • d := by
      rw [huu, map_smul]
      congr 1
      exact We.apply_symm_apply d
    rw [h2] at h1
    have h3 := hnsmul _ h1 n
    have h4 : (n + 1) • (1 / ((n : ℝ) + 1)) • d = d := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      push_cast
      rw [mul_one_div_cancel (by positivity), one_smul]
    rwa [h4] at h3
  -- Fubini: one good base point sees the same value almost everywhere
  have hm : MeasurableSet {p : 𝔼m × 𝔼m | g (p.1 + p.2) = g p.1} :=
    measurableSet_eq_fun (hg.comp (by fun_prop)) (hg.comp measurable_fst)
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure 𝔼m)) (ν := (volume : Measure 𝔼m))
    (p := fun d z => g (z + d) = g z) (measurable_swap hm)).1 (ae_of_all _ hall)
  obtain ⟨z, hz⟩ := h2.exists
  refine ⟨g z, ?_⟩
  have h3 := (quasiMeasurePreserving_add_right (volume : Measure 𝔼m) (-z)).ae hz
  filter_upwards [h3] with y hy
  rwa [show z + (y + -z) = y by abel] at hy

/-! ## Theorem 5(b): comparison with a fixed GP on `f` -/

/-- **Step 2.** A continuous function of `c + ∑ Wᵢ zᵢ` that is a.e. a sum of functions of the
separate `zᵢ` is affine, if two of the `Wᵢ` are onto. -/
theorem affine_of_additive {M : 𝔼m → ℝ} (hM : Continuous M) (c : 𝔼m)
    (W : Fin (k + 1) → 𝔼m →ₗ[ℝ] 𝔼m) {i j : Fin (k + 1)} (hij : i ≠ j)
    (hi : Function.Surjective (W i)) (hj : Function.Surjective (W j))
    (α : ℝ) (G : Fin (k + 1) → 𝔼m → ℝ)
    (h : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → 𝔼m)), M (pm c W z) = α + ∑ l, G l (z l)) :
    ∃ (a : 𝔼m) (b : ℝ), ∀ s, M s = ⟪a, s⟫ + b := by
  have hWc : ∀ l, Continuous (W l) := fun l => (W l).continuous_of_finiteDimensional
  have hpc : Continuous (pm c W) := by
    unfold pm
    exact continuous_const.add
      (continuous_finsetSum _ fun l _ => (hWc _).comp (continuous_apply l))
  have hpadd : ∀ z l p, pm c W (z + Pi.single l p) = pm c W z + W l p := by
    intro z l p
    have : ∑ r, W r ((Pi.single l p : Fin (k + 1) → 𝔼m) r) = W l p := by
      rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]
    simp only [pm, Pi.add_apply, map_add, Finset.sum_add_distrib, this, add_assoc]
  have hmix : ∀ p q s : 𝔼m, M (s + W i p + W j q) - M (s + W i p) - M (s + W j q) + M s = 0 := by
    intro p q
    have tr : ∀ v : Fin (k + 1) → 𝔼m, ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → 𝔼m)),
        M (pm c W (z + v)) = α + ∑ l, G l ((z + v) l) := fun v =>
      (quasiMeasurePreserving_add_right (volume : Measure (Fin (k + 1) → 𝔼m)) v).ae h
    have hae : (fun z => M (pm c W z + W i p + W j q) - M (pm c W z + W i p)
        - M (pm c W z + W j q) + M (pm c W z))
        =ᵐ[(volume : Measure (Fin (k + 1) → 𝔼m))] fun _ => 0 := by
      filter_upwards [h, tr (Pi.single i p), tr (Pi.single j q),
        tr (Pi.single i p + Pi.single j q)] with z h0 h1 h2 h3
      rw [← add_assoc, hpadd, hpadd] at h3
      rw [hpadd] at h1 h2
      rw [h3, h1, h2, h0]
      set P : Fin (k + 1) → 𝔼m := Pi.single i p
      set Q : Fin (k + 1) → 𝔼m := Pi.single j q
      have : ∑ l, (G l ((z + P + Q) l) - G l ((z + P) l) - G l ((z + Q) l) + G l (z l)) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hli : l = i
        · subst hli; simp [P, Q, hij]
        · simp [P, Q, hli]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
      linarith
    have heq := (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).1 hae
    intro s
    obtain ⟨v, hv⟩ := hi (s - c)
    have hs : pm c W (Pi.single i v) = s := by
      have := hpadd 0 i v
      rw [zero_add] at this
      rw [this, hv]; simp [pm]
    have := congrFun heq (Pi.single i v)
    simpa only [hs] using this
  set D : 𝔼m →+ ℝ := AddMonoidHom.mk' (fun s => M s - M 0) (by
    intro p q
    obtain ⟨p', rfl⟩ := hi p
    obtain ⟨q', rfl⟩ := hj q
    have := hmix p' q' 0
    simp only [zero_add] at this
    linarith) with hD
  have hDc : Continuous D := by
    show Continuous fun s => M s - M 0
    fun_prop
  refine ⟨(InnerProductSpace.toDual ℝ 𝔼m).symm (D.toRealLinearMap hDc), M 0, fun s => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  show M s = (M s - M 0) + M 0
  ring

/-- **Theorem 5(b), Steps 2 and 3.** Let `M s = ∫ g(s + z) w₀(z) dz` be continuous with all
exponential integrals finite. If Composite's prediction is a.e. affine in the scores, then `g` is
a.e. affine: only for affine rules can a fixed GP on `f` match Composite. -/
theorem affine_rule {g : 𝔼m → ℝ} (hg : Measurable g)
    (hint : ∀ s : 𝔼m, Integrable fun z => Real.exp ⟪s, z⟫ * (g z * w0 z))
    (hMc : Continuous (smooth g)) (c : 𝔼m)
    (W : Fin (k + 1) → 𝔼m →ₗ[ℝ] 𝔼m) {i j : Fin (k + 1)} (hij : i ≠ j)
    (hi : Function.Surjective (W i)) (hj : Function.Surjective (W j))
    (α : ℝ) (β : Fin (k + 1) → ℝ)
    (h : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → 𝔼m)),
      smooth g (pm c W z) = α + ∑ l, β l * g (z l)) :
    ∃ (a : 𝔼m) (b : ℝ), ∀ᵐ y ∂(volume : Measure 𝔼m), g y = ⟪a, y⟫ + b := by
  obtain ⟨a, b, hab⟩ := affine_of_additive hMc c W hij hi hj α (fun l y => β l * g y) h
  set κ : ℝ := ∫ z : 𝔼m, w0 z with hκ
  have hw : Integrable (w0 : 𝔼m → ℝ) := by simpa using integrable_exp_w0 (0 : 𝔼m)
  have hκpos : 0 < κ := by
    rw [hκ, integral_pos_iff_support_of_nonneg (fun z => (w0_pos z).le) hw]
    have : Function.support (w0 : 𝔼m → ℝ) = univ := by
      ext z; simp [(w0_pos z).ne']
    rw [this]; exact Measure.measure_univ_pos.2 (NeZero.ne _)
  set ψ : 𝔼m → ℝ := fun y => g y - (⟪κ⁻¹ • a, y⟫ + κ⁻¹ * b) with hψ
  have hlin : ∀ s v : 𝔼m, Integrable fun z => Real.exp ⟪s, z⟫ * (⟪v, z⟫ * w0 z) := by
    intro s v
    refine ((integrable_env s).const_mul ‖v‖).mono (by unfold w0; fun_prop)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_of_pos (w0_pos z),
      Real.norm_of_nonneg (by have := w0_pos z; positivity)]
    have h1 := abs_real_inner_le_norm v z
    have h2 : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
    have h3 : |⟪v, z⟫| ≤ ‖v‖ * Real.exp ‖z‖ :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    calc Real.exp ⟪s, z⟫ * (|⟪v, z⟫| * w0 z)
        ≤ Real.exp ⟪s, z⟫ * ((‖v‖ * Real.exp ‖z‖) * w0 z) := by
          have := w0_pos z; gcongr
      _ = _ := by ring
  have hψint : ∀ s : 𝔼m, Integrable fun z => Real.exp ⟪s, z⟫ * (ψ z * w0 z) := by
    intro s
    refine (((hint s).sub (hlin s (κ⁻¹ • a))).sub
      ((integrable_exp_w0 s).const_mul (κ⁻¹ * b))).congr (ae_of_all _ fun z => ?_)
    simp only [hψ, Pi.sub_apply]; ring
  have hodd : ∀ v : 𝔼m, ∫ z, ⟪v, z⟫ * w0 z = 0 := by
    intro v
    have h1 := integral_neg_eq_self (fun z : 𝔼m => ⟪v, z⟫ * w0 z) volume
    simp only [inner_neg_right, w0, norm_neg, neg_mul, integral_neg] at h1
    simp only [w0]; linarith
  have hgi : ∀ s : 𝔼m, Integrable fun z => g (s + z) * w0 z := by
    intro s
    have h1 := ((hint s).const_mul (Real.exp (-‖s‖ ^ 2 / 2))).comp_add_left s
    refine h1.congr (ae_of_all _ fun z => ?_)
    have h2 := w0_shift s (s + z)
    rw [add_sub_cancel_left] at h2
    simp only [h2]; ring
  have hzero : ∀ s, smooth ψ s = 0 := by
    intro s
    have h1 : smooth ψ s = smooth g s - (∫ z : 𝔼m, ⟪κ⁻¹ • a, z⟫ * w0 z)
        - ∫ z : 𝔼m, (⟪κ⁻¹ • a, s⟫ + κ⁻¹ * b) * w0 z := by
      have hl0 : Integrable fun z : 𝔼m => ⟪κ⁻¹ • a, z⟫ * w0 z := by
        simpa using hlin 0 (κ⁻¹ • a)
      have hd : Integrable fun z : 𝔼m => g (s + z) * w0 z - ⟪κ⁻¹ • a, z⟫ * w0 z :=
        (hgi s).sub hl0
      have hk : Integrable fun z : 𝔼m => (⟪κ⁻¹ • a, s⟫ + κ⁻¹ * b) * w0 z := hw.const_mul _
      rw [smooth, smooth, ← integral_sub (hgi s) hl0, ← integral_sub hd hk]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [hψ, inner_add_right]; ring
    rw [h1, hodd, integral_const_mul, ← hκ, hab, inner_smul_left]
    simp only [conj_trivial]
    field_simp
    ring
  refine ⟨κ⁻¹ • a, κ⁻¹ * b, ?_⟩
  filter_upwards [ae_zero_of_smooth (hg.sub (by fun_prop)) hψint hzero] with y hy
  exact sub_eq_zero.1 hy

end VectorH

#print axioms VectorH.vector_converse
#print axioms VectorH.affine_rule
#print axioms VectorH.plateau
