/-
Ricky's Theorem 1 (differentiable / Lusin-N outer functions), proved from scratch:
Gaussian averaging lemma (Lemma 1), the Fubini step of Theorem 2's necessity,
the small-periods step and the intermediate-value step.
-/
import Leanproj.Extensions5
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.Algebra.Order.Archimedean

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped ENNReal NNReal Pointwise

namespace CompositeExt

/-! ## Lemma 1: Gaussian averaging preserves essential periods -/

section GaussAvg

variable {v : ℝ≥0}

/-- Exponential tilting of `N(0, v)` restricted to `S`. -/
lemma lintegral_exp_restrict (hv : v ≠ 0) (S : Set ℝ) (t : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂((gaussianReal 0 v).restrict S)
      = ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) * gaussianReal (v * t) v S := by
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    restrict_withDensity' , withDensity_apply' _ S,
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  · refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add, mul_comm (Real.exp _),
      mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring

lemma mgf_restrict_eq (S : Set ℝ) (t : ℝ) :
    mgf id ((gaussianReal 0 v).restrict S) t
      = (∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂((gaussianReal 0 v).restrict S)).toReal := by
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (Real.exp_pos _).le)
    (by fun_prop)]
  rfl

lemma integrable_exp_restrict (S : Set ℝ) (t : ℝ) :
    Integrable (fun z => Real.exp (t * id z)) ((gaussianReal 0 v).restrict S) :=
  (integrable_exp_mul_gaussianReal t).mono_measure Measure.restrict_le_self

lemma gaussianReal_apply_toReal (hv : v ≠ 0) (S : Set ℝ) (s : ℝ) :
    (gaussianReal s v S).toReal
      = Real.exp (-s ^ 2 / (2 * v)) * mgf id ((gaussianReal 0 v).restrict S) (s / v) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [mgf_restrict_eq, lintegral_exp_restrict hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, mul_div_cancel₀ _ hv']
  have : -s ^ 2 / (2 * v) + v * (s / v) ^ 2 / 2 = 0 := by field_simp; ring
  rw [this, Real.exp_zero, one_mul]

/-- `s ↦ P(s + ε ∈ S)` is continuous (first part of Lemma 1). -/
lemma continuous_gaussianReal_apply (hv : v ≠ 0) (S : Set ℝ) :
    Continuous fun s => (gaussianReal s v S).toReal := by
  simp_rw [gaussianReal_apply_toReal hv]
  have := continuous_mgf (X := id) (μ := (gaussianReal 0 v).restrict S)
    (fun t => integrable_exp_restrict S t)
  fun_prop

/-- **Shift-injectivity of Gaussian smoothing.** If `P(s + ε ∈ S) = P(s + ε ∈ T)` for every `s`,
then `S` and `T` agree up to a Lebesgue-null set (moment-generating-function uniqueness). -/
theorem ae_eq_of_gaussian_shift (hv : v ≠ 0) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (h : ∀ s, gaussianReal s v S = gaussianReal s v T) :
    S =ᵐ[volume] T := by
  set γ := gaussianReal 0 v
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hmgf : mgf id (γ.restrict S) = mgf id (γ.restrict T) := by
    funext t
    rw [mgf_restrict_eq, mgf_restrict_eq, lintegral_exp_restrict hv, lintegral_exp_restrict hv,
      h]
  have h0 : γ.restrict S = 0 ↔ γ.restrict T = 0 := by
    rw [Measure.restrict_eq_zero, Measure.restrict_eq_zero]
    have := h 0
    simp only [γ] at this ⊢
    rw [this]
  have hset : integrableExpSet id (γ.restrict S) = univ := by
    ext t; simpa [integrableExpSet] using integrable_exp_restrict (v := v) S t
  have hC := eqOn_complexMGF_of_mgf' hmgf h0
  rw [hset, interior_univ] at hC
  have hm : γ.restrict S = γ.restrict T :=
    Measure.ext_of_complexMGF_id_eq (funext fun z => hC (by simp))
  have h1 : γ (S \ T) = 0 := by
    have := congrArg (fun μ : Measure ℝ => μ (S \ T)) hm
    rw [Measure.restrict_apply (hS.diff hT), Measure.restrict_apply (hS.diff hT),
      Set.diff_inter_self, measure_empty, Set.inter_eq_left.2 Set.diff_subset] at this
    exact this
  have h2 : γ (T \ S) = 0 := by
    have := congrArg (fun μ : Measure ℝ => μ (T \ S)) hm
    rw [Measure.restrict_apply (hT.diff hS), Measure.restrict_apply (hT.diff hS),
      Set.diff_inter_self, measure_empty, Set.inter_eq_left.2 Set.diff_subset] at this
    exact this.symm
  have hγ : S =ᵐ[γ] T := ae_eq_set.2 ⟨h1, h2⟩
  exact hγ.filter_mono (gaussianReal_absolutelyContinuous' 0 hv).ae_le

/-- **Lemma 1 (Gaussian averaging preserves essential periods), the direction we need.**
If `M_t(s + d) = M_t(s)` for all `s` and all rational `t`, then `d` is an essential period. -/
theorem essPeriod_of_shift (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) {d : ℝ}
    (h : ∀ (t : ℚ) (s : ℝ),
      gaussianReal (s + d) v {z | g z ≤ t} = gaussianReal s v {z | g z ≤ t}) :
    ∀ᵐ z ∂(volume : Measure ℝ), g (z + d) = g z := by
  have hq : ∀ t : ℚ, ∀ᵐ z ∂(volume : Measure ℝ), (g (z + d) ≤ t ↔ g z ≤ t) := by
    intro t
    have hS : MeasurableSet {z | g z ≤ (t : ℝ)} := measurableSet_le hg measurable_const
    have hS' : MeasurableSet {z | g (z + d) ≤ (t : ℝ)} :=
      measurableSet_le (hg.comp (measurable_add_const d)) measurable_const
    have := ae_eq_of_gaussian_shift hv hS' hS fun s => by
      rw [← h t s, ← gaussianReal_map_add_const, Measure.map_apply (measurable_add_const d) hS]
      rfl
    filter_upwards [this] with z hz
    exact hz
  rw [← ae_all_iff] at hq
  filter_upwards [hq] with z hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact absurd ((hz q).1 h1.le) (not_le.2 h2)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact absurd ((hz q).2 h1.le) (not_le.2 h2)

end GaussAvg

/-! ## Theorem 1, real-analysis steps -/

section Steps

/-- The periods of `g`, as an additive subgroup of `ℝ`. -/
def periods (g : ℝ → ℝ) : AddSubgroup ℝ where
  carrier := {d | ∀ z, g (z + d) = g z}
  zero_mem' := by simp
  add_mem' {a b} ha hb z := by rw [← add_assoc, hb, ha]
  neg_mem' {a} ha z := by
    have := ha (z + -a)
    rw [neg_add_cancel_right] at this
    exact this.symm

/-- **Step 1.** A continuous nonconstant function has no arbitrarily small nonzero periods. -/
theorem periods_isolated {g : ℝ → ℝ} (hc : Continuous g) (hnc : ∃ a b, g a ≠ g b) :
    ∃ ρ > 0, ∀ d ∈ periods g, |d| < ρ → d = 0 := by
  by_contra hcon
  push_neg at hcon
  apply hnc.elim fun a hb => hb.elim fun b hab => hab ?_
  have hdense : Dense (periods g : Set ℝ) := by
    refine (periods g).dense_of_not_isolated_zero fun ε hε => ?_
    obtain ⟨d, hd, hdl, hd0⟩ := hcon ε hε
    rcases lt_or_gt_of_ne hd0 with h | h
    · exact ⟨-d, (periods g).neg_mem hd, by
        constructor
        · linarith
        · rw [abs_lt] at hdl; linarith⟩
    · exact ⟨d, hd, h, (abs_lt.1 hdl).2⟩
  have hext : (fun d => g (a + d)) = fun _ => g a :=
    Continuous.ext_on hdense (by fun_prop) continuous_const fun d hd => by
      simpa [add_comm] using hd a
  have := congrFun hext (b - a)
  simp only [add_sub_cancel] at this
  exact this.symm

/-- A set of positive measure in `ℝ` has two distinct points. -/
lemma exists_ne_of_measure_pos {A : Set ℝ} (hA : 0 < volume A) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q := by
  by_contra h
  push_neg at h
  have : A.Subsingleton := fun p hp q hq => h p hp q hq
  rw [this.measure_zero] at hA
  exact lt_irrefl _ hA

/-- **Step 3, one fold.** Let `g` be continuous, `E` of full measure with `g(Eᶜ)` null, and
`g` injective on `δ`-close pairs of `E`. Then `g` has no strict interior maximum. -/
theorem no_fold {g : ℝ → ℝ} (hc : Continuous g) {E : Set ℝ} (hE : volume Eᶜ = 0)
    (hN : volume (g '' Eᶜ) = 0) {δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ u ∈ E, ∀ u' ∈ E, |u - u'| < δ → g u = g u' → u = u')
    {a m b : ℝ} (ham : a < m) (hmb : m < b) (hmax : ∀ z ∈ Icc a b, g z ≤ g m) : False := by
  -- `g` is not constant near `m` on either side
  have hnc : ∀ p q, p < q → ∃ z ∈ Ioo p q, g z ≠ g m := by
    intro p q hpq
    have hpos : 0 < volume (Ioo p (min q (p + δ)) ∩ E) := by
      rw [measure_inter_conull hE, Real.volume_Ioo]
      simp only [ENNReal.ofReal_pos, sub_pos, lt_min_iff]
      exact ⟨hpq, by linarith⟩
    obtain ⟨u, hu, u', hu', hne⟩ := exists_ne_of_measure_pos hpos
    by_contra hall
    push_neg at hall
    replace hall : ∀ z ∈ Ioo p q, g z = g m := hall
    have h1 : u ∈ Ioo p q := ⟨hu.1.1, hu.1.2.trans_le (min_le_left _ _)⟩
    have h2 : u' ∈ Ioo p q := ⟨hu'.1.1, hu'.1.2.trans_le (min_le_left _ _)⟩
    refine hne (hloc u hu.2 u' hu'.2 ?_ (by rw [hall u h1, hall u' h2]))
    have := hu.1.2.trans_le (min_le_right _ _)
    have := hu'.1.2.trans_le (min_le_right _ _)
    rw [abs_lt]; constructor <;> linarith [hu.1.1, hu'.1.1]
  obtain ⟨l, hl, hgl⟩ := hnc (max a (m - δ / 2)) m (max_lt ham (by linarith))
  obtain ⟨r, hr, hgr⟩ := hnc m (min b (m + δ / 2)) (lt_min hmb (by linarith))
  have hlab : l ∈ Icc a b := ⟨(le_max_left _ _).trans hl.1.le, hl.2.le.trans hmb.le⟩
  have hrab : r ∈ Icc a b := ⟨ham.le.trans hr.1.le, hr.2.le.trans (min_le_left _ _)⟩
  have hgl' : g l < g m := lt_of_le_of_ne (hmax l hlab) hgl
  have hgr' : g r < g m := lt_of_le_of_ne (hmax r hrab) hgr
  -- pick a level `y` between the side values and the peak, outside `g(Eᶜ)`
  have hI : 0 < volume (Ioo (max (g l) (g r)) (g m)) := by
    rw [Real.volume_Ioo]; simp [hgl', hgr']
  obtain ⟨y, hyI, hyN⟩ : ∃ y ∈ Ioo (max (g l) (g r)) (g m), y ∉ g '' Eᶜ := by
    by_contra h
    push_neg at h
    exact absurd (measure_mono_null h hN) hI.ne'
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Ioo hl.2.le hc.continuousOn
    ⟨(le_max_left _ _).trans_lt hyI.1, hyI.2⟩
  obtain ⟨u', hu', hgu'⟩ := intermediate_value_Ioo' hr.1.le hc.continuousOn
    ⟨(le_max_right _ _).trans_lt hyI.1, hyI.2⟩
  have huE : u ∈ E := by
    by_contra h; exact hyN ⟨u, h, hgu⟩
  have hu'E : u' ∈ E := by
    by_contra h; exact hyN ⟨u', h, hgu'⟩
  have hclose : |u - u'| < δ := by
    have h1 := hl.1; have h2 := hr.2
    have h3 : m - δ / 2 < u := (le_max_right _ _).trans_lt (h1.trans hu.1)
    have h4' : u' < m + δ / 2 := lt_of_lt_of_le hu'.2 (h2.le.trans (min_le_right _ _))
    rw [abs_lt]; constructor <;> linarith [hu.2, hu'.1]
  have := hloc u huE u' hu'E hclose (hgu.trans hgu'.symm)
  linarith [hu.2, hu'.1]

/-- **Steps 2–3.** Under the same hypotheses, `g` is injective. -/
theorem injective_of_local {g : ℝ → ℝ} (hc : Continuous g) {E : Set ℝ}
    (hE : ∀ᵐ u ∂volume, u ∈ E) (hN : ∀ s : Set ℝ, volume s = 0 → volume (g '' s) = 0)
    {δ : ℝ} (hδ : 0 < δ) (hloc : ∀ u ∈ E, ∀ u' ∈ E, |u - u'| < δ → g u = g u' → u = u') :
    Function.Injective g := by
  have hEc : volume Eᶜ = 0 := by rwa [ae_iff] at hE
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨M, hM, hMmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlt.le) hc.continuousOn
  obtain ⟨m, hm, hmmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) hc.continuousOn
  by_cases h1 : g a < g M
  · have hMa : a < M := lt_of_le_of_ne hM.1 (by rintro rfl; exact lt_irrefl _ h1)
    have hMb : M < b := lt_of_le_of_ne hM.2 (by rintro rfl; rw [hab] at h1; exact lt_irrefl _ h1)
    exact no_fold hc hEc (hN _ hEc) hδ hloc hMa hMb fun z hz => hMmax hz
  by_cases h2 : g m < g a
  · -- apply the maximum case to `-g`
    have hc' : Continuous (fun z => -g z) := hc.neg
    have hN' : volume ((fun z => -g z) '' Eᶜ) = 0 := by
      have : (fun z => -g z) '' Eᶜ = -(g '' Eᶜ) := by
        ext y; simp only [Set.mem_image, Set.mem_neg]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp⟩
        · rintro ⟨x, hx, hxy⟩; exact ⟨x, hx, by rw [hxy, neg_neg]⟩
      rw [this, Measure.measure_neg]; exact hN _ hEc
    have hloc' : ∀ u ∈ E, ∀ u' ∈ E, |u - u'| < δ → -g u = -g u' → u = u' :=
      fun u hu u' hu' hd he => hloc u hu u' hu' hd (neg_injective he)
    have hma : a < m := lt_of_le_of_ne hm.1 (by rintro rfl; exact lt_irrefl _ h2)
    have hmb : m < b := lt_of_le_of_ne hm.2 (by rintro rfl; rw [hab] at h2; exact lt_irrefl _ h2)
    exact no_fold hc' hEc hN' hδ hloc' hma hmb fun z hz => neg_le_neg (hmmin hz)
  -- otherwise `g` is constant on `[a, b]`, impossible near `a`
  push_neg at h1 h2
  have hconst : ∀ z ∈ Icc a b, g z = g a := fun z hz =>
    le_antisymm ((hMmax hz).trans h1) (h2.trans (hmmin hz))
  have hpos : 0 < volume (Ioo a (min b (a + δ)) ∩ E) := by
    rw [measure_inter_conull hEc, Real.volume_Ioo]
    simp only [ENNReal.ofReal_pos, sub_pos, lt_min_iff]
    exact ⟨hlt, by linarith⟩
  obtain ⟨u, hu, u', hu', hne'⟩ := exists_ne_of_measure_pos hpos
  have hu1 : u ∈ Icc a b := ⟨hu.1.1.le, (hu.1.2.trans_le (min_le_left _ _)).le⟩
  have hu2 : u' ∈ Icc a b := ⟨hu'.1.1.le, (hu'.1.2.trans_le (min_le_left _ _)).le⟩
  refine hne' (hloc u hu.2 u' hu'.2 ?_ (by rw [hconst u hu1, hconst u' hu2]))
  have := hu.1.2.trans_le (min_le_right _ _)
  have := hu'.1.2.trans_le (min_le_right _ _)
  rw [abs_lt]; constructor <;> linarith [hu.1.1, hu'.1.1]

end Steps

/-! ## Theorem 1 (Ricky's), necessity and sufficiency -/

section Thm1

variable {v : ℝ≥0} {k : ℕ}

/-- `M_t(s) = P(g(s + ε) ≤ t)` with `ε ~ N(0, v)`. -/
noncomputable def Mt (g : ℝ → ℝ) (v : ℝ≥0) (t s : ℝ) : ℝ≥0∞ :=
  gaussianReal s v {z | g z ≤ t}

lemma comp_insertNth_eq {g : ℝ → ℝ} (i : Fin (k + 1)) {u u' : ℝ} (h : g u = g u')
    (y : Fin k → ℝ) :
    g ∘ (Fin.insertNth i u y : Fin (k + 1) → ℝ) = g ∘ (Fin.insertNth i u' y) := by
  funext l
  refine Fin.succAboveCases i ?_ (fun l => ?_) l <;> simp [h]

lemma dot_insertNth (w : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (u : ℝ) (y : Fin k → ℝ) :
    w ⬝ᵥ (Fin.insertNth i u y : Fin (k + 1) → ℝ)
      = w i * u + ∑ l, w (i.succAbove l) * y l := by
  rw [dotProduct, Fin.sum_univ_succAbove _ i]
  simp

/-- **Ricky's Theorem 1, necessity (the "Composite helps" direction).**
Scalar `h`, noiseless, GP posterior mean `c + w ⬝ H` with residual `N(0, v)`, `v > 0`.
Let `g` be continuous with Lusin's property (N) and suppose two kriging weights `w i, w j`
(`i ≠ j`) are nonzero. If, for every rational threshold, the Composite conditional CDF
`M_t(c + w ⬝ H)` is Lebesgue-a.e. a function of `F = g ∘ H` (posterior equivalence), then `g` is
injective or constant. -/
theorem thm1_necessity (hv : v ≠ 0) {g : ℝ → ℝ} (hc : Continuous g)
    (hN : ∀ s : Set ℝ, volume s = 0 → volume (g '' s) = 0)
    (w : Fin (k + 1) → ℝ) (c : ℝ) {i j : Fin (k + 1)} (hij : j ≠ i) (hi : w i ≠ 0)
    (hj : w j ≠ 0)
    (hfact : ∀ t : ℚ, ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞,
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z)) :
    Function.Injective g ∨ ∃ a, ∀ z, g z = a := by
  by_cases hnc : ∃ a b, g a ≠ g b
  swap
  · push_neg at hnc; exact Or.inr ⟨g 0, fun z => hnc z 0⟩
  left
  obtain ⟨ρ, hρ, hper⟩ := periods_isolated hc hnc
  choose q hq using hfact
  have hall : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)),
      ∀ t : ℚ, Mt g v t (c + w ⬝ᵥ z) = q t (g ∘ z) := ae_all_iff.2 hq
  -- Fubini along coordinate `i`
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) i
  rw [← volume_pi, ← volume_pi] at hmp
  have hsymm : ∀ p : ℝ × (Fin k → ℝ), e.symm p = Fin.insertNth i p.1 p.2 := fun p => rfl
  have hprod := hmp.symm.quasiMeasurePreserving.ae hall
  have hae2 := Measure.ae_ae_of_ae_prod hprod
  set E : Set ℝ := {u | ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)),
    ∀ t : ℚ, Mt g v t (c + w ⬝ᵥ e.symm (u, y)) = q t (g ∘ e.symm (u, y))}
  have hEc : volume Eᶜ = 0 := by
    have : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ E := hae2
    rwa [ae_iff] at this
  set L : (Fin k → ℝ) → ℝ := fun y => ∑ l, w (i.succAbove l) * y l
  have hL : Continuous L := by fun_prop
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij
  -- the shift step
  have hshift : ∀ u ∈ E, ∀ u' ∈ E, g u = g u' → ∀ (t : ℚ) (s : ℝ),
      Mt g v t (s + w i * (u - u')) = Mt g v t s := by
    intro u hu u' hu' hgu t s
    have hae : ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)),
        (Mt g v t (c + w i * u + L y)).toReal = (Mt g v t (c + w i * u' + L y)).toReal := by
      filter_upwards [hu, hu'] with y hy hy'
      have h1 := hy t
      have h2 := hy' t
      simp only [hsymm, dot_insertNth] at h1 h2
      rw [comp_insertNth_eq i hgu y] at h1
      rw [add_assoc, add_assoc, h1, h2]
    have hcont : ∀ u₀ : ℝ, Continuous fun y => (Mt g v t (c + w i * u₀ + L y)).toReal :=
      fun u₀ => (continuous_gaussianReal_apply hv _).comp (by fun_prop)
    have heq := (Continuous.ae_eq_iff_eq volume (hcont u) (hcont u')).1 hae
    set y : Fin k → ℝ := Pi.single j' ((s - c - w i * u') / w j)
    have hLy : L y = s - c - w i * u' := by
      simp only [L, y]
      rw [Finset.sum_eq_single j' (fun b _ hb => by simp [hb])
        (by simp), Pi.single_eq_same, hj']
      field_simp
    have := congrFun heq y
    simp only [hLy] at this
    rw [show c + w i * u + (s - c - w i * u') = s + w i * (u - u') by ring,
      show c + w i * u' + (s - c - w i * u') = s by ring] at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
  -- shifts are true periods
  have hperiod : ∀ u ∈ E, ∀ u' ∈ E, g u = g u' → w i * (u - u') ∈ periods g := by
    intro u hu u' hu' hgu
    have hess := essPeriod_of_shift hv hc.measurable (hshift u hu u' hu' hgu)
    have := (Continuous.ae_eq_iff_eq volume (by fun_prop) hc).1 hess
    exact fun z => congrFun this z
  -- local injectivity on `E`
  have hδ : 0 < ρ / |w i| := div_pos hρ (abs_pos.2 hi)
  refine injective_of_local hc (by rw [ae_iff]; exact hEc) hN hδ ?_
  intro u hu u' hu' hd hgu
  have h0 := hper _ (hperiod u hu u' hu' hgu) (by
    rw [abs_mul]
    calc |w i| * |u - u'| < |w i| * (ρ / |w i|) :=
          mul_lt_mul_of_pos_left hd (abs_pos.2 hi)
      _ = ρ := mul_div_cancel₀ _ (abs_ne_zero.2 hi))
  have := (mul_eq_zero.1 h0).resolve_left hi
  linarith [sub_eq_zero.1 this]

lemma measurable_Mt (hv : v ≠ 0) (g : ℝ → ℝ) (t : ℝ) : Measurable (Mt g v t) := by
  have h := (continuous_gaussianReal_apply hv {z | g z ≤ t}).measurable
  have : Mt g v t = fun s => ENNReal.ofReal (gaussianReal s v {z | g z ≤ t}).toReal := by
    funext s; rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
  rw [this]; exact ENNReal.measurable_ofReal.comp h

/-- **Ricky's Theorem 1, sufficiency.** If `g` is measurable and injective, or constant, the
Composite conditional CDF is (everywhere) a measurable function of `F = g ∘ H`. -/
theorem thm1_sufficiency (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Measurable g)
    (h : Function.Injective g ∨ ∃ a, ∀ z, g z = a) (w : Fin (k + 1) → ℝ) (c t : ℝ) :
    ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable q ∧
      ∀ z, Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z) := by
  rcases h with hinj | ⟨a, ha⟩
  · obtain ⟨ginv, hgm, hgi⟩ := (hg.measurableEmbedding hinj).exists_measurable_extend
      measurable_id (fun _ => ⟨0⟩)
    refine ⟨fun y => Mt g v t (c + w ⬝ᵥ (ginv ∘ y)), ?_, fun z => ?_⟩
    · have h1 : Measurable fun y : Fin (k + 1) → ℝ => ginv ∘ y :=
        measurable_pi_iff.2 fun l => hgm.comp (measurable_pi_apply l)
      have h2 : Measurable fun z : Fin (k + 1) → ℝ => c + w ⬝ᵥ z :=
        (Continuous.measurable (by fun_prop))
      exact (measurable_Mt hv g t).comp (h2.comp h1)
    · simp only
      rw [← Function.comp_assoc, hgi]; rfl
  · refine ⟨fun _ => Mt g v t c, measurable_const, fun z => ?_⟩
    simp only [Mt, ha]
    by_cases hat : a ≤ t
    · simp [hat]
    · simp [hat]

/-- **Ricky's Theorem 1** (factorised form, Lebesgue-a.e.). For continuous `g` with Lusin's
property (N) and two nonzero kriging weights: the Composite conditional CDF is, for every
threshold, a.e. a measurable function of the objective data **iff** `g` is injective or
constant. -/
theorem thm1_iff (hv : v ≠ 0) {g : ℝ → ℝ} (hc : Continuous g)
    (hN : ∀ s : Set ℝ, volume s = 0 → volume (g '' s) = 0)
    (w : Fin (k + 1) → ℝ) (c : ℝ) {i j : Fin (k + 1)} (hij : j ≠ i) (hi : w i ≠ 0)
    (hj : w j ≠ 0) :
    (∀ t : ℝ, ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable q ∧
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z))
      ↔ (Function.Injective g ∨ ∃ a, ∀ z, g z = a) := by
  constructor
  · intro h
    refine thm1_necessity hv hc hN w c hij hi hj fun t => ?_
    obtain ⟨q, -, hq⟩ := h t
    exact ⟨q, hq⟩
  · intro h t
    obtain ⟨q, hqm, hq⟩ := thm1_sufficiency hv hc.measurable h w c t
    exact ⟨q, hqm, ae_of_all _ hq⟩

/-- Differentiable functions `ℝ → ℝ` have Lusin's property (N). -/
theorem lusinN_of_differentiable {g : ℝ → ℝ} (hg : Differentiable ℝ g) (s : Set ℝ)
    (hs : volume s = 0) : volume (g '' s) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg.differentiableOn hs

/-- **Ricky's Theorem 1, as stated (differentiable `g`).** -/
theorem thm1_differentiable (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (w : Fin (k + 1) → ℝ) (c : ℝ) {i j : Fin (k + 1)} (hij : j ≠ i) (hi : w i ≠ 0)
    (hj : w j ≠ 0) :
    (∀ t : ℝ, ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable q ∧
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z))
      ↔ (Function.Injective g ∨ ∃ a, ∀ z, g z = a) :=
  thm1_iff hv hg.continuous (lusinN_of_differentiable hg) w c hij hi hj

end Thm1

end CompositeExt

#print axioms CompositeExt.ae_eq_of_gaussian_shift
#print axioms CompositeExt.essPeriod_of_shift
#print axioms CompositeExt.continuous_gaussianReal_apply
#print axioms CompositeExt.periods_isolated
#print axioms CompositeExt.injective_of_local
#print axioms CompositeExt.thm1_necessity
#print axioms CompositeExt.thm1_sufficiency
#print axioms CompositeExt.thm1_iff
#print axioms CompositeExt.thm1_differentiable
