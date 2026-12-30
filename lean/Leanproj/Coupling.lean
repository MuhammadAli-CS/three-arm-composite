/-
The coupling proof of the scalar converse, as printed in the paper: two random inputs with
densities, the same score and different predictions.
-/
import Leanproj.Extensions7
import Mathlib.MeasureTheory.Measure.Hausdorff

open MeasureTheory ProbabilityTheory Filter Topology Matrix Set
open scoped ENNReal NNReal

namespace CompositeExt

namespace Coupling

/-! ## Step 2: indistinguishable observations -/

/-- What Step 2 constructs: a pair `(U, U')` with `g(U) = g(U')`, `0 < |U - U'| < δ`, each with a
density. -/
def Pair (g : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ ν : Measure (ℝ × ℝ), ν ≠ 0 ∧ ν.map Prod.fst ≪ volume ∧ ν.map Prod.snd ≪ volume ∧
    ∀ᵐ p ∂ν, g p.1 = g p.2 ∧ p.1 ≠ p.2 ∧ |p.1 - p.2| < δ

/-- Case 1: `g` is constant on an interval. -/
lemma pair_of_flat {g : ℝ → ℝ} {a b c δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (h : ∀ z ∈ Ioo a b, g z = c) : Pair g δ := by
  set b' := min b (a + δ)
  have hb' : a < b' := lt_min hab (by linarith)
  set ρ := (volume : Measure ℝ).restrict (Ioo a b')
  refine ⟨ρ.prod ρ, ?_, ?_, ?_, ?_⟩
  · rw [← Measure.measure_univ_ne_zero, ← univ_prod_univ, Measure.prod_prod]
    have : ρ univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      simpa using hb'
    exact mul_ne_zero this this
  · rw [Measure.map_fst_prod]
    exact (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
  · rw [Measure.map_snd_prod]
    exact (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
  · have h1 : ∀ᵐ p ∂(ρ.prod ρ), p.1 ∈ Ioo a b' :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have h2 : ∀ᵐ p ∂(ρ.prod ρ), p.2 ∈ Ioo a b' :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    have h3 : ∀ᵐ p ∂(ρ.prod ρ), p.1 ≠ p.2 := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
        (measurableSet_eq_fun measurable_fst measurable_snd).compl
      refine (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun x => ?_)
      have := (Set.finite_singleton x).countable.ae_notMem ρ
      filter_upwards [this] with y hy
      exact fun h => hy h.symm
    filter_upwards [h1, h2, h3] with p p1 p2 p3
    have hb : b' ≤ b := min_le_left _ _
    have hd : b' ≤ a + δ := min_le_right _ _
    refine ⟨by rw [h _ ⟨p1.1, p1.2.trans_le hb⟩, h _ ⟨p2.1, p2.2.trans_le hb⟩], p3, ?_⟩
    rw [abs_lt]; constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]

/-- A kept value: the slope bound holds at `u` against every point of `[l, r]`. -/
def Kept (g : ℝ → ℝ) (l r : ℝ) (L : ℝ) (u : ℝ) : Prop := ∀ z ∈ Icc l r, |g z - g u| ≤ L * |z - u|

/-- For each fixed `u` some finite slope bound works. -/
lemma exists_slope {g : ℝ → ℝ} (hg : Differentiable ℝ g) (l r u : ℝ) :
    ∃ N : ℕ, Kept g l r N u := by
  -- near `u` by differentiability, away from `u` by boundedness
  obtain ⟨C, hC⟩ := ((hg u).isBigO_sub).bound
  obtain ⟨ε, hε, hC⟩ := Metric.eventually_nhds_iff.1 hC
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn
    (f := fun z => g z - g u) (hg.continuous.sub continuous_const).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge (max C (B / ε))
  refine ⟨N, fun z hz => ?_⟩
  by_cases h : dist z u < ε
  · have := hC h
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hN) (abs_nonneg _))
  · rw [not_lt, Real.dist_eq] at h
    have h1 := hB z hz
    rw [Real.norm_eq_abs] at h1
    have h2 : B ≤ N * ε := by
      have := (le_max_right C (B / ε)).trans hN
      rwa [div_le_iff₀ hε] at this
    calc _ ≤ B := h1
      _ ≤ N * ε := h2
      _ ≤ N * |z - u| := by gcongr

/-- **The density step.** If a selection `s` of solutions of `g(z) = y` satisfies the slope bound
for every `y ∈ E`, then `s` pulls null sets back to null sets. -/
lemma null_of_kept {g : ℝ → ℝ} {l r : ℝ} {L : ℝ} (hL : 0 ≤ L) {E : Set ℝ} {s : ℝ → ℝ}
    (hs : ∀ y ∈ E, s y ∈ Icc l r ∧ g (s y) = y ∧ Kept g l r L (s y)) {N : Set ℝ}
    (hN : volume N = 0) : volume (E ∩ s ⁻¹' N) = 0 := by
  have hsub : E ∩ s ⁻¹' N ⊆ g '' (N ∩ s '' E) := by
    rintro y ⟨hy, hyN⟩
    exact ⟨s y, ⟨hyN, y, hy, rfl⟩, (hs y hy).2.1⟩
  have hlip : LipschitzOnWith ⟨L, hL⟩ g (N ∩ s '' E) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro x ⟨-, y, hy, rfl⟩ x' ⟨-, y', hy', rfl⟩
    rw [Real.dist_eq, Real.dist_eq]
    exact (hs y' hy').2.2 _ (hs y hy).1
  refine measure_mono_null hsub ?_
  have h := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real] at h
  have h0 : volume (N ∩ s '' E) = 0 := measure_mono_null inter_subset_left hN
  rw [h0, mul_zero] at h
  exact le_antisymm h bot_le

/-- Case 2: a fold. `g` has a strict peak over `[l, r]` at `m`. -/
lemma pair_of_fold {g : ℝ → ℝ} (hg : Differentiable ℝ g) {l m r δ : ℝ} (hlm : l < m) (hmr : m < r)
    (hlr : r - l < δ) (h1 : g l < g m) (h2 : g r < g m) : Pair g δ := by
  have hc := hg.continuous
  set β := max (g l) (g r) with hβ
  have hβm : β < g m := max_lt h1 h2
  set B := Ioo β (g m) with hB
  -- solutions of `g z = y` on either side of the peak
  have sol : ∀ y ∈ B, (∃ z ∈ Ioo l m, g z = y) ∧ ∃ z ∈ Ioo m r, g z = y := by
    intro y hy
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Ioo hlm.le hc.continuousOn
      ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩
    obtain ⟨v, hv, hgv⟩ := intermediate_value_Ioo' hmr.le hc.continuousOn
      ⟨(le_max_right _ _).trans_lt hy.1, hy.2⟩
    exact ⟨⟨u, hu, hgu⟩, v, hv, hgv⟩
  let Sol : ℝ → Set ℝ := fun y => Icc l r ∩ g ⁻¹' {y}
  have cS : ∀ y, IsCompact (Sol y) := fun y =>
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have nS : ∀ y ∈ B, (Sol y).Nonempty := fun y hy => by
    obtain ⟨z, hz, e⟩ := (sol y hy).1
    exact ⟨z, ⟨hz.1.le, (hz.2.trans hmr).le⟩, e⟩
  let U : ℝ → ℝ := fun y => sInf (Sol y)
  let V : ℝ → ℝ := fun y => sSup (Sol y)
  have hU : ∀ y ∈ B, U y ∈ Sol y := fun y hy => (cS y).sInf_mem (nS y hy)
  have hV : ∀ y ∈ B, V y ∈ Sol y := fun y hy => (cS y).sSup_mem (nS y hy)
  have hUm : ∀ y ∈ B, U y < m := fun y hy => by
    obtain ⟨z, hz, e⟩ := (sol y hy).1
    exact (csInf_le (cS y).bddBelow ⟨⟨hz.1.le, (hz.2.trans hmr).le⟩, e⟩).trans_lt hz.2
  have hVm : ∀ y ∈ B, m < V y := fun y hy => by
    obtain ⟨z, hz, e⟩ := (sol y hy).2
    exact hz.1.trans_le (le_csSup (cS y).bddAbove ⟨⟨(hlm.trans hz.1).le, hz.2.le⟩, e⟩)
  -- the two selections are measurable on `B`
  have mU : ∀ c, MeasurableSet (B ∩ {y | U y ≤ c}) := by
    intro c
    have : B ∩ {y | U y ≤ c} = B ∩ g '' (Icc l r ∩ Iic c) := by
      ext y; constructor
      · rintro ⟨hy, h⟩; exact ⟨hy, U y, ⟨(hU y hy).1, h⟩, (hU y hy).2⟩
      · rintro ⟨hy, z, hz, e⟩
        exact ⟨hy, (csInf_le (cS y).bddBelow ⟨hz.1, e⟩).trans hz.2⟩
    rw [this]
    exact measurableSet_Ioo.inter
      ((isCompact_Icc.inter_right isClosed_Iic).image hc).isClosed.measurableSet
  have mV : ∀ c, MeasurableSet (B ∩ {y | c ≤ V y}) := by
    intro c
    have : B ∩ {y | c ≤ V y} = B ∩ g '' (Icc l r ∩ Ici c) := by
      ext y; constructor
      · rintro ⟨hy, h⟩; exact ⟨hy, V y, ⟨(hV y hy).1, h⟩, (hV y hy).2⟩
      · rintro ⟨hy, z, hz, e⟩
        exact ⟨hy, le_trans hz.2 (le_csSup (cS y).bddAbove ⟨hz.1, e⟩)⟩
    rw [this]
    exact measurableSet_Ioo.inter
      ((isCompact_Icc.inter_right isClosed_Ici).image hc).isClosed.measurableSet
  let U' : ℝ → ℝ := B.indicator U
  let V' : ℝ → ℝ := B.indicator V
  have ind_meas : ∀ {f : ℝ → ℝ}, (∀ c, MeasurableSet (B ∩ {y | f y ≤ c})) →
      Measurable (B.indicator f) := by
    intro f hf
    refine measurable_of_Iic fun c => ?_
    have : B.indicator f ⁻¹' Iic c = (B ∩ {y | f y ≤ c}) ∪ (Bᶜ ∩ {_y | (0 : ℝ) ≤ c}) := by
      ext y; by_cases h : y ∈ B <;> simp [h]
    rw [this]
    exact (hf c).union (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
  have mU' : Measurable U' := ind_meas mU
  have mV' : Measurable V' := by
    have h := ind_meas (f := fun y => -V y) fun c => by
      have e : B ∩ {y | -V y ≤ c} = B ∩ {y | -c ≤ V y} := by
        ext y; simp only [mem_inter_iff, mem_setOf_eq, neg_le]
      rw [e]; exact mV _
    have e : V' = fun y => -(B.indicator (fun y => -V y) y) := by
      ext y; by_cases h : y ∈ B <;> simp [V', h]
    rw [e]; exact h.neg
  -- keep the pairs with slope bound `N`
  let E : ℕ → Set ℝ := fun N => {y ∈ B | Kept g l r N (U y) ∧ Kept g l r N (V y)}
  have mono : ∀ {N N' : ℕ} {u : ℝ}, N ≤ N' → Kept g l r N u → Kept g l r N' u := by
    intro N N' u h hk z hz
    exact (hk z hz).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abs_nonneg _))
  have cover : B ⊆ ⋃ N, E N := by
    intro y hy
    obtain ⟨N1, k1⟩ := exists_slope hg l r (U y)
    obtain ⟨N2, k2⟩ := exists_slope hg l r (V y)
    exact mem_iUnion.2 ⟨max N1 N2, hy, mono (le_max_left _ _) k1, mono (le_max_right _ _) k2⟩
  -- the slope condition is a countable one, so `E N` is measurable
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (Icc l r)
  have kept_iff : ∀ (N : ℕ) (u : ℝ),
      Kept g l r N u ↔ ∀ z ∈ Q, |g (z : ℝ) - g u| ≤ N * |(z : ℝ) - u| := by
    intro N u
    constructor
    · intro h z _; exact h z z.2
    · intro h z hz
      have hcl : IsClosed {z : Icc l r | |g (z : ℝ) - g u| ≤ N * |(z : ℝ) - u|} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have := hcl.closure_subset_iff.2 (fun z hz => h z hz)
      rw [hQd.closure_eq] at this
      exact this (mem_univ (⟨z, hz⟩ : Icc l r))
  have mE : ∀ N, MeasurableSet (E N) := by
    intro N
    have : E N = B ∩ ⋂ z ∈ Q, ({y | |g (z : ℝ) - g (U' y)| ≤ N * |(z : ℝ) - U' y|} ∩
        {y | |g (z : ℝ) - g (V' y)| ≤ N * |(z : ℝ) - V' y|}) := by
      ext y
      simp only [E, mem_setOf_eq, mem_inter_iff, mem_iInter, kept_iff]
      refine and_congr_right fun hy => ?_
      simp only [U', V', indicator_of_mem hy]
      exact ⟨fun h z hz => ⟨h.1 z hz, h.2 z hz⟩, fun h =>
        ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩⟩
    rw [this]
    have mg := hc.measurable
    exact measurableSet_Ioo.inter (MeasurableSet.biInter hQc fun z _ =>
      (measurableSet_le (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop)))
  -- one of them has positive probability
  obtain ⟨N, hNpos⟩ : ∃ N, volume (E N) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 : volume B = 0 := measure_mono_null cover (measure_iUnion_null hcon)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hEB : ∀ y ∈ E N, y ∈ B := fun y h => h.1
  have mUV : Measurable fun y => (U' y, V' y) := mU'.prodMk mV'
  refine ⟨(volume.restrict (E N)).map fun y => (U' y, V' y), ?_, ?_, ?_, ?_⟩
  · intro h
    rw [Measure.map_eq_zero_iff mUV.aemeasurable, Measure.restrict_eq_zero] at h
    exact hNpos h
  · rw [Measure.map_map measurable_fst mUV]
    refine Measure.AbsolutelyContinuous.mk fun S mS hS => ?_
    rw [Measure.map_apply (measurable_fst.comp mUV) mS,
      Measure.restrict_apply ((measurable_fst.comp mUV) mS), inter_comm]
    refine null_of_kept (g := g) (l := l) (r := r) (Nat.cast_nonneg N) (fun y hy => ?_) hS
    simp only [Function.comp, U', indicator_of_mem (hEB y hy)]
    exact ⟨(hU y hy.1).1, (hU y hy.1).2, hy.2.1⟩
  · rw [Measure.map_map measurable_snd mUV]
    refine Measure.AbsolutelyContinuous.mk fun S mS hS => ?_
    rw [Measure.map_apply (measurable_snd.comp mUV) mS,
      Measure.restrict_apply ((measurable_snd.comp mUV) mS), inter_comm]
    refine null_of_kept (g := g) (l := l) (r := r) (Nat.cast_nonneg N) (fun y hy => ?_) hS
    simp only [Function.comp, V', indicator_of_mem (hEB y hy)]
    exact ⟨(hV y hy.1).1, (hV y hy.1).2, hy.2.2⟩
  · have hS : MeasurableSet {p : ℝ × ℝ | g p.1 = g p.2 ∧ p.1 ≠ p.2 ∧ |p.1 - p.2| < δ} := by
      have mg := hc.measurable
      exact (measurableSet_eq_fun (mg.comp measurable_fst) (mg.comp measurable_snd)).inter
        ((measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
          (measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const))
    rw [ae_map_iff mUV.aemeasurable hS]
    filter_upwards [ae_restrict_mem (mE N)] with y hy
    have hyB := hEB y hy
    simp only [U', V', indicator_of_mem hyB]
    have a := hUm y hyB
    have b := hVm y hyB
    have c := (hU y hyB).1.1
    have d := (hV y hyB).1.2
    refine ⟨((hU y hyB).2 : g _ = y).trans ((hV y hyB).2 : g _ = y).symm, (a.trans b).ne, ?_⟩
    rw [abs_lt]; constructor <;> linarith

/-- **Step 2.** A differentiable `g` that is not injective admits such pairs for every `δ`. -/
theorem pair_exists {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hni : ¬ Function.Injective g) {δ : ℝ}
    (hδ : 0 < δ) : Pair g δ := by
  by_cases hflat : ∃ a b c, a < b ∧ ∀ z ∈ Ioo a b, g z = c
  · obtain ⟨a, b, c, hab, h⟩ := hflat
    exact pair_of_flat hab hδ h
  push_neg at hflat
  have hc := hg.continuous
  -- near an interior maximum
  have peak : ∀ {f : ℝ → ℝ}, Differentiable ℝ f →
      (∀ a b c, a < b → ∃ z ∈ Ioo a b, f z ≠ c) → ∀ {a m b : ℝ}, a < m → m < b →
      (∀ z ∈ Icc a b, f z ≤ f m) → Pair f δ := by
    intro f hf hfl a m b ham hmb hmax
    obtain ⟨l, hl, hgl⟩ := hfl (max a (m - δ / 2)) m (f m) (max_lt ham (by linarith))
    obtain ⟨r, hr, hgr⟩ := hfl m (min b (m + δ / 2)) (f m) (lt_min hmb (by linarith))
    have l1 := (le_max_left _ _).trans_lt hl.1
    have l2 := (le_max_right _ _).trans_lt hl.1
    have r1 := hr.2.trans_le (min_le_left _ _)
    have r2 := hr.2.trans_le (min_le_right _ _)
    refine pair_of_fold hf hl.2 hr.1 (by linarith) ?_ ?_
    · exact lt_of_le_of_ne (hmax l ⟨l1.le, (hl.2.trans hmb).le⟩) hgl
    · exact lt_of_le_of_ne (hmax r ⟨(ham.trans hr.1).le, r1.le⟩) hgr
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨M, hM, hMmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlt.le) hc.continuousOn
  obtain ⟨m, hm, hmmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) hc.continuousOn
  by_cases h1 : g a < g M
  · have hMa : a < M := lt_of_le_of_ne hM.1 (by rintro rfl; exact lt_irrefl _ h1)
    have hMb : M < b := lt_of_le_of_ne hM.2 (by rintro rfl; rw [hab] at h1; exact lt_irrefl _ h1)
    exact peak hg hflat hMa hMb fun z hz => hMmax hz
  by_cases h2 : g m < g a
  · -- a minimum: replace `g` by `-g`
    have hma : a < m := lt_of_le_of_ne hm.1 (by rintro rfl; exact lt_irrefl _ h2)
    have hmb : m < b := lt_of_le_of_ne hm.2 (by rintro rfl; rw [hab] at h2; exact lt_irrefl _ h2)
    obtain ⟨ν, n0, n1, n2, n3⟩ := peak (f := fun z => -g z) hg.neg (fun a b c h => by
      obtain ⟨z, hz, h⟩ := hflat a b (-c) h
      exact ⟨z, hz, fun e => h (by linarith)⟩) hma hmb fun z hz => neg_le_neg (hmmin hz)
    refine ⟨ν, n0, n1, n2, ?_⟩
    filter_upwards [n3] with p hp
    exact ⟨neg_injective hp.1, hp.2⟩
  · push_neg at h1 h2
    obtain ⟨z, hz, h⟩ := hflat a b (g a) hlt
    exact absurd (le_antisymm ((hMmax (Ioo_subset_Icc_self hz)).trans h1)
      (h2.trans (hmmin (Ioo_subset_Icc_self hz)))) h

/-! ## Step 1: a prediction that changes with the posterior mean -/

/-- `M_t` is infinitely differentiable (here: once, with a continuous derivative). -/
lemma contDiff_M {v : ℝ≥0} (hv : v ≠ 0) (S : Set ℝ) :
    ContDiff ℝ 1 fun s => (gaussianReal s v S).toReal := by
  simp_rw [gaussianReal_apply_toReal hv]
  have hset : integrableExpSet id ((gaussianReal 0 v).restrict S) = univ := by
    ext t; simpa [integrableExpSet] using integrable_exp_restrict (v := v) S t
  have h : ContDiff ℝ 1 (mgf id ((gaussianReal 0 v).restrict S)) := by
    have := analyticOnNhd_mgf (X := id) (μ := (gaussianReal 0 v).restrict S)
    rw [hset, interior_univ] at this
    exact contDiffOn_univ.1 (this.contDiffOn uniqueDiffOn_univ)
  exact (Real.contDiff_exp.comp (by fun_prop)).mul (h.comp (by fun_prop))

/-- `M_t` is strictly monotone on some interval, for a threshold strictly between two values. -/
lemma exists_monotone {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → ℝ} (hc : Continuous g) {x y t : ℝ}
    (h1 : g x < t) (h2 : t < g y) :
    ∃ a b, a < b ∧ InjOn (fun s => (Mt g v t s).toReal) (Ioo a b) := by
  set A := {z | g z ≤ t} with hA
  have mA : MeasurableSet A := measurableSet_le hc.measurable measurable_const
  set M : ℝ → ℝ := fun s => (gaussianReal s v A).toReal with hM
  have hC : ContDiff ℝ 1 M := contDiff_M hv A
  -- not constant
  have hnc : ∃ s, deriv M s ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hconst := is_const_of_deriv_eq_zero (hC.differentiable one_ne_zero) hcon
    -- then `A` is invariant under every shift, up to null sets
    have hshift : ∀ d : ℝ, {z | z + d ∈ A} =ᵐ[volume] A := by
      intro d
      refine ae_eq_of_gaussian_shift hv ((measurable_add_const d) mA) mA fun s => ?_
      have h3 : gaussianReal s v {z | z + d ∈ A} = gaussianReal (s + d) v A := by
        rw [← gaussianReal_map_add_const, Measure.map_apply (measurable_add_const d) mA]; rfl
      rw [h3]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
        (hconst _ _)
    have hO : IsOpen ({z | g z < t} ∩ {z | t < g (z + (y - x))}) :=
      (isOpen_lt hc continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
    have hne : ({z | g z < t} ∩ {z | t < g (z + (y - x))}).Nonempty :=
      ⟨x, h1, by simpa using h2⟩
    have hpos := hO.measure_pos volume hne
    have hz : ∀ᵐ z ∂(volume : Measure ℝ), z ∉ {z | g z < t} ∩ {z | t < g (z + (y - x))} := by
      filter_upwards [hshift (y - x)] with z hz ⟨a, b⟩
      have hz : g (z + (y - x)) ≤ t ↔ g z ≤ t := by
        exact hz
      have a : g z < t := a
      have b : t < g (z + (y - x)) := b
      exact absurd (hz.mpr a.le) (not_le.2 b)
    rw [ae_iff] at hz
    simp only [not_not] at hz
    exact hpos.ne' hz
  obtain ⟨s, hs⟩ := hnc
  have hcd : Continuous (deriv M) := hC.continuous_deriv le_rfl
  have key : ∀ {K : ℝ → ℝ}, Continuous K → Continuous (deriv K) → 0 < deriv K s →
      ∃ a b, a < b ∧ InjOn K (Ioo a b) := by
    intro K hK hK' h0
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hK'.continuousAt.eventually (lt_mem_nhds h0))
    refine ⟨s - ε, s + ε, by linarith, StrictMonoOn.injOn ?_⟩
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hK.continuousOn fun z hz => ?_
    rw [interior_Ioo] at hz
    exact hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
  rcases lt_or_gt_of_ne hs with h | h
  · obtain ⟨a, b, hab, hi⟩ := key (K := fun s => -M s) hC.continuous.neg
      (by simpa [deriv.fun_neg] using hcd.neg) (by simpa [deriv.fun_neg] using h)
    exact ⟨a, b, hab, fun p hp q hq e => hi hp hq (congrArg Neg.neg e)⟩
  · exact key hC.continuous hcd h

/-! ## Step 3: the contradiction -/

/-- **The printed proof of the forward direction.** -/
theorem necessity {v : ℝ≥0} {k : ℕ} (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (w : Fin (k + 1) → ℝ) (c : ℝ) {i j : Fin (k + 1)} (hij : j ≠ i) (hi : w i ≠ 0) (hj : w j ≠ 0)
    (hfact : ∀ t : ℝ, ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞,
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z)) :
    Function.Injective g ∨ ∃ a, ∀ z, g z = a := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hni, hnc⟩ := hcon
  obtain ⟨x, y, hxy⟩ : ∃ x y, g x < g y := by
    obtain ⟨z, hz⟩ := hnc (g 0)
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, h⟩
  obtain ⟨t, ht1, ht2⟩ := exists_between hxy
  obtain ⟨a, b, hab, hinj⟩ := exists_monotone hv hg.continuous ht1 ht2
  have hwi := abs_pos.2 hi
  obtain ⟨ν, hν0, hν1, hν2, hνp⟩ := pair_exists hg hni (δ := (b - a) / |w i|)
    (div_pos (by linarith) hwi)
  obtain ⟨q, hq⟩ := hfact t
  -- `Z` and `Z'`: coordinate `i` is `U` or `U'`, the others are shared
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) i
  rw [← volume_pi, ← volume_pi] at hmp
  have hsymm : ∀ p : ℝ × (Fin k → ℝ), e.symm p = Fin.insertNth i p.1 p.2 := fun p => rfl
  have hae := Measure.ae_ae_of_ae_prod (hmp.symm.quasiMeasurePreserving.ae hq)
  have hZ := ae_of_ae_map measurable_fst.aemeasurable (hν1.ae_le hae)
  have hZ' := ae_of_ae_map measurable_snd.aemeasurable (hν2.ae_le hae)
  have hnb : (ae ν).NeBot := ae_neBot.2 hν0
  obtain ⟨⟨u, u'⟩, h1, h2, hgu, hne, hd⟩ := (hZ.and (hZ'.and hνp)).exists
  have h1 : ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)),
      Mt g v t (c + w ⬝ᵥ (Fin.insertNth i u y : Fin (k + 1) → ℝ))
        = q (g ∘ (Fin.insertNth i u y : Fin (k + 1) → ℝ)) := h1
  have h2 : ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)),
      Mt g v t (c + w ⬝ᵥ (Fin.insertNth i u' y : Fin (k + 1) → ℝ))
        = q (g ∘ (Fin.insertNth i u' y : Fin (k + 1) → ℝ)) := h2
  simp only [dot_insertNth] at h1 h2
  -- the two predictions agree for almost every choice of the other coordinates
  have hagree : ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)),
      Mt g v t (c + (w i * u + ∑ l, w (i.succAbove l) * y l))
        = Mt g v t (c + (w i * u' + ∑ l, w (i.succAbove l) * y l)) := by
    filter_upwards [h1, h2] with y y1 y2
    rw [y1, y2, comp_insertNth_eq i hgu y]
  -- but with positive probability both means lie in the interval where `M_t` is one-to-one
  set O : Set (Fin k → ℝ) := {y | c + (w i * u + ∑ l, w (i.succAbove l) * y l) ∈ Ioo a b ∧
    c + (w i * u' + ∑ l, w (i.succAbove l) * y l) ∈ Ioo a b}
  have hO : IsOpen O := (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hdist : |w i * u - w i * u'| < b - a := by
    rw [← mul_sub, abs_mul]
    calc |w i| * |u - u'| < |w i| * ((b - a) / |w i|) := by gcongr
      _ = b - a := mul_div_cancel₀ _ hwi.ne'
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij
  have hOne : O.Nonempty := by
    refine ⟨Pi.single j' (((a + b) / 2 - c - (w i * u + w i * u') / 2) / w j), ?_⟩
    have hL : ∑ l, w (i.succAbove l) * (Pi.single j'
        (((a + b) / 2 - c - (w i * u + w i * u') / 2) / w j) : Fin k → ℝ) l
        = (a + b) / 2 - c - (w i * u + w i * u') / 2 := by
      rw [Finset.sum_eq_single j' (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, hj']
      field_simp
    simp only [O, mem_setOf_eq, hL]
    obtain ⟨d1, d2⟩ := abs_lt.1 hdist
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpos := hO.measure_pos volume hOne
  have hzero : volume O = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hagree)
    intro heq
    have := hinj hy.1 hy.2 (congrArg ENNReal.toReal heq)
    have h3 : w i * (u - u') = 0 := by linarith
    exact hne (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hi))
  exact hpos.ne' hzero

end Coupling

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {k : ℕ}

/-- **Theorem 3, forward direction, by the printed coupling proof**, from the joint Gaussian law
of `(h(x₁), …, h(xₙ), h(x))`: equal posteriors force a differentiable `g` to be injective or
constant. -/
theorem converse_by_coupling {H : Fin (k + 1) → Ω → ℝ} {Y : Ω → ℝ}
    (hHm : ∀ i, Measurable (H i)) (hYm : Measurable Y)
    (hG : HasGaussianLaw (fun ω => (fun i => H i ω, Y ω)) μ)
    (hK : (Matrix.of fun i j => cov[H i, H j; μ]).PosDef)
    {w : Fin (k + 1) → ℝ}
    (hw : w = (Matrix.of fun i j => cov[H i, H j; μ])⁻¹ *ᵥ (fun j => cov[H j, Y; μ]))
    (hv : (Var[fun ω => Y ω - ∑ i, w i * H i ω; μ]).toNNReal ≠ 0)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {i j : Fin (k + 1)} (hij : j ≠ i) (hi : w i ≠ 0) (hj : w j ≠ 0) :
    (∀ t : ℝ,
      μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => g (H i ω)) inferInstance] =ᵐ[μ]
        μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => H i ω) inferInstance])
      → (Function.Injective g ∨ ∃ a, ∀ z, g z = a) := by
  have hc := hg.continuous
  have hP : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  obtain ⟨-, -, -, hlaw, hcond⟩ := gp_conditioning hHm hYm hG ((Matrix.isUnit_iff_isUnit_det _).1 hK.isUnit)
  rw [← hw] at hlaw hcond
  set ε := fun ω => Y ω - ∑ i, w i * H i ω
  set v := (Var[ε; μ]).toNNReal
  set mε := μ[ε]
  set Hv : Ω → Fin (k + 1) → ℝ := fun ω i => H i ω
  have hHv : Measurable Hv := measurable_pi_iff.2 hHm
  set Gm : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun z => g ∘ z
  have hGm : Measurable Gm := measurable_pi_iff.2 fun l => hc.measurable.comp (measurable_pi_apply l)
  have hgm : Measurable g := hc.measurable
  -- the `H`-conditional CDF
  have hΦ : ∀ t : ℝ, μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap Hv inferInstance] =ᵐ[μ]
        fun ω => (Mt g v t (mε + w ⬝ᵥ Hv ω)).toReal := by
    intro t
    have hφ : Measurable ({z | g z ≤ t}.indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator (measurableSet_le hgm measurable_const)
    have h := hcond _ hφ 1 fun x => by
      by_cases hx : x ∈ {z | g z ≤ t} <;> simp [Set.indicator, hx]
    have hfun : (fun ω => {z | g z ≤ t}.indicator (fun _ => (1 : ℝ)) (Y ω))
        = {ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) := by
      funext ω; simp [Set.indicator]
    rw [hfun] at h
    refine h.trans (ae_of_all _ fun ω => ?_)
    simp only
    rw [hlaw, integral_indicator_shift hgm]
    simp only [dotProduct, Hv]
  have hint : ∀ t : ℝ, Integrable ({ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ))) μ :=
    fun t => (integrable_const (1 : ℝ)).indicator
      (measurableSet_le (hgm.comp hYm) measurable_const)
  have hbridge := fun t => condExp_eq_iff_factor (μ := μ) hHv hGm (hint t) (hΦ t)
  have hcomp : (Gm ∘ Hv) = fun ω i => g (H i ω) := rfl
  simp_rw [hcomp] at hbridge
  have hMm : ∀ t, Measurable fun z : Fin (k + 1) → ℝ => (Mt g v t (mε + w ⬝ᵥ z)).toReal :=
    fun t => (measurable_Mt hv g t).ennreal_toReal.comp (Continuous.measurable (by fun_prop))
  intro h
  refine Coupling.necessity hv hg w mε hij hi hj fun t => ?_
  obtain ⟨q, hq, hqe⟩ := (hbridge t).1 (h t)
  refine ⟨fun y => ENNReal.ofReal (q y), ?_⟩
  have hset : MeasurableSet {z : Fin (k + 1) → ℝ |
      (Mt g v t (mε + w ⬝ᵥ z)).toReal = q (Gm z)} :=
    measurableSet_eq_fun (hMm t) (hq.comp hGm)
  have hlawae := (ae_map_iff hHv.aemeasurable hset).2 hqe
  have hvol := (volume_ac_law (hG.fst) (by simpa using hK)).ae_le hlawae
  filter_upwards [hvol] with z hz
  have hne : Mt g v t (mε + w ⬝ᵥ z) ≠ ⊤ := measure_ne_top _ _
  rw [← hz, ENNReal.ofReal_toReal hne]

end CompositeExt

#print axioms CompositeExt.Coupling.pair_exists
#print axioms CompositeExt.Coupling.necessity
#print axioms CompositeExt.converse_by_coupling
