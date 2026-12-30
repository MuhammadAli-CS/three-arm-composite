/-
Vector-valued intermediates (note/vector/vector_theory.tex), deterministic part of Theorem 1.
If equal scores force the prediction to move by a period of `g`, then `g` is an injective
function of one linear combination `⟪a, y⟫`, and the weight matrices do not mix `a` with the
directions that `g` ignores.
-/
import Leanproj.Extensions6

set_option linter.unusedSectionVars false

open MeasureTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace VectorH

/-- Two disjointness-type facts cannot hold together: uncountably many curves `G t`, each
injective almost everywhere and with pairwise disjoint images (up to the bad sets). -/
theorem no_injective_family {G : ℝ → ℝ → ℝ} {η : ℝ} (hη : 0 < η) (B : ℝ → Set ℝ) (T : Set ℝ)
    (hT : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ T)
    (hc : ∀ t, Continuous (G t))
    (hN : ∀ t, ∀ s : Set ℝ, volume s = 0 → volume (G t '' s) = 0)
    (hB : ∀ t ∈ T, volume (B t)ᶜ = 0)
    (hinj : ∀ t ∈ T ∩ Ioo 0 η, ∀ t' ∈ T ∩ Ioo 0 η, ∀ s ∈ B t ∩ Ioo 0 η, ∀ s' ∈ B t' ∩ Ioo 0 η,
      G t s = G t' s' → t = t' ∧ s = s') : False := by
  have hTc : volume Tᶜ = 0 := by rwa [ae_iff] at hT
  -- every good curve covers an open interval using parameters in `(0, η)`
  have hcov : ∀ t ∈ T ∩ Ioo 0 η, ∃ r : ℚ, ∃ a b : ℝ, a < r ∧ (r : ℝ) < b ∧
      Ioo a b ⊆ G t '' Ioo 0 η := by
    intro t ht
    have hpos : 0 < volume (Ioo 0 η ∩ B t) := by
      rw [measure_inter_conull (hB t ht.1), Real.volume_Ioo]; simpa using hη
    obtain ⟨p, hp, q, hq, hpq⟩ := CompositeExt.exists_ne_of_measure_pos hpos
    have hne : G t p ≠ G t q := fun h =>
      hpq (hinj t ht t ht p ⟨hp.2, hp.1⟩ q ⟨hq.2, hq.1⟩ h).2
    have key : ∀ p ∈ Ioo 0 η, ∀ q ∈ Ioo 0 η, G t p < G t q →
        ∃ r : ℚ, ∃ a b : ℝ, a < r ∧ (r : ℝ) < b ∧ Ioo a b ⊆ G t '' Ioo 0 η := by
      intro p hp q hq hlt
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn hlt
      refine ⟨r, _, _, h1, h2, ?_⟩
      have hsub := intermediate_value_uIcc (a := p) (b := q) (hc t).continuousOn
      intro y hy
      have hy' : y ∈ uIcc (G t p) (G t q) := by
        rw [uIcc_of_le hlt.le]; exact ⟨hy.1.le, hy.2.le⟩
      obtain ⟨z, hz, rfl⟩ := hsub hy'
      exact ⟨z, (ordConnected_Ioo.uIcc_subset hp hq) hz, rfl⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact key p hp.1 q hq.1 h
    · exact key q hq.1 p hp.1 h
  choose! r a b har hrb hsub using hcov
  -- two different good curves share a rational level
  have hunc : ¬ (T ∩ Ioo 0 η).Countable := by
    intro hcount
    have h0 := hcount.measure_zero (volume : Measure ℝ)
    rw [inter_comm, measure_inter_conull hTc, Real.volume_Ioo] at h0
    simp at h0; linarith
  have : ∃ t ∈ T ∩ Ioo 0 η, ∃ t' ∈ T ∩ Ioo 0 η, t ≠ t' ∧ r t = r t' := by
    by_contra hcon
    push Not at hcon
    apply hunc
    have : InjOn r (T ∩ Ioo 0 η) := fun t ht t' ht' h => by
      by_contra hne; exact hcon t ht t' ht' hne h
    exact MapsTo.countable_of_injOn (mapsTo_univ _ _) this countable_univ
  obtain ⟨t, ht, t', ht', hne, hr⟩ := this
  have hI : 0 < volume (Ioo (max (a t) (a t')) (min (b t) (b t'))) := by
    rw [Real.volume_Ioo]
    simp only [ENNReal.ofReal_pos, sub_pos]
    have h1 := har t ht; have h2 := hrb t ht; have h3 := har t' ht'; have h4 := hrb t' ht'
    rw [← hr] at h3 h4
    exact (max_lt h1 h3).trans (lt_min h2 h4)
  have hbad : volume (G t '' (B t)ᶜ ∪ G t' '' (B t')ᶜ) = 0 :=
    measure_union_null (hN t _ (hB t ht.1)) (hN t' _ (hB t' ht'.1))
  obtain ⟨y, hy, hyb⟩ : ∃ y ∈ Ioo (max (a t) (a t')) (min (b t) (b t')),
      y ∉ G t '' (B t)ᶜ ∪ G t' '' (B t')ᶜ := by
    by_contra h
    push Not at h
    exact absurd (measure_mono_null h hbad) hI.ne'
  obtain ⟨s, hs, hsy⟩ := hsub t ht
    ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩
  obtain ⟨s', hs', hsy'⟩ := hsub t' ht'
    ⟨(le_max_right _ _).trans_lt hy.1, hy.2.trans_le (min_le_right _ _)⟩
  have hsB : s ∈ B t := by
    by_contra h; exact hyb (Or.inl ⟨s, h, hsy⟩)
  have hsB' : s' ∈ B t' := by
    by_contra h; exact hyb (Or.inr ⟨s', h, hsy'⟩)
  exact hne (hinj t ht t' ht' s ⟨hsB, hs⟩ s' ⟨hsB', hs'⟩ (hsy.trans hsy'.symm)).1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Periods of `g`. -/
def periods (g : E → ℝ) : AddSubgroup E where
  carrier := {d | ∀ z, g (z + d) = g z}
  zero_mem' := by simp
  add_mem' {a b} ha hb z := by rw [← add_assoc, hb, ha]
  neg_mem' {a} ha z := by
    have := ha (z + -a)
    rw [neg_add_cancel_right] at this
    exact this.symm

/-- The directions along which `g` is constant. -/
def flat (g : E → ℝ) : Submodule ℝ E where
  carrier := {l | ∀ t : ℝ, t • l ∈ periods g}
  zero_mem' t := by simp [(periods g).zero_mem]
  add_mem' {a b} ha hb t := by rw [smul_add]; exact (periods g).add_mem (ha t) (hb t)
  smul_mem' c x hx t := by rw [smul_smul]; exact hx _

lemma flat_le {g : E → ℝ} {l : E} (h : l ∈ flat g) : l ∈ periods g := by
  simpa using h 1

lemma isClosed_periods {g : E → ℝ} (hc : Continuous g) : IsClosed (periods g : Set E) := by
  have : (periods g : Set E) = ⋂ z, {d | g (z + d) = g z} := by
    ext d; simp [periods]
  rw [this]
  exact isClosed_iInter fun z => isClosed_eq (by fun_prop) continuous_const

variable [FiniteDimensional ℝ E]

/-- Short periods are flat directions. -/
theorem short_period {g : E → ℝ} (hc : Continuous g) :
    ∃ ρ > 0, ∀ d ∈ periods g, ‖d‖ < ρ → d ∈ flat g := by
  by_contra hcon
  push Not at hcon
  -- it is enough to look at periods orthogonal to the flat directions
  have hcon' : ∀ n : ℕ, ∃ d ∈ periods g, d ∈ (flat g)ᗮ ∧ d ≠ 0 ∧ ‖d‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨d, hd, hlt, hnot⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    set p : E := (flat g).starProjection d
    have hp : p ∈ flat g := Submodule.starProjection_apply_mem _ _
    have horth : d - p ∈ (flat g)ᗮ := Submodule.sub_starProjection_mem_orthogonal d
    refine ⟨d - p, (periods g).sub_mem hd (flat_le hp), horth, ?_, ?_⟩
    · intro h0; exact hnot (by rw [sub_eq_zero.1 h0]; exact hp)
    · refine lt_of_le_of_lt ?_ hlt
      have h1 : ⟪d - p, p⟫ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 horth p hp
      have h2 : ‖d‖ ^ 2 = ‖d - p‖ ^ 2 + ‖p‖ ^ 2 := by
        have := norm_add_sq_real (d - p) p
        rw [h1, sub_add_cancel] at this; linarith
      nlinarith [norm_nonneg d, norm_nonneg (d - p), sq_nonneg ‖p‖]
  choose d hdP hdO hd0 hdn using hcon'
  have hpos : ∀ n, 0 < ‖d n‖ := fun n => norm_pos_iff.2 (hd0 n)
  have hlim : Tendsto (fun n => ‖d n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => (hdn n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  set u : ℕ → E := fun n => ‖d n‖⁻¹ • d n
  have hu : ∀ n, u n ∈ Metric.sphere (0 : E) 1 := fun n => by
    simp [u, norm_smul, inv_mul_cancel₀ (hpos n).ne']
  obtain ⟨e, he, φ, hφ, hue⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu
  have heO : e ∈ (flat g)ᗮ :=
    (Submodule.isClosed_orthogonal _).mem_of_tendsto hue
      (Eventually.of_forall fun n => Submodule.smul_mem _ _ (hdO _))
  have heF : e ∈ flat g := by
    intro t
    have hcoef : Tendsto (fun n => (⌊t / ‖d (φ n)‖⌋ : ℝ) * ‖d (φ n)‖) atTop (𝓝 t) := by
      have hl := hlim.comp hφ.tendsto_atTop
      have hlow : Tendsto (fun n => t - ‖d (φ n)‖) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub hl
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n => ?_) (fun n => ?_)
      · have h1 := (Int.lt_floor_add_one (t / ‖d (φ n)‖)).le
        rw [div_le_iff₀ (hpos _)] at h1
        show t - ‖d (φ n)‖ ≤ _
        linarith
      · have h1 := Int.floor_le (t / ‖d (φ n)‖)
        rwa [le_div_iff₀ (hpos _)] at h1
    have hT := hcoef.smul hue
    refine (isClosed_periods hc).mem_of_tendsto hT (Eventually.of_forall fun n => ?_)
    have : ((⌊t / ‖d (φ n)‖⌋ : ℝ) * ‖d (φ n)‖) • (u ∘ φ) n
        = (⌊t / ‖d (φ n)‖⌋ : ℤ) • d (φ n) := by
      simp only [u, Function.comp, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ (hpos _).ne', mul_one, Int.cast_smul_eq_zsmul]
    rw [this]
    exact (periods g).zsmul_mem (hdP _) _
  have h0 : ⟪e, e⟫ = 0 := (Submodule.mem_orthogonal _ _).1 heO e heF
  rw [real_inner_self_eq_norm_sq] at h0
  have : ‖e‖ = 1 := by simpa using he
  rw [this] at h0; norm_num at h0

variable [MeasurableSpace E] [BorelSpace E]

/-- Equal scores force the prediction to move by a period (for one weight matrix `W`). -/
def FibreCond (g : E → ℝ) (A : Set E) (W : E →ₗ[ℝ] E) : Prop :=
  ∀ u ∈ A, ∀ u' ∈ A, g u = g u' → W (u - u') ∈ periods g

/-- On almost every translate of a line, almost every point is good. -/
lemma ae_line {A : Set E} (hA : ∀ᵐ y ∂(volume : Measure E), y ∈ A) (a : E) :
    ∀ᵐ y ∂(volume : Measure E), ∀ᵐ s ∂(volume : Measure ℝ), y + s • a ∈ A := by
  obtain ⟨A', hA'A, hA'm, hA'0⟩ := exists_measurable_superset_of_null (by rwa [ae_iff] at hA)
  have hm : MeasurableSet {p : E × ℝ | p.1 + p.2 • a ∈ A'ᶜ} :=
    (by fun_prop : Measurable fun p : E × ℝ => p.1 + p.2 • a) hA'm.compl
  have h1 : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure E), y + s • a ∈ A'ᶜ :=
    ae_of_all _ fun s => (quasiMeasurePreserving_add_right (volume : Measure E) (s • a)).ae
      (by rw [ae_iff]; simpa using hA'0)
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := (volume : Measure E))
    (p := fun s y => y + s • a ∈ A'ᶜ) (measurable_swap hm)).1 h1
  filter_upwards [h2] with y hy
  filter_upwards [hy] with s hs
  by_contra h
  exact hs (hA'A h)

lemma ae_plane {A : Set E} (hA : ∀ᵐ y ∂(volume : Measure E), y ∈ A) (a b : E) :
    ∀ᵐ y ∂(volume : Measure E), ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ s ∂(volume : Measure ℝ),
      y + t • b + s • a ∈ A :=
  ae_line (A := {y | ∀ᵐ s ∂(volume : Measure ℝ), y + s • a ∈ A}) (ae_line hA a) b

/-- **Step 2.** Weight matrices send flat directions to flat directions. -/
lemma map_flat {g : E → ℝ} {A : Set E} (hA : ∀ᵐ y ∂(volume : Measure E), y ∈ A)
    {W : E →ₗ[ℝ] E} (h : FibreCond g A W) {l : E} (hl : l ∈ flat g) : W l ∈ flat g := by
  intro t
  have h2 := (quasiMeasurePreserving_add_right (volume : Measure E) (t • l)).ae hA
  obtain ⟨u, hu, hu'⟩ := (hA.and h2).exists
  have := h _ hu' _ hu (hl t u)
  rwa [add_sub_cancel_left, map_smul] at this

/-- If `W` is invertible, only flat directions are sent to flat directions. -/
lemma flat_of_map {g : E → ℝ} {A : Set E} (hA : ∀ᵐ y ∂(volume : Measure E), y ∈ A)
    {W : E →ₗ[ℝ] E} (hW : Function.Injective W) (h : FibreCond g A W) {y : E}
    (hy : W y ∈ flat g) : y ∈ flat g := by
  have hle : (flat g).map W ≤ flat g := by
    rintro _ ⟨l, hl, rfl⟩; exact map_flat hA h hl
  have heq : (flat g).map W = flat g :=
    Submodule.eq_of_le_of_finrank_eq hle ((flat g).equivMapOfInjective W hW).finrank_eq.symm
  rw [← heq] at hy
  obtain ⟨l, hl, hly⟩ := hy
  rw [← hW hly]; exact hl

/-- **Local separation.** Good points that are close and have equal scores differ by a flat
direction. -/
lemma local_sep {g : E → ℝ} (hc : Continuous g) {A : Set E}
    (hA : ∀ᵐ y ∂(volume : Measure E), y ∈ A) {W : E →ₗ[ℝ] E} (hW : Function.Injective W)
    (h : FibreCond g A W) :
    ∃ δ > 0, ∀ u ∈ A, ∀ u' ∈ A, ‖u - u'‖ < δ → g u = g u' → u - u' ∈ flat g := by
  obtain ⟨ρ, hρ, hshort⟩ := short_period hc
  set C := ‖LinearMap.toContinuousLinearMap W‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ρ / C, div_pos hρ hC, fun u hu u' hu' hd hg => ?_⟩
  refine flat_of_map hA hW h (hshort _ (h u hu u' hu' hg) ?_)
  have h1 := (LinearMap.toContinuousLinearMap W).le_opNorm (u - u')
  have h2 : ‖W (u - u')‖ ≤ C * ‖u - u'‖ :=
    h1.trans (mul_le_mul_of_nonneg_right (by simp [C]) (norm_nonneg _))
  calc ‖W (u - u')‖ ≤ C * ‖u - u'‖ := h2
    _ < C * (ρ / C) := mul_lt_mul_of_pos_left hd hC
    _ = ρ := mul_div_cancel₀ _ hC.ne'

/-- **Step 4.** Two directions orthogonal to the flat space are always parallel. -/
theorem no_two_directions {g : E → ℝ} (hc : Continuous g)
    (hN : ∀ y a : E, ∀ s : Set ℝ, volume s = 0 → volume ((fun r => g (y + r • a)) '' s) = 0)
    {A : Set E} (hA : ∀ᵐ y ∂(volume : Measure E), y ∈ A)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ u ∈ A, ∀ u' ∈ A, ‖u - u'‖ < δ → g u = g u' → u - u' ∈ flat g)
    {a b : E} (hab : ∀ s t : ℝ, t • b + s • a ∈ flat g → t = 0 ∧ s = 0) : False := by
  obtain ⟨y, hy⟩ := (ae_plane hA a b).exists
  set η := δ / (‖a‖ + ‖b‖ + 1)
  have hD : 0 < ‖a‖ + ‖b‖ + 1 := by positivity
  have hη : 0 < η := div_pos hδ hD
  refine no_injective_family (G := fun t s => g (y + t • b + s • a)) hη
    (fun t => {s | y + t • b + s • a ∈ A}) {t | ∀ᵐ s ∂(volume : Measure ℝ), y + t • b + s • a ∈ A}
    hy (fun t => by fun_prop) (fun t => hN _ _) (fun t ht => by
      have ht' : ∀ᵐ s ∂(volume : Measure ℝ), y + t • b + s • a ∈ A := ht
      rwa [ae_iff] at ht') ?_
  intro t ht t' ht' s hs s' hs' hg
  have hdiff : (y + t • b + s • a) - (y + t' • b + s' • a) = (t - t') • b + (s - s') • a := by
    module
  have hb1 : |t - t'| < η := by
    rw [abs_lt]; constructor <;> linarith [ht.2.1, ht.2.2, ht'.2.1, ht'.2.2]
  have hb2 : |s - s'| < η := by
    rw [abs_lt]; constructor <;> linarith [hs.2.1, hs.2.2, hs'.2.1, hs'.2.2]
  have hnorm : ‖(y + t • b + s • a) - (y + t' • b + s' • a)‖ < δ := by
    rw [hdiff]
    calc _ ≤ |t - t'| * ‖b‖ + |s - s'| * ‖a‖ := by
          refine (norm_add_le _ _).trans ?_
          simp [norm_smul]
      _ ≤ η * ‖b‖ + η * ‖a‖ := by gcongr
      _ < η * (‖a‖ + ‖b‖ + 1) := by nlinarith
      _ = δ := div_mul_cancel₀ _ hD.ne'
  have := hsep _ hs.1 _ hs'.1 hnorm hg
  rw [hdiff] at this
  obtain ⟨h1, h2⟩ := hab _ _ this
  exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩

set_option maxHeartbeats 1000000 in
/-- **Theorem 1, deterministic core.** Let `g : ℝᵐ → ℝ` be continuous, nonconstant, and map null
sets of every line to null sets. If equal scores at good points always move the prediction by a
period of `g`, for one invertible weight matrix `W`, then `g y = φ ⟪a, y⟫` with `φ` injective,
and `⟪a, W' y⟫ = w ⟪a, y⟫` for every weight matrix `W'` with the same property. -/
theorem vector_core {g : E → ℝ} (hc : Continuous g)
    (hN : ∀ y a : E, ∀ s : Set ℝ, volume s = 0 → volume ((fun r => g (y + r • a)) '' s) = 0)
    (hnc : ∃ y z, g y ≠ g z)
    {A : Set E} (hA : ∀ᵐ y ∂(volume : Measure E), y ∈ A)
    {W : E →ₗ[ℝ] E} (hW : Function.Injective W) (h : FibreCond g A W) :
    ∃ a : E, a ≠ 0 ∧ (∃ φ : ℝ → ℝ, Continuous φ ∧ Function.Injective φ ∧ ∀ y, g y = φ ⟪a, y⟫) ∧
      ∀ W' : E →ₗ[ℝ] E, FibreCond g A W' → ∃ w : ℝ, ∀ y, ⟪a, W' y⟫ = w * ⟪a, y⟫ := by
  obtain ⟨δ, hδ, hsep⟩ := local_sep hc hA hW h
  -- a direction that `g` sees
  have hne : (flat g)ᗮ ≠ ⊥ := by
    intro hbot
    have htop : flat g = ⊤ := (Submodule.orthogonal_eq_bot_iff).1 hbot
    obtain ⟨y, z, hyz⟩ := hnc
    apply hyz
    have : y - z ∈ periods g := flat_le (htop ▸ Submodule.mem_top)
    have := this z
    rwa [add_sub_cancel] at this
  obtain ⟨a, haO, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha2 : ⟪a, a⟫ ≠ 0 := by simpa [real_inner_self_eq_norm_sq] using ha0
  have hflat_orth : ∀ l ∈ flat g, ⟪a, l⟫ = 0 := fun l hl => by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 haO l hl
  have hsa : ∀ s : ℝ, s • a ∈ flat g → s = 0 := fun s hs => by
    have := hflat_orth _ hs
    rw [inner_smul_right] at this
    exact (mul_eq_zero.1 this).resolve_right ha2
  -- everything orthogonal to `a` is flat
  have hdecomp : ∀ y : E, ⟪a, y⟫ = 0 → y ∈ flat g := by
    intro y hy
    set p : E := (flat g).starProjection y
    have hp : p ∈ flat g := Submodule.starProjection_apply_mem _ _
    set b := y - p with hb
    have hbO : b ∈ (flat g)ᗮ := Submodule.sub_starProjection_mem_orthogonal y
    have hab0 : ⟪a, b⟫ = 0 := by rw [hb, inner_sub_right, hy, hflat_orth p hp, sub_zero]
    by_cases hb0 : b = 0
    · rw [sub_eq_zero.1 hb0]; exact hp
    exfalso
    refine no_two_directions hc hN hA hδ hsep (a := a) (b := b) fun s t hst => ?_
    have hbb : ⟪b, b⟫ ≠ 0 := by simpa [real_inner_self_eq_norm_sq] using hb0
    have h1 := hflat_orth _ hst
    have h2 : ⟪b, t • b + s • a⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hbO _ hst
    rw [inner_add_right, inner_smul_right, inner_smul_right, hab0] at h1
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm a b, hab0] at h2
    constructor
    · simpa [hbb, hb0] using h2
    · simpa [ha2, ha0] using h1
  have hsplit : ∀ y : E, y - (⟪a, y⟫ / ⟪a, a⟫) • a ∈ flat g := fun y => by
    apply hdecomp
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ ha2, sub_self]
  set φ : ℝ → ℝ := fun s => g ((s / ⟪a, a⟫) • a) with hφ
  have hgφ : ∀ y, g y = φ ⟪a, y⟫ := fun y => by
    have := flat_le (hsplit y) ((⟪a, y⟫ / ⟪a, a⟫) • a)
    rw [add_sub_cancel] at this
    exact this
  refine ⟨a, ha0, ⟨φ, by fun_prop, ?_, hgφ⟩, ?_⟩
  · -- injectivity on the line through a good point
    obtain ⟨y, hy⟩ := (ae_line hA a).exists
    have hinj : Function.Injective fun r : ℝ => g (y + r • a) := by
      have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
      have hcl : Continuous fun r : ℝ => g (y + r • a) := by fun_prop
      refine CompositeExt.injective_of_local (g := fun r : ℝ => g (y + r • a))
        (E := {r : ℝ | y + r • a ∈ A}) hcl hy (hN y a) (div_pos hδ hna) ?_
      intro r hr r' hr' hd hg
      have hdiff : (y + r • a) - (y + r' • a) = (r - r') • a := by module
      have hr1 : y + r • a ∈ A := hr
      have hr2 : y + r' • a ∈ A := hr'
      have := hsep _ hr1 _ hr2 (by
        rw [hdiff, norm_smul, Real.norm_eq_abs]
        exact (lt_div_iff₀ hna).1 hd) hg
      rw [hdiff] at this
      exact sub_eq_zero.1 (hsa _ this)
    intro s s' hs
    have key : ∀ s : ℝ, g (y + ((s - ⟪a, y⟫) / ⟪a, a⟫) • a) = φ s := fun s => by
      rw [hgφ, inner_add_right, inner_smul_right, div_mul_cancel₀ _ ha2, add_sub_cancel]
    have := hinj (a₁ := (s - ⟪a, y⟫) / ⟪a, a⟫) (a₂ := (s' - ⟪a, y⟫) / ⟪a, a⟫)
      (by simp only [key]; exact hs)
    have h3 := (div_left_inj₀ ha2).1 this
    linarith
  · intro W' hW'
    refine ⟨⟪a, W' a⟫ / ⟪a, a⟫, fun y => ?_⟩
    have h1 := hflat_orth _ (map_flat hA hW' (hsplit y))
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right] at h1
    rw [sub_eq_zero.1 h1]
    ring

end VectorH

#print axioms VectorH.vector_core
