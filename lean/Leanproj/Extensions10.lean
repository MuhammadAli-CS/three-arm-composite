/-
Ricky's Theorem 3 (exact phase observations), Corollary 4 (fractional part) and
Corollary 1 (differentiable periodic g), end to end from the joint Gaussian law.
-/
import Leanproj.Extensions8
import Leanproj.Props2
import Mathlib.MeasureTheory.Function.Floor

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped ENNReal NNReal

namespace CompositeExt

section Bridge2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {k : ℕ}

/-- Posterior equivalence at every threshold ⇔ the factorisation of `M_t` used in Ricky's
theorems (generic bridge, any Borel `g`). -/
theorem post_equiv_iff_factor {H : Fin (k + 1) → Ω → ℝ} {Y : Ω → ℝ}
    (hHm : ∀ i, Measurable (H i)) (hYm : Measurable Y)
    (hG : HasGaussianLaw (fun ω => (fun i => H i ω, Y ω)) μ)
    (hK : (Matrix.of fun i j => cov[H i, H j; μ]).PosDef)
    {w : Fin (k + 1) → ℝ}
    (hw : w = (Matrix.of fun i j => cov[H i, H j; μ])⁻¹ *ᵥ (fun j => cov[H j, Y; μ]))
    (hv : (Var[fun ω => Y ω - ∑ i, w i * H i ω; μ]).toNNReal ≠ 0)
    {g : ℝ → ℝ} (hgm : Measurable g) :
    (∀ t : ℝ,
      μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => g (H i ω)) inferInstance] =ᵐ[μ]
        μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => H i ω) inferInstance])
      ↔ ∀ t : ℝ, ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable q ∧
        ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)),
          Mt g (Var[fun ω => Y ω - ∑ i, w i * H i ω; μ]).toNNReal t
            (μ[fun ω => Y ω - ∑ i, w i * H i ω] + w ⬝ᵥ z) = q (g ∘ z) := by
  have hP : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  obtain ⟨-, -, -, hlaw, hcond⟩ :=
    gp_conditioning hHm hYm hG ((Matrix.isUnit_iff_isUnit_det _).1 hK.isUnit)
  rw [← hw] at hlaw hcond
  set ε := fun ω => Y ω - ∑ i, w i * H i ω
  set v := (Var[ε; μ]).toNNReal
  set mε := μ[ε]
  set Hv : Ω → Fin (k + 1) → ℝ := fun ω i => H i ω
  have hHv : Measurable Hv := measurable_pi_iff.2 hHm
  set Gm : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun z => g ∘ z
  have hGm : Measurable Gm :=
    measurable_pi_iff.2 fun l => hgm.comp (measurable_pi_apply l)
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
  simp_rw [hbridge]
  have hMm : ∀ t, Measurable fun z : Fin (k + 1) → ℝ => (Mt g v t (mε + w ⬝ᵥ z)).toReal :=
    fun t => (measurable_Mt hv g t).ennreal_toReal.comp (Continuous.measurable (by fun_prop))
  have hKH : (Matrix.of fun i j => cov[fun ω => Hv ω i, fun ω => Hv ω j; μ]).PosDef := by
    simpa using hK
  constructor
  · intro h t
    obtain ⟨q, hq, hqe⟩ := h t
    refine ⟨fun y => ENNReal.ofReal (q y), ENNReal.measurable_ofReal.comp hq, ?_⟩
    have hset : MeasurableSet {z : Fin (k + 1) → ℝ |
        (Mt g v t (mε + w ⬝ᵥ z)).toReal = q (Gm z)} :=
      measurableSet_eq_fun (hMm t) (hq.comp hGm)
    have hlawae := (ae_map_iff hHv.aemeasurable hset).2 hqe
    have hvol := (volume_ac_law hG.fst hKH).ae_le hlawae
    filter_upwards [hvol] with z hz
    have hne : Mt g v t (mε + w ⬝ᵥ z) ≠ ⊤ := measure_ne_top _ _
    rw [← hz, ENNReal.ofReal_toReal hne]
  · intro h t
    obtain ⟨q, hq, hqe⟩ := h t
    refine ⟨fun y => (q y).toReal, hq.ennreal_toReal, ?_⟩
    have hset : MeasurableSet {z : Fin (k + 1) → ℝ |
        (Mt g v t (mε + w ⬝ᵥ z)).toReal = (q (Gm z)).toReal} :=
      measurableSet_eq_fun (hMm t) (hq.ennreal_toReal.comp hGm)
    have hvol : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)),
        (Mt g v t (mε + w ⬝ᵥ z)).toReal = (q (Gm z)).toReal := by
      filter_upwards [hqe] with z hz
      rw [hz]
    have hlawae := (law_ac_volume hG.fst hKH).ae_le hvol
    exact (ae_map_iff hHv.aemeasurable hset).1 hlawae

end Bridge2

section Thm3

variable {v : ℝ≥0} {k : ℕ}

/-- **Ricky's Theorem 3, factorised form.** If `g(u) = g(u') ⇔ u - u' ∈ Tℤ` with `T > 0`, the
factorisation holds for every threshold iff every kriging weight is an integer (any number of
nonzero weights). -/
theorem thm3_iff (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) {T : ℝ} (hT : 0 < T)
    (hper : ∀ u u', g u = g u' ↔ ∃ m : ℤ, u - u' = m * T) (w : Fin (k + 1) → ℝ) (c : ℝ) :
    (∀ t : ℝ, ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable q ∧
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z))
      ↔ ∀ i, ∃ m : ℤ, w i = m := by
  have hshift : ∀ (m : ℤ) (z : ℝ), g (z + m * T) = g z := fun m z =>
    (hper _ _).2 ⟨m, by ring⟩
  have hPg : ∀ d, d ∈ essPer g → ∃ m : ℤ, d = m * T := by
    intro d hd
    have := periods_eq hper
    have hd' : d ∈ {d : ℝ | ∀ᵐ z ∂(volume : Measure ℝ), g (z + d) = g z} := hd
    rw [this] at hd'
    exact hd'
  constructor
  · intro h i
    by_cases hwi : w i = 0
    · exact ⟨0, by simp [hwi]⟩
    have hshiftM : ∀ (t : ℚ) (s : ℝ), Mt g v t (s + T * w i) = Mt g v t s := by
      intro t s
      obtain ⟨q, -, hq⟩ := h t
      set e : Fin (k + 1) → ℝ := Pi.single i T
      have hmp := measurePreserving_add_right (volume : Measure (Fin (k + 1) → ℝ)) e
      have hq' := hmp.quasiMeasurePreserving.ae hq
      have hge : ∀ z : Fin (k + 1) → ℝ, g ∘ (z + e) = g ∘ z := by
        intro z; funext l
        by_cases hl : l = i
        · subst hl
          have := hshift 1 (z l)
          simpa [e] using this
        · simp [e, Pi.single_apply, hl]
      have hde : ∀ z : Fin (k + 1) → ℝ, w ⬝ᵥ (z + e) = w ⬝ᵥ z + T * w i := by
        intro z
        rw [dotProduct_add]
        simp [e, dotProduct, Pi.single_apply, mul_comm]
      have hae : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)),
          (Mt g v t (c + w ⬝ᵥ z + T * w i)).toReal = (Mt g v t (c + w ⬝ᵥ z)).toReal := by
        filter_upwards [hq, hq'] with z h1 h2
        rw [hde, hge, ← h1, ← add_assoc] at h2
        rw [h2]
      have hcont : ∀ a : ℝ, Continuous fun z : Fin (k + 1) → ℝ =>
          (Mt g v t (c + w ⬝ᵥ z + a)).toReal :=
        fun a => (continuous_gaussianReal_apply hv _).comp (by fun_prop)
      have heq := (Continuous.ae_eq_iff_eq volume (hcont (T * w i))
        (by simpa using hcont 0)).1 hae
      set z0 : Fin (k + 1) → ℝ := Pi.single i ((s - c) / w i)
      have hz0 : c + w ⬝ᵥ z0 = s := by
        simp [z0, dotProduct, Pi.single_apply]
        field_simp; ring
      have := congrFun heq z0
      simp only [hz0] at this
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
    have hd := essPeriod_of_shift hv hg hshiftM
    obtain ⟨m, hm⟩ := hPg _ hd
    refine ⟨m, ?_⟩
    have : T * (w i - m) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hT.ne'
    · linarith
  · intro hw t
    refine thm2_sufficiency hv hg w c (E := Set.univ) (by simp) (fun u _ u' _ he i => ?_) t
    obtain ⟨m, hm⟩ := (hper u u').1 he
    obtain ⟨n, hn⟩ := hw i
    have : w i * (u - u') = ((n * m : ℤ) : ℝ) * T := by rw [hm, hn]; push_cast; ring
    rw [this]
    exact ae_of_all _ fun z => hshift _ z

end Thm3

section Thm3Full

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {k : ℕ}

/-- **Ricky's Theorem 3, end to end.** -/
theorem ricky_thm3 {H : Fin (k + 1) → Ω → ℝ} {Y : Ω → ℝ}
    (hHm : ∀ i, Measurable (H i)) (hYm : Measurable Y)
    (hG : HasGaussianLaw (fun ω => (fun i => H i ω, Y ω)) μ)
    (hK : (Matrix.of fun i j => cov[H i, H j; μ]).PosDef)
    {w : Fin (k + 1) → ℝ}
    (hw : w = (Matrix.of fun i j => cov[H i, H j; μ])⁻¹ *ᵥ (fun j => cov[H j, Y; μ]))
    (hv : (Var[fun ω => Y ω - ∑ i, w i * H i ω; μ]).toNNReal ≠ 0)
    {g : ℝ → ℝ} (hgm : Measurable g) {T : ℝ} (hT : 0 < T)
    (hper : ∀ u u', g u = g u' ↔ ∃ m : ℤ, u - u' = m * T) :
    (∀ t : ℝ,
      μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => g (H i ω)) inferInstance] =ᵐ[μ]
        μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => H i ω) inferInstance])
      ↔ ∀ i, ∃ m : ℤ, w i = m := by
  rw [post_equiv_iff_factor hHm hYm hG hK hw hv hgm]
  exact thm3_iff hv hgm hT hper w _

/-- **Corollary 4 (fractional part).** -/
theorem ricky_cor4 {H : Fin (k + 1) → Ω → ℝ} {Y : Ω → ℝ}
    (hHm : ∀ i, Measurable (H i)) (hYm : Measurable Y)
    (hG : HasGaussianLaw (fun ω => (fun i => H i ω, Y ω)) μ)
    (hK : (Matrix.of fun i j => cov[H i, H j; μ]).PosDef)
    {w : Fin (k + 1) → ℝ}
    (hw : w = (Matrix.of fun i j => cov[H i, H j; μ])⁻¹ *ᵥ (fun j => cov[H j, Y; μ]))
    (hv : (Var[fun ω => Y ω - ∑ i, w i * H i ω; μ]).toNNReal ≠ 0) :
    (∀ t : ℝ,
      μ[{ω | Int.fract (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => Int.fract (H i ω)) inferInstance] =ᵐ[μ]
        μ[{ω | Int.fract (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => H i ω) inferInstance])
      ↔ ∀ i, ∃ m : ℤ, w i = m :=
  ricky_thm3 hHm hYm hG hK hw hv (measurable_fract (R := ℝ)) one_pos fun u u' => by
    rw [Int.fract_eq_fract]; simp

/-- **Corollary 1 (differentiable periodic `g`).** A nonconstant differentiable `g` with a
nonzero period gives Composite extra information whenever two kriging weights are nonzero. -/
theorem ricky_cor1 {H : Fin (k + 1) → Ω → ℝ} {Y : Ω → ℝ}
    (hHm : ∀ i, Measurable (H i)) (hYm : Measurable Y)
    (hG : HasGaussianLaw (fun ω => (fun i => H i ω, Y ω)) μ)
    (hK : (Matrix.of fun i j => cov[H i, H j; μ]).PosDef)
    {w : Fin (k + 1) → ℝ}
    (hw : w = (Matrix.of fun i j => cov[H i, H j; μ])⁻¹ *ᵥ (fun j => cov[H j, Y; μ]))
    (hv : (Var[fun ω => Y ω - ∑ i, w i * H i ω; μ]).toNNReal ≠ 0)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {T : ℝ} (hT : T ≠ 0) (hper : ∀ z, g (z + T) = g z)
    (hnc : ¬ ∃ a, ∀ z, g z = a)
    {i j : Fin (k + 1)} (hij : j ≠ i) (hi : w i ≠ 0) (hj : w j ≠ 0) :
    ¬ ∀ t : ℝ,
      μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => g (H i ω)) inferInstance] =ᵐ[μ]
        μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => H i ω) inferInstance] := by
  rw [ricky_thm1 hHm hYm hG hK hw hv hg.continuous (lusinN_of_differentiable hg) hij hi hj]
  rintro (hinj | hconst)
  · have := hinj (hper 0)
    simp at this
    exact hT this
  · exact hnc hconst

end Thm3Full

section Brier

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Proposition 5 (threshold prediction), Brier decomposition.** For `𝓕 ≤ 𝓗` and an event
`s` (e.g. `{f(x) ≤ t}`), with `p_H = P(s ∣ 𝓗)` and `p_F = P(s ∣ 𝓕)`:
`E(1_s - p_F)² = E(1_s - p_H)² + E(p_H - p_F)²`, so the Composite forecast is strictly better
whenever the two differ with positive probability. -/
theorem prop5_brier {mF mH : MeasurableSpace Ω} (hFH : mF ≤ mH) (hH : mH ≤ m₀) {s : Set Ω}
    (hs : MeasurableSet[m₀] s) :
    ∫ ω, (s.indicator (fun _ => (1 : ℝ)) ω - (μ⟦s | mF⟧) ω) ^ 2 ∂μ =
      ∫ ω, (s.indicator (fun _ => (1 : ℝ)) ω - (μ⟦s | mH⟧) ω) ^ 2 ∂μ +
      ∫ ω, ((μ⟦s | mH⟧) ω - (μ⟦s | mF⟧) ω) ^ 2 ∂μ ∧
    (¬ (μ⟦s | mH⟧ =ᵐ[μ] μ⟦s | mF⟧) →
      ∫ ω, (s.indicator (fun _ => (1 : ℝ)) ω - (μ⟦s | mH⟧) ω) ^ 2 ∂μ <
        ∫ ω, (s.indicator (fun _ => (1 : ℝ)) ω - (μ⟦s | mF⟧) ω) ^ 2 ∂μ) := by
  set Y : Ω → ℝ := s.indicator fun _ => (1 : ℝ)
  set pH := μ⟦s | mH⟧
  set pF := μ⟦s | mF⟧
  set D : Ω → ℝ := fun ω => pH ω - pF ω
  have hF : mF ≤ m₀ := hFH.trans hH
  have hY : Integrable Y μ := (integrable_const 1).indicator hs
  have hYm : AEStronglyMeasurable[m₀] Y μ := hY.aestronglyMeasurable
  have hYb : ∀ ω, ‖Y ω‖ ≤ 1 := fun ω => by
    by_cases h : ω ∈ s <;> simp [Y, h]
  have hpHb := CompositeProps.norm_condExp_indicator_le (μ := μ) hH hs
  have hpFb := CompositeProps.norm_condExp_indicator_le (μ := μ) hF hs
  have hpHm : AEStronglyMeasurable[m₀] pH μ :=
    (stronglyMeasurable_condExp.mono hH).aestronglyMeasurable
  have hpFm : AEStronglyMeasurable[m₀] pF μ :=
    (stronglyMeasurable_condExp.mono hF).aestronglyMeasurable
  have hDsm : StronglyMeasurable[mH] D :=
    stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono hFH)
  have hDm : AEStronglyMeasurable[m₀] D μ := hpHm.sub hpFm
  have hDb : ∀ᵐ ω ∂μ, ‖D ω‖ ≤ 2 := by
    filter_upwards [hpHb, hpFb] with ω h1 h2
    calc ‖D ω‖ ≤ ‖pH ω‖ + ‖pF ω‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hbdd : ∀ {f : Ω → ℝ} (c : ℝ), AEStronglyMeasurable[m₀] f μ → (∀ᵐ ω ∂μ, ‖f ω‖ ≤ c) →
      Integrable f μ := fun c hm hb => Integrable.of_bound hm c hb
  have hA : ∀ᵐ ω ∂μ, ‖Y ω - pH ω‖ ≤ 2 := by
    filter_upwards [hpHb] with ω h
    calc ‖Y ω - pH ω‖ ≤ ‖Y ω‖ + ‖pH ω‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hYb ω]
  have hAm : AEStronglyMeasurable[m₀] (fun ω => Y ω - pH ω) μ := hYm.sub hpHm
  have hsq : ∀ {f : Ω → ℝ}, AEStronglyMeasurable[m₀] f μ → (∀ᵐ ω ∂μ, ‖f ω‖ ≤ 2) →
      Integrable (fun ω => f ω ^ 2) μ := by
    intro f hm hb
    refine hbdd 4 (hm.pow 2) ?_
    filter_upwards [hb] with ω h
    rw [norm_pow]
    nlinarith [norm_nonneg (f ω)]
  have hprod : ∀ {f g : Ω → ℝ}, AEStronglyMeasurable[m₀] f μ → AEStronglyMeasurable[m₀] g μ →
      (∀ᵐ ω ∂μ, ‖f ω‖ ≤ 2) → (∀ᵐ ω ∂μ, ‖g ω‖ ≤ 2) → Integrable (fun ω => f ω * g ω) μ := by
    intro f g hf hg hfb hgb
    refine hbdd 4 (hf.mul hg) ?_
    filter_upwards [hfb, hgb] with ω h1 h2
    rw [norm_mul]
    nlinarith [norm_nonneg (f ω), norm_nonneg (g ω)]
  -- cross term vanishes
  have hYD : Integrable (Y * D) μ := hprod hYm hDm (ae_of_all _ fun ω => (hYb ω).trans
    (by norm_num)) hDb
  have hcross : ∫ ω, (Y ω - pH ω) * D ω ∂μ = 0 := by
    have h1 : ∫ ω, Y ω * D ω ∂μ = ∫ ω, pH ω * D ω ∂μ := by
      have : ∫ ω, Y ω * D ω ∂μ = ∫ ω, (μ[Y * D | mH]) ω ∂μ := (integral_condExp hH).symm
      rw [this]
      exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hDsm hYD hY)
    have hpHD : Integrable (fun ω => pH ω * D ω) μ := hprod hpHm hDm
      (hpHb.mono fun ω h => h.trans (by norm_num)) hDb
    simp_rw [sub_mul]
    rw [integral_sub (f := fun ω => Y ω * D ω) hYD hpHD, h1, sub_self]
  have hexp : (fun ω => (Y ω - pF ω) ^ 2) =
      fun ω => (Y ω - pH ω) ^ 2 + D ω ^ 2 + 2 * ((Y ω - pH ω) * D ω) := by
    funext ω; simp only [D]; ring
  have hI1 := hsq hAm hA
  have hI2 := hsq hDm hDb
  have hI3 : Integrable (fun ω => 2 * ((Y ω - pH ω) * D ω)) μ :=
    (hprod hAm hDm hA hDb).const_mul 2
  have hdec : ∫ ω, (Y ω - pF ω) ^ 2 ∂μ = ∫ ω, (Y ω - pH ω) ^ 2 ∂μ + ∫ ω, D ω ^ 2 ∂μ := by
    rw [hexp, integral_add (f := fun ω => (Y ω - pH ω) ^ 2 + D ω ^ 2) (hI1.add hI2) hI3,
      integral_add hI1 hI2, integral_const_mul, hcross, mul_zero, add_zero]
  refine ⟨hdec, fun hne => ?_⟩
  rw [hdec]
  have hpos : 0 < ∫ ω, D ω ^ 2 ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg fun ω => sq_nonneg _) (Ne.symm fun h0 => hne ?_)
    have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (D ω)) hI2).1 h0
    filter_upwards [this] with ω hω
    have : D ω = 0 := by simpa using hω
    simp only [D] at this
    linarith
  linarith

end Brier

end CompositeExt

#print axioms CompositeExt.ricky_thm3
#print axioms CompositeExt.ricky_cor4
#print axioms CompositeExt.ricky_cor1
#print axioms CompositeExt.prop5_brier
