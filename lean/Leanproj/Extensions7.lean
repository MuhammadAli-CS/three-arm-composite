/-
Ricky's Theorem 1 end to end: from the joint Gaussian law of `(h(x_1..x_n), h(x))` to
"posterior equivalence for every threshold ⟺ g injective or constant".
-/
import Leanproj.Extensions6
import Leanproj.Extensions4
import Mathlib.MeasureTheory.Function.FactorsThrough

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Matrix Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace CompositeExt

section LawId

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A Gaussian random vector in `ℝⁿ` (Euclidean) has the multivariate Gaussian law with its
mean and covariance matrix. -/
theorem map_eq_multivariateGaussian {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X μ)
    (hS : (Matrix.of fun i j => cov[fun ω => X ω i, fun ω => X ω j; μ]).PosSemidef) :
    μ.map X = multivariateGaussian (μ[X])
      (Matrix.of fun i j => cov[fun ω => X ω i, fun ω => X ω j; μ]) := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hXm : AEMeasurable X μ := hX.aemeasurable
  have hG : IsGaussian (μ.map X) := hX.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [integral_id_multivariateGaussian, integral_map hXm (by fun_prop)]
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hS]
  have hb : ∀ l : ι, (fun u : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis l, u⟫)
      = fun u ↦ u l := fun l => by ext; simp [PiLp.inner_apply]
  rw [hb, hb, covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop)) hXm]
  simp [Matrix.mulVec, dotProduct]
  rfl

/-- Lebesgue measure is absolutely continuous w.r.t. the law of a Gaussian vector in `ℝⁿ`
whose covariance matrix is positive definite. -/
theorem volume_ac_law {n : ℕ} {H : Ω → Fin n → ℝ} (hH : HasGaussianLaw H μ)
    (hK : (Matrix.of fun i j => cov[fun ω => H ω i, fun ω => H ω j; μ]).PosDef) :
    (volume : Measure (Fin n → ℝ)) ≪ μ.map H := by
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hX : HasGaussianLaw (fun ω => L (H ω)) μ := hH.map_equiv_fun L
  have hlaw := map_eq_multivariateGaussian hX hK.posSemidef
  have hHm : AEMeasurable H μ := hH.aemeasurable
  have : μ.map H = (μ.map (fun ω => L (H ω))).map (WithLp.ofLp (p := 2)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.aemeasurable)]
    rfl
  rw [this, hlaw]
  exact volume_ac_mvGaussian_ofLp _ hK

end LawId

/-! ## Posterior equivalence ⟺ factorisation -/

section Bridge

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- For `F = G ∘ H` and an integrable `X` whose `H`-conditional expectation is `Φ`,
`E[X | F] = E[X | H]` a.s. iff `Φ` is a.s. a measurable function of `F`. -/
theorem condExp_eq_iff_factor {H : Ω → α} {G : α → β} (hH : Measurable H) (hG : Measurable G)
    {X Φ : Ω → ℝ} (hX : Integrable X μ)
    (hΦ : μ[X | MeasurableSpace.comap H inferInstance] =ᵐ[μ] Φ) :
    (μ[X | MeasurableSpace.comap (G ∘ H) inferInstance] =ᵐ[μ]
        μ[X | MeasurableSpace.comap H inferInstance])
      ↔ ∃ q : β → ℝ, Measurable q ∧ Φ =ᵐ[μ] q ∘ (G ∘ H) := by
  have hFH : MeasurableSpace.comap (G ∘ H) inferInstance ≤ MeasurableSpace.comap H inferInstance := by
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hG.comap_le
  have hHle : MeasurableSpace.comap H inferInstance ≤ m₀ := hH.comap_le
  constructor
  · intro h
    obtain ⟨q, hq, hqe⟩ := (stronglyMeasurable_condExp (μ := μ) (f := X)
      (m := MeasurableSpace.comap (G ∘ H) inferInstance)).exists_eq_measurable_comp
    exact ⟨q, hq.measurable, hΦ.symm.trans (h.symm.trans (by rw [hqe]))⟩
  · rintro ⟨q, hq, hqe⟩
    have hZm : StronglyMeasurable[MeasurableSpace.comap (G ∘ H) inferInstance] (q ∘ (G ∘ H)) :=
      (hq.comp (comap_measurable (G ∘ H))).stronglyMeasurable
    have hZi : Integrable (q ∘ (G ∘ H)) μ :=
      (integrable_condExp (m := MeasurableSpace.comap H inferInstance)).congr (hΦ.trans hqe)
    have e1 : μ[μ[X | MeasurableSpace.comap H inferInstance] |
        MeasurableSpace.comap (G ∘ H) inferInstance] =ᵐ[μ]
          μ[X | MeasurableSpace.comap (G ∘ H) inferInstance] := condExp_condExp_of_le hFH hHle
    have e2 : μ[μ[X | MeasurableSpace.comap H inferInstance] |
        MeasurableSpace.comap (G ∘ H) inferInstance] =ᵐ[μ]
          μ[q ∘ (G ∘ H) | MeasurableSpace.comap (G ∘ H) inferInstance] :=
      condExp_congr_ae (hΦ.trans hqe)
    rw [condExp_of_stronglyMeasurable (hFH.trans hHle) hZm hZi] at e2
    exact e1.symm.trans (e2.trans (hΦ.trans hqe).symm)

end Bridge

/-! ## Ricky's Theorem 1, end to end -/

section Thm1Full

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {k : ℕ}

lemma integral_indicator_shift {g : ℝ → ℝ} (hg : Measurable g) (m s t : ℝ) (v : ℝ≥0) :
    ∫ e, Set.indicator {z | g z ≤ t} (fun _ => (1 : ℝ)) (s + e) ∂(gaussianReal m v)
      = (Mt g v t (m + s)).toReal := by
  have hS : MeasurableSet {z | g z ≤ t} := measurableSet_le hg measurable_const
  have hpre : MeasurableSet ((fun e => s + e) ⁻¹' {z | g z ≤ t}) :=
    (measurable_const_add s) hS
  have : (fun e => Set.indicator {z | g z ≤ t} (fun _ => (1 : ℝ)) (s + e))
      = ((fun e => s + e) ⁻¹' {z | g z ≤ t}).indicator (1 : ℝ → ℝ) := by
    funext e; simp [Set.indicator]
  rw [this, integral_indicator_one hpre, Measure.real, Mt,
    ← gaussianReal_map_const_add, Measure.map_apply (measurable_const_add s) hS]

/-- **Ricky's Theorem 1, fully formal.** Let `(h(x₁), …, h(xₙ), h(x))` be jointly Gaussian with
positive-definite design covariance `K` and positive posterior variance. Let `w = K⁻¹ k` be the
kriging weights, two of them nonzero, and let `g` be continuous with Lusin's property (N)
(e.g. differentiable). Then Composite and BlackBox-Induced give the same conditional CDF of
`f(x) = g(h(x))` at every threshold, almost surely, **iff** `g` is injective or constant. -/
theorem ricky_thm1 {H : Fin (k + 1) → Ω → ℝ} {Y : Ω → ℝ}
    (hHm : ∀ i, Measurable (H i)) (hYm : Measurable Y)
    (hG : HasGaussianLaw (fun ω => (fun i => H i ω, Y ω)) μ)
    (hK : (Matrix.of fun i j => cov[H i, H j; μ]).PosDef)
    {w : Fin (k + 1) → ℝ}
    (hw : w = (Matrix.of fun i j => cov[H i, H j; μ])⁻¹ *ᵥ (fun j => cov[H j, Y; μ]))
    (hv : (Var[fun ω => Y ω - ∑ i, w i * H i ω; μ]).toNNReal ≠ 0)
    {g : ℝ → ℝ} (hc : Continuous g) (hN : ∀ s : Set ℝ, volume s = 0 → volume (g '' s) = 0)
    {i j : Fin (k + 1)} (hij : j ≠ i) (hi : w i ≠ 0) (hj : w j ≠ 0) :
    (∀ t : ℝ,
      μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => g (H i ω)) inferInstance] =ᵐ[μ]
        μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => H i ω) inferInstance])
      ↔ (Function.Injective g ∨ ∃ a, ∀ z, g z = a) := by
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
  simp_rw [hbridge]
  have hMm : ∀ t, Measurable fun z : Fin (k + 1) → ℝ => (Mt g v t (mε + w ⬝ᵥ z)).toReal :=
    fun t => (measurable_Mt hv g t).ennreal_toReal.comp (Continuous.measurable (by fun_prop))
  constructor
  · intro h
    refine (thm1_iff hv hc hN w mε hij hi hj).1 fun t => ?_
    obtain ⟨q, hq, hqe⟩ := h t
    refine ⟨fun y => ENNReal.ofReal (q y), ENNReal.measurable_ofReal.comp hq, ?_⟩
    have hset : MeasurableSet {z : Fin (k + 1) → ℝ |
        (Mt g v t (mε + w ⬝ᵥ z)).toReal = q (Gm z)} :=
      measurableSet_eq_fun (hMm t) (hq.comp hGm)
    have hlawae := (ae_map_iff hHv.aemeasurable hset).2 hqe
    have hvol := (volume_ac_law (hG.fst) (by simpa using hK)).ae_le hlawae
    filter_upwards [hvol] with z hz
    have hne : Mt g v t (mε + w ⬝ᵥ z) ≠ ⊤ := measure_ne_top _ _
    rw [← hz, ENNReal.ofReal_toReal hne]
  · intro h t
    obtain ⟨q, hq, hqe⟩ := thm1_sufficiency hv hgm h w mε t
    refine ⟨fun y => (q y).toReal, hq.ennreal_toReal, ae_of_all _ fun ω => ?_⟩
    simp only [Function.comp_apply]
    rw [hqe]
    rfl

end Thm1Full

/-! ## Corollary 2 (squared-exponential kernel), end to end -/

section Cor2Full

variable {d : ℕ}

lemma seK_symm (s l : ℝ) (a b : Fin d → ℝ) : seK s l a b = seK s l b a := by
  unfold seK
  rw [show (∑ i, (b i - a i) ^ 2) = ∑ i, (a i - b i) ^ 2 from
    Finset.sum_congr rfl fun i _ => by ring]

/-- Quadratic form of the squared-exponential kernel at distinct points is positive. -/
lemma seK_quad_pos {n : ℕ} {s l : ℝ} (hs : 0 < s) (hl : l ≠ 0) {xs : Fin n → Fin d → ℝ}
    (hx : Function.Injective xs) {c : Fin n → ℝ} (hc : c ≠ 0) :
    0 < ∑ i, ∑ j, c i * c j * seK s l (xs i) (xs j) := by
  set z : Fin n → EuclideanSpace ℝ (Fin d) := fun j => WithLp.toLp 2 (l⁻¹ • xs j)
  have hz : Function.Injective z := by
    intro a b hab
    have := congrArg (WithLp.ofLp (p := 2)) hab
    simp only [z] at this
    exact hx (smul_right_injective _ (inv_ne_zero hl) this)
  have hpos := se_strictPD hz hc
  have hq : ∑ i, ∑ j, c i * c j * seK s l (xs i) (xs j)
      = s * ∑ i, ∑ j, c i * c j * Real.exp (-‖z i - z j‖ ^ 2 / 2) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hn : ‖z i - z j‖ ^ 2 = (∑ k, (xs j k - xs i k) ^ 2) / l ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [z, PiLp.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    rw [hn, seK]
    have : -((∑ k, (xs j k - xs i k) ^ 2) / l ^ 2) / 2
        = -(∑ k, (xs j k - xs i k) ^ 2) / (2 * l ^ 2) := by field_simp
    rw [this]; ring
  rw [hq]; exact mul_pos hs hpos

lemma seK_gram_posDef {n : ℕ} {s l : ℝ} (hs : 0 < s) (hl : l ≠ 0) {xs : Fin n → Fin d → ℝ}
    (hx : Function.Injective xs) : (gram (seK s l) xs).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c hc => ?_⟩
  · ext i j; simp [gram, seK_symm]
  · have := seK_quad_pos hs hl hx hc
    simp only [star_trivial, dotProduct, mulVec, gram, Matrix.of_apply, Finset.mul_sum]
    convert this using 2 with i _
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **Corollary 2, fully formal.** A GP `h` on `ℝᵈ` with squared-exponential covariance
(`s > 0`, `l ≠ 0`), `n ≥ 2` distinct design points, `g` differentiable. For Lebesgue-almost
every prediction point `x`: Composite and BlackBox-Induced agree at every threshold iff `g`
is injective or constant. -/
theorem cor2_full {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {k : ℕ}
    {hp : (Fin d → ℝ) → Ω → ℝ} (hpm : ∀ x, Measurable (hp x))
    {s l : ℝ} (hs : 0 < s) (hl : l ≠ 0)
    (hcov : ∀ x y, cov[hp x, hp y; μ] = seK s l x y)
    {xs : Fin (k + 2) → Fin d → ℝ} (hx : Function.Injective xs)
    (hGP : ∀ x, HasGaussianLaw (fun ω => (fun i => hp (xs i) ω, hp x ω)) μ)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      ((∀ t : ℝ,
        μ[{ω | g (hp x ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap (fun ω i => g (hp (xs i) ω)) inferInstance] =ᵐ[μ]
          μ[{ω | g (hp x ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap (fun ω i => hp (xs i) ω) inferInstance])
        ↔ (Function.Injective g ∨ ∃ a, ∀ z, g z = a)) := by
  have hK : (Matrix.of fun i j => cov[hp (xs i), hp (xs j); μ]) = gram (seK s l) xs := by
    ext i j; simp [gram, hcov]
  have hKpd := seK_gram_posDef hs hl hx
  filter_upwards [seK_two_weights hs hl hx (by omega)] with x ⟨hxr, i, j, hij, hi, hj⟩
  set w := krigW (seK s l) xs x
  have hw : w = (Matrix.of fun i j => cov[hp (xs i), hp (xs j); μ])⁻¹ *ᵥ
      (fun j => cov[hp (xs j), hp x; μ]) := by
    rw [hK]; simp only [w, krigW, hcov]
  -- positive posterior variance via the Schur complement
  have hv : (Var[fun ω => hp x ω - ∑ i, w i * hp (xs i) ω; μ]).toNNReal ≠ 0 := by
    have hP : IsProbabilityMeasure μ := (hGP x).isProbabilityMeasure
    obtain ⟨-, -, hvar, -, -⟩ := gp_conditioning (fun i => hpm (xs i)) (hpm x) (hGP x)
      ((Matrix.isUnit_iff_isUnit_det _).1 (hK ▸ hKpd.isUnit))
    rw [← hw] at hvar
    have hL2 : MemLp (fun ω => hp x ω - ∑ i, w i * hp (xs i) ω) 2 μ := by
      have hY := (hGP x).snd.memLp_two
      have hH := fun i => ((hGP x).fst.map_fun
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => ℝ) i)).memLp_two
      refine hY.sub ?_
      have : (fun ω => ∑ i, w i * hp (xs i) ω) = ∑ i, (fun ω => w i * hp (xs i) ω) := by
        ext ω; simp [Finset.sum_apply]
      rw [this]
      exact memLp_finsetSum' (s := Finset.univ) (fun i _ => (hH i).const_mul (w i))
    rw [← covariance_self hL2.aemeasurable, hvar]
    simp only [hcov, ne_eq, Real.toNNReal_eq_zero, not_le]
    -- quadratic form at the points `(xs, x)` with coefficients `(-w, 1)`
    set ys : Fin (k + 3) → Fin d → ℝ := Fin.snoc xs x
    have hys : Function.Injective ys := by
      intro a b hab
      revert hab
      refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
      · intro _; rfl
      · intro h; simp only [ys, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd ⟨b, h.symm⟩ hxr
      · intro h; simp only [ys, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd ⟨a, h⟩ hxr
      · intro h; simp only [ys, Fin.snoc_castSucc] at h
        rw [hx h]
    set cc : Fin (k + 3) → ℝ := Fin.snoc (-w) 1
    have hcc : cc ≠ 0 := by
      intro h; have := congrFun h (Fin.last _); simp [cc] at this
    have hq := seK_quad_pos hs hl hys hcc
    have hKw : ∀ i, ∑ j, seK s l (xs i) (xs j) * w j = seK s l (xs i) x := by
      intro i
      have : gram (seK s l) xs *ᵥ w = fun j => seK s l (xs j) x := by
        simp only [w, krigW]
        rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hKpd.isUnit),
          one_mulVec]
      have := congrFun this i
      simpa [gram, mulVec, dotProduct] using this
    simp only [cc, ys, Fin.sum_univ_castSucc (n := k + 2), Fin.snoc_castSucc, Fin.snoc_last,
      Pi.neg_apply] at hq
    have e1 : ∑ i, ∑ j, -w i * -w j * seK s l (xs i) (xs j)
        = ∑ i, w i * seK s l (xs i) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hKw i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, -w i * 1 * seK s l (xs i) x = -∑ i, w i * seK s l (xs i) x := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ j, 1 * -w j * seK s l x (xs j) = -∑ i, w i * seK s l (xs i) x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [seK_symm]; ring
    simp only [Finset.sum_add_distrib] at hq
    rw [e1, e2, e3] at hq
    linarith
  exact ricky_thm1 (fun i => hpm (xs i)) (hpm x) (hGP x) (hK ▸ hKpd) hw hv hg.continuous
    (lusinN_of_differentiable hg) hij.symm hi hj

end Cor2Full

end CompositeExt

#print axioms CompositeExt.map_eq_multivariateGaussian
#print axioms CompositeExt.volume_ac_law
#print axioms CompositeExt.condExp_eq_iff_factor
#print axioms CompositeExt.ricky_thm1
#print axioms CompositeExt.cor2_full
