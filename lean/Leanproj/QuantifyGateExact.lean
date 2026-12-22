/-
The exact gain for one gate, from the Gaussian model: `Δ = 2q(ρ) - q(ρ²) - q(ρ)²/(p(1-p))`,
equation (4) of `note/near_data_simple.tex`, and the end-to-end limit as `ρ → 1`.

Model, in standardized units: `ξ = (h(x₁)-μ)/s` and `N` are independent standard normals,
`(h(x)-μ)/s = ρξ + √(1-ρ²)N`, `f(x) = 1{ρξ + √(1-ρ²)N ≤ c}` and `F = 1{ξ ≤ c}`.
-/
import Leanproj.Quantify
import Leanproj.QuantifyGate
import Mathlib.Probability.Distributions.Gaussian.Fernique

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Quantify

/-- Standard normal law. -/
local notation "γ" => gaussianReal 0 1

/-! ## Rotating a pair of independent standard normals -/

lemma map_rot (θ : ℝ) :
    ((γ).prod γ).map (ContinuousLinearMap.rotation (E := ℝ) θ) = (γ).prod γ := by
  refine IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero (fun L => ?_) θ
  have e : (fun x : ℝ => L x) = fun x => L 1 * x := by
    ext x
    have := L.map_smul x (1 : ℝ)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    rw [this, mul_comm]
  change ∫ x, L x ∂γ = 0
  rw [e, integral_const_mul, integral_id_gaussianReal, mul_zero]

lemma rot {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∫⁻ x, ∫⁻ y, φ (a * x - b * y, b * x + a * y) ∂γ ∂γ = ∫⁻ x, ∫⁻ y, φ (x, y) ∂γ ∂γ := by
  obtain ⟨θ, h1, h2⟩ : ∃ θ : ℝ, Real.cos θ = a ∧ -Real.sin θ = b := by
    have hn : ‖(⟨a, -b⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [h]
    have h0 : (⟨a, -b⟩ : ℂ) ≠ 0 := by
      intro h; rw [h] at hn; simp at hn
    refine ⟨Complex.arg ⟨a, -b⟩, ?_, ?_⟩
    · rw [Complex.cos_arg h0, hn, div_one]
    · rw [Complex.sin_arg, hn, div_one, neg_neg]
  have hr : Measurable (ContinuousLinearMap.rotation (E := ℝ) θ) :=
    (ContinuousLinearMap.rotation (E := ℝ) θ).continuous.measurable
  rw [← lintegral_prod _ hφ.aemeasurable, ← map_rot θ, lintegral_map hφ hr]
  refine Eq.trans ?_ (lintegral_prod _ (hφ.comp hr).aemeasurable).symm
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [Function.comp_apply, ContinuousLinearMap.rotation_apply, h1]
  simp only [smul_eq_mul]
  rw [h2, show Real.sin θ = -b by linarith]
  congr 2; ring

/-- Indicator of "the first passes and the second fails". -/
noncomputable def psi (c : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  Set.indicator {p | p.1 ≤ c ∧ c < p.2} 1

lemma measurableSet_pf (c : ℝ) : MeasurableSet {p : ℝ × ℝ | p.1 ≤ c ∧ c < p.2} :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd)

lemma measurable_psi (c : ℝ) : Measurable (psi c) :=
  measurable_one.indicator (measurableSet_pf c)

/-- A probability as an iterated integral of `psi`. -/
lemma prob_eq (c : ℝ) {A B : ℝ × ℝ → ℝ} (hA : Measurable A) (hB : Measurable B) :
    ((γ).prod γ) {p | A p ≤ c ∧ c < B p} = ∫⁻ x, ∫⁻ y, psi c (A (x, y), B (x, y)) ∂γ ∂γ := by
  have hm : MeasurableSet {p : ℝ × ℝ | A p ≤ c ∧ c < B p} :=
    (measurableSet_le hA measurable_const).inter (measurableSet_lt measurable_const hB)
  rw [← lintegral_indicator_one hm, lintegral_prod]
  · rfl
  · exact (measurable_one.indicator hm).aemeasurable

lemma qb_lintegral (c β : ℝ) :
    ENNReal.ofReal (qb c β)
      = ∫⁻ x, ∫⁻ y, psi c (√(1 - β ^ 2) * x - β * y, √(1 - β ^ 2) * x + β * y) ∂γ ∂γ := by
  rw [qb, ofReal_measureReal]
  exact prob_eq c (A := fun p => √(1 - β ^ 2) * p.1 - β * p.2)
    (B := fun p => √(1 - β ^ 2) * p.1 + β * p.2) (by fun_prop) (by fun_prop)

/-- `q(r) = P(ξ ≤ c < rξ + √(1-r²) N)`: the two points have correlation `r`. -/
lemma q_pair (c : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ((γ).prod γ).real {p | p.1 ≤ c ∧ c < r * p.1 + √(1 - r ^ 2) * p.2} = q c r := by
  set b := √((1 - r) / 2) with hb
  have hb2 : b ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  have ha2 : √(1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by linarith)
  set a := √(1 - b ^ 2) with ha
  have hs : √(1 - r ^ 2) = 2 * a * b := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
    have : 2 * a * b * (2 * a * b) = 4 * a ^ 2 * b ^ 2 := by ring
    rw [this, ha2, hb2]; ring
  have hq0 : 0 ≤ q c r := measureReal_nonneg
  have key : ((γ).prod γ) {p | p.1 ≤ c ∧ c < r * p.1 + √(1 - r ^ 2) * p.2}
      = ENNReal.ofReal (q c r) := by
    rw [prob_eq c (A := fun p => p.1) (B := fun p => r * p.1 + √(1 - r ^ 2) * p.2)
      (by fun_prop) (by fun_prop), q, ← hb, qb_lintegral, ← ha]
    have h := rot (φ := fun p => psi c (p.1, r * p.1 + √(1 - r ^ 2) * p.2))
      ((measurable_psi c).comp (by fun_prop)) (a := a) (b := b) (by rw [ha2]; ring)
    rw [← h]
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    have e : r * (a * x - b * y) + √(1 - r ^ 2) * (b * x + a * y) = a * x + b * y := by
      rw [hs]
      have hr : r = 1 - 2 * b ^ 2 := by rw [hb2]; ring
      linear_combination (a * x - b * y) * hr + 2 * b * y * ha2
    simp only [e]
  rw [measureReal_def, key, ENNReal.toReal_ofReal hq0]

/-- Two draws that are independent given `ξ` have correlation `ρ²`: one passes and the other
fails with probability `q(ρ²)`. -/
lemma q_two_draws (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫⁻ x, ∫⁻ n₁, ∫⁻ n₂, psi c (ρ * x + √(1 - ρ ^ 2) * n₁, ρ * x + √(1 - ρ ^ 2) * n₂) ∂γ ∂γ ∂γ
      = ENNReal.ofReal (q c (ρ ^ 2)) := by
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  set σ := √(1 - ρ ^ 2) with hσ
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  set w := (√2)⁻¹ with hw
  have hw2 : w ^ 2 = 1 / 2 := by rw [hw, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hb : √((1 - ρ ^ 2) / 2) = σ * w := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by linarith) (by positivity)]
    have : σ * w * (σ * w) = σ ^ 2 * w ^ 2 := by ring
    rw [this, hσ2, hw2]; ring
  set a := √(1 - (σ * w) ^ 2) with ha
  have hb2 : (σ * w) ^ 2 = (1 - ρ ^ 2) / 2 := by rw [mul_pow, hσ2, hw2]; ring
  have ha2 : a ^ 2 = (1 + ρ ^ 2) / 2 := by
    rw [ha, Real.sq_sqrt (by rw [hb2]; nlinarith), hb2]; ring
  have ha0 : 0 < a := by
    have : 0 ≤ a := Real.sqrt_nonneg _
    rcases this.eq_or_lt with h | h
    · rw [← h] at ha2; nlinarith [sq_nonneg ρ]
    · exact h
  -- rotate the two noises
  have s1 : ∀ x, ∫⁻ n₁, ∫⁻ n₂, psi c (ρ * x + σ * n₁, ρ * x + σ * n₂) ∂γ ∂γ
      = ∫⁻ u, ∫⁻ v, psi c (ρ * x + σ * w * u - σ * w * v, ρ * x + σ * w * u + σ * w * v)
        ∂γ ∂γ := by
    intro x
    have h := rot (φ := fun p => psi c (ρ * x + σ * p.1, ρ * x + σ * p.2))
      ((measurable_psi c).comp (by fun_prop)) (a := w) (b := w) (by rw [hw2]; norm_num)
    rw [← h]
    refine lintegral_congr fun u => lintegral_congr fun v => ?_
    congr 2 <;> ring
  simp_rw [s1]
  -- bring the half gap `v` outside
  have m3 : Measurable fun p : (ℝ × ℝ) × ℝ =>
      psi c (ρ * p.1.1 + σ * w * p.1.2 - σ * w * p.2, ρ * p.1.1 + σ * w * p.1.2 + σ * w * p.2) :=
    (measurable_psi c).comp (by fun_prop)
  have s2 : ∫⁻ x, ∫⁻ u, ∫⁻ v,
        psi c (ρ * x + σ * w * u - σ * w * v, ρ * x + σ * w * u + σ * w * v) ∂γ ∂γ ∂γ
      = ∫⁻ v, ∫⁻ x, ∫⁻ u,
        psi c (ρ * x + σ * w * u - σ * w * v, ρ * x + σ * w * u + σ * w * v) ∂γ ∂γ ∂γ := by
    have t1 := lintegral_prod (μ := γ) (ν := γ) (fun p : ℝ × ℝ => ∫⁻ v,
      psi c (ρ * p.1 + σ * w * p.2 - σ * w * v, ρ * p.1 + σ * w * p.2 + σ * w * v) ∂γ)
      (m3.lintegral_prod_right').aemeasurable
    rw [← t1, lintegral_lintegral_swap (f := fun (p : ℝ × ℝ) (v : ℝ) =>
      psi c (ρ * p.1 + σ * w * p.2 - σ * w * v, ρ * p.1 + σ * w * p.2 + σ * w * v))
      m3.aemeasurable]
    refine lintegral_congr fun v => ?_
    exact lintegral_prod _ ((measurable_psi c).comp (by fun_prop)).aemeasurable
  -- combine the shared part `ξ` with the mean of the noises
  have s3 : ∀ v, ∫⁻ x, ∫⁻ u,
        psi c (ρ * x + σ * w * u - σ * w * v, ρ * x + σ * w * u + σ * w * v) ∂γ ∂γ
      = ∫⁻ x, psi c (a * x - σ * w * v, a * x + σ * w * v) ∂γ := by
    intro v
    have h := rot (φ := fun p => psi c (a * p.1 - σ * w * v, a * p.1 + σ * w * v))
      ((measurable_psi c).comp (by fun_prop)) (a := ρ / a) (b := -(σ * w / a)) (by
        rw [neg_sq, div_pow, div_pow, hb2, ha2]
        have : 1 + ρ ^ 2 ≠ 0 := by positivity
        field_simp; ring)
    simp only [lintegral_const, measure_univ, mul_one] at h
    rw [← h]
    refine lintegral_congr fun x => lintegral_congr fun u => ?_
    have e : a * (ρ / a * x - -(σ * w / a) * u) = ρ * x + σ * w * u := by
      field_simp; ring
    simp only [e]
  rw [s2]
  simp_rw [s3]
  rw [q, hb, qb_lintegral, ← ha]
  exact lintegral_lintegral_swap (f := fun (v x : ℝ) =>
    psi c (a * x - σ * w * v, a * x + σ * w * v))
    ((measurable_psi c).comp (by fun_prop)).aemeasurable

/-! ## The gain -/

/-- What Composite sees: `ξ`. -/
@[reducible] def sigH : MeasurableSpace (ℝ × ℝ) := MeasurableSpace.comap Prod.fst inferInstance

/-- What BlackBox-Induced sees: whether `ξ ≤ c`. -/
@[reducible] def sigF (c : ℝ) : MeasurableSpace (ℝ × ℝ) := MeasurableSpace.comap (fun ω => ω.1 ≤ c) ⊤

/-- The points where the prediction target passes. -/
def passSet (c ρ : ℝ) : Set (ℝ × ℝ) := {ω | ρ * ω.1 + √(1 - ρ ^ 2) * ω.2 ≤ c}

/-- The outcome `f(x)`. -/
noncomputable def resp (c ρ : ℝ) : ℝ × ℝ → ℝ := (passSet c ρ).indicator 1

/-- The points where the measured design passes. -/
def seenSet (c : ℝ) : Set (ℝ × ℝ) := {ω | ω.1 ≤ c}

lemma mSeen (c : ℝ) : MeasurableSet (seenSet c) := measurableSet_le measurable_fst measurable_const

lemma mPass (c ρ : ℝ) : MeasurableSet (passSet c ρ) :=
  measurableSet_le (by fun_prop) measurable_const

lemma sigH_le : sigH ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) := measurable_fst.comap_le

lemma sigF_set {c : ℝ} {U : Set (ℝ × ℝ)} (hU : MeasurableSet[sigF c] U) :
    U = Set.univ ∨ U = seenSet c ∨ U = (seenSet c)ᶜ ∨ U = ∅ := by
  obtain ⟨T, -, rfl⟩ := hU
  by_cases h1 : True ∈ T <;> by_cases h2 : False ∈ T
  · left; ext ω; by_cases h : ω.1 ≤ c <;> simp [h, h1, h2]
  · right; left; ext ω; by_cases h : ω.1 ≤ c <;> simp [seenSet, h, h1, h2]
  · right; right; left; ext ω; by_cases h : ω.1 ≤ c <;> simp [seenSet, h, h1, h2]
  · right; right; right; ext ω; by_cases h : ω.1 ≤ c <;> simp [h, h1, h2]

lemma mSeenF (c : ℝ) : MeasurableSet[sigF c] (seenSet c) :=
  ⟨{True}, trivial, by ext ω; simp [seenSet]⟩

lemma sigF_le (c : ℝ) : sigF c ≤ sigH := by
  intro U hU
  have h : MeasurableSet[sigH] (seenSet c) := ⟨Set.Iic c, measurableSet_Iic, rfl⟩
  rcases sigF_set hU with rfl | rfl | rfl | rfl
  · exact @MeasurableSet.univ _ sigH
  · exact h
  · exact @MeasurableSet.compl _ _ sigH h
  · exact @MeasurableSet.empty _ sigH

/-- Pass probability. -/
noncomputable def pp (c : ℝ) : ℝ := (γ).real (Set.Iic c)

lemma pr_seen (c : ℝ) : ((γ).prod γ).real (seenSet c) = pp c := by
  have : seenSet c = Set.Iic c ×ˢ Set.univ := by ext ω; simp [seenSet]
  rw [this, measureReal_prod_prod, probReal_univ, mul_one, pp]

lemma pr_pass (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ((γ).prod γ).real (passSet c ρ) = pp c := by
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
    Real.sq_sqrt (by linarith [pow_le_one₀ (n := 2) h0 h1])
  have h := rot (φ := (seenSet c).indicator 1) (measurable_one.indicator (mSeen c))
    (a := ρ) (b := -√(1 - ρ ^ 2)) (by rw [neg_sq, hs]; ring)
  rw [← lintegral_prod _ (measurable_one.indicator (mSeen c)).aemeasurable,
    lintegral_indicator_one (mSeen c)] at h
  rw [← pr_seen, measureReal_def, measureReal_def, ← h, ← lintegral_indicator_one (mPass c ρ),
    lintegral_prod _ (measurable_one.indicator (mPass c ρ)).aemeasurable]
  congr 1
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  simp only [Set.indicator, seenSet, passSet, Set.mem_ofPred_eq, neg_mul, sub_neg_eq_add,
    Pi.one_apply]
  by_cases hc : ρ * x + √(1 - ρ ^ 2) * y ≤ c <;> simp [hc]

lemma pr_seen_fail (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ((γ).prod γ).real (seenSet c \ passSet c ρ) = q c ρ := by
  rw [← q_pair c h0 h1]
  congr 1; ext ω; simp [seenSet, passSet]

lemma pr_both (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ((γ).prod γ).real (seenSet c ∩ passSet c ρ) = pp c - q c ρ := by
  have h := measureReal_inter_add_sdiff (μ := (γ).prod γ) (s := seenSet c) (mPass c ρ)
  rw [pr_seen, pr_seen_fail c h0 h1] at h; linarith

lemma pr_flip (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ((γ).prod γ).real ((seenSet c)ᶜ ∩ passSet c ρ) = q c ρ := by
  have h := measureReal_inter_add_sdiff (μ := (γ).prod γ) (s := passSet c ρ) (mSeen c)
  rw [pr_pass c h0 h1, Set.inter_comm, pr_both c h0 h1, Set.sdiff_eq, Set.inter_comm] at h
  linarith

lemma memLp_resp (c ρ : ℝ) : MemLp (resp c ρ) 2 ((γ).prod γ) :=
  (memLp_const (1 : ℝ)).indicator (mPass c ρ).nullMeasurableSet

lemma int_resp_on (c ρ : ℝ) {U : Set (ℝ × ℝ)} :
    ∫ ω in U, resp c ρ ω ∂((γ).prod γ) = ((γ).prod γ).real (U ∩ passSet c ρ) := by
  rw [resp, integral_indicator_one (mPass c ρ), measureReal_restrict_apply (mPass c ρ),
    Set.inter_comm]

open Classical in
/-- BlackBox-Induced's prediction: `(p-q)/p` after a pass, `q/(1-p)` after a fail. -/
noncomputable def predF (c ρ : ℝ) (ω : ℝ × ℝ) : ℝ :=
  if ω ∈ seenSet c then (pp c - q c ρ) / pp c else q c ρ / (1 - pp c)

lemma predF_on (c ρ : ℝ) {g : ℝ → ℝ → ℝ} :
    ∫ ω in seenSet c, g (resp c ρ ω) (predF c ρ ω) ∂((γ).prod γ)
      = ∫ ω in seenSet c, g (resp c ρ ω) ((pp c - q c ρ) / pp c) ∂((γ).prod γ) :=
  setIntegral_congr_fun (mSeen c) fun ω h => by simp only [predF, ite_eq_left h]

lemma predF_off (c ρ : ℝ) {g : ℝ → ℝ → ℝ} :
    ∫ ω in (seenSet c)ᶜ, g (resp c ρ ω) (predF c ρ ω) ∂((γ).prod γ)
      = ∫ ω in (seenSet c)ᶜ, g (resp c ρ ω) (q c ρ / (1 - pp c)) ∂((γ).prod γ) :=
  setIntegral_congr_fun (mSeen c).compl fun ω h => by simp only [predF, ite_eq_right h]

lemma pr_unseen (c : ℝ) : ((γ).prod γ).real (seenSet c)ᶜ = 1 - pp c := by
  rw [probReal_compl_eq_one_sub (mSeen c), pr_seen]

lemma sm_predF (c ρ : ℝ) : StronglyMeasurable[sigF c] (predF c ρ) :=
  StronglyMeasurable.ite (mSeenF c) stronglyMeasurable_const stronglyMeasurable_const

lemma memLp_predF (c ρ : ℝ) : MemLp (predF c ρ) 2 ((γ).prod γ) := by
  refine MemLp.of_bound ((sm_predF c ρ).mono ((sigF_le c).trans sigH_le)).aestronglyMeasurable
    (max ‖(pp c - q c ρ) / pp c‖ ‖q c ρ / (1 - pp c)‖) (ae_of_all _ fun ω => ?_)
  unfold predF; split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- `E[f(x) | F]` is `predF`. -/
lemma condExp_F (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (p0 : pp c ≠ 0) (p1 : pp c ≠ 1) :
    predF c ρ =ᵐ[(γ).prod γ] ((γ).prod γ)[resp c ρ | sigF c] := by
  have p2 : 1 - pp c ≠ 0 := sub_ne_zero.2 (Ne.symm p1)
  have iF := (memLp_predF c ρ).integrable one_le_two
  have iR := (memLp_resp c ρ).integrable one_le_two
  have a1 : ∫ ω in seenSet c, predF c ρ ω ∂((γ).prod γ)
      = ∫ ω in seenSet c, resp c ρ ω ∂((γ).prod γ) := by
    rw [predF_on c ρ (g := fun _ b => b), int_resp_on, pr_both c h0 h1, setIntegral_const,
      pr_seen, smul_eq_mul, mul_div_cancel₀ _ p0]
  have a2 : ∫ ω in (seenSet c)ᶜ, predF c ρ ω ∂((γ).prod γ)
      = ∫ ω in (seenSet c)ᶜ, resp c ρ ω ∂((γ).prod γ) := by
    rw [predF_off c ρ (g := fun _ b => b), int_resp_on, pr_flip c h0 h1, setIntegral_const,
      pr_unseen, smul_eq_mul, mul_div_cancel₀ _ p2]
  refine ae_eq_condExp_of_forall_setIntegral_eq ((sigF_le c).trans sigH_le) iR
    (fun _ _ _ => iF.integrableOn) (fun U hU _ => ?_) (sm_predF c ρ).aestronglyMeasurable
  rcases sigF_set hU with rfl | rfl | rfl | rfl
  · rw [setIntegral_univ, setIntegral_univ, ← integral_add_compl (mSeen c) iF,
      ← integral_add_compl (mSeen c) iR, a1, a2]
  · exact a1
  · exact a2
  · simp

/-- Mean squared error of BlackBox-Induced. -/
lemma mse_F (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (p0 : pp c ≠ 0) (p1 : pp c ≠ 1) :
    ∫ ω, (resp c ρ ω - predF c ρ ω) ^ 2 ∂((γ).prod γ)
      = 2 * q c ρ - q c ρ ^ 2 / (pp c * (1 - pp c)) := by
  have p2 : 1 - pp c ≠ 0 := sub_ne_zero.2 (Ne.symm p1)
  have iR := (memLp_resp c ρ).integrable one_le_two
  have e : ∀ (b : ℝ) ω, (resp c ρ ω - b) ^ 2 = b ^ 2 + (1 - 2 * b) * resp c ρ ω := by
    intro b ω
    by_cases h : ω ∈ passSet c ρ
    · simp only [resp, Set.indicator_of_mem h, Pi.one_apply]; ring
    · simp only [resp, Set.indicator_of_notMem h]; ring
  have on : ∀ (U : Set (ℝ × ℝ)) (b : ℝ), ∫ ω in U, (resp c ρ ω - b) ^ 2 ∂((γ).prod γ)
      = b ^ 2 * ((γ).prod γ).real U
        + (1 - 2 * b) * ((γ).prod γ).real (U ∩ passSet c ρ) := by
    intro U b
    simp_rw [e b]
    rw [integral_add (integrable_const _) (iR.integrableOn.const_mul _), integral_const_mul,
      int_resp_on, setIntegral_const, smul_eq_mul, mul_comm (((γ).prod γ).real U)]
  have i : Integrable (fun ω => (resp c ρ ω - predF c ρ ω) ^ 2) ((γ).prod γ) :=
    ((memLp_resp c ρ).sub (memLp_predF c ρ)).integrable_sq
  rw [← integral_add_compl (mSeen c) i]
  rw [predF_on c ρ (g := fun a b => (a - b) ^ 2), predF_off c ρ (g := fun a b => (a - b) ^ 2),
    on, on, pr_seen, pr_unseen, pr_both c h0 h1, pr_flip c h0 h1]
  field_simp
  ring

/-- Composite's prediction given `ξ = x`. -/
noncomputable def predH (c ρ x : ℝ) : ℝ := (γ).real {n | ρ * x + √(1 - ρ ^ 2) * n ≤ c}

lemma mSlice (c ρ x : ℝ) : MeasurableSet {n : ℝ | ρ * x + √(1 - ρ ^ 2) * n ≤ c} :=
  measurableSet_le (by fun_prop) measurable_const

lemma measurable_predH (c ρ : ℝ) : Measurable (predH c ρ) :=
  (measurable_measure_prodMk_left (ν := γ) (mPass c ρ)).ennreal_toReal

lemma memLp_predH (c ρ : ℝ) : MemLp (fun ω : ℝ × ℝ => predH c ρ ω.1) 2 ((γ).prod γ) :=
  MemLp.of_bound ((measurable_predH c ρ).comp measurable_fst).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [predH, Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

lemma int_resp_slice (c ρ x : ℝ) : ∫ n, resp c ρ (x, n) ∂γ = predH c ρ x := by
  have : (fun n => resp c ρ (x, n)) = {n : ℝ | ρ * x + √(1 - ρ ^ 2) * n ≤ c}.indicator 1 := rfl
  rw [this, integral_indicator_one (mSlice c ρ x), predH]

/-- `E[f(x) | H]` is `predH ξ`. -/
lemma condExp_H (c ρ : ℝ) :
    (fun ω : ℝ × ℝ => predH c ρ ω.1) =ᵐ[(γ).prod γ] ((γ).prod γ)[resp c ρ | sigH] := by
  have iH := (memLp_predH c ρ).integrable one_le_two
  have iR := (memLp_resp c ρ).integrable one_le_two
  refine ae_eq_condExp_of_forall_setIntegral_eq sigH_le iR (fun _ _ _ => iH.integrableOn) ?_ ?_
  · rintro U ⟨T, -, rfl⟩ -
    rw [← Set.prod_univ, setIntegral_prod _ iH.integrableOn, setIntegral_prod _ iR.integrableOn]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Measure.restrict_univ, int_resp_slice, integral_const, probReal_univ, one_smul]
  · have : Measurable[sigH] (fun ω : ℝ × ℝ => predH c ρ ω.1) :=
      (measurable_predH c ρ).comp (comap_measurable Prod.fst)
    exact this.stronglyMeasurable.aestronglyMeasurable

/-- Mean squared error of Composite: `q(ρ²)`. -/
lemma mse_H (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫ ω, (resp c ρ ω - predH c ρ ω.1) ^ 2 ∂((γ).prod γ) = q c (ρ ^ 2) := by
  have hle : ∀ x, predH c ρ x ≤ 1 := fun x => measureReal_le_one
  have hnn : ∀ x, 0 ≤ predH c ρ x := fun x => measureReal_nonneg
  have in1 : ∀ x, ∫ n, (resp c ρ (x, n) - predH c ρ x) ^ 2 ∂γ
      = predH c ρ x * (1 - predH c ρ x) := by
    intro x
    have e : ∀ n, (resp c ρ (x, n) - predH c ρ x) ^ 2
        = predH c ρ x ^ 2 + (1 - 2 * predH c ρ x) * resp c ρ (x, n) := by
      intro n
      by_cases h : (x, n) ∈ passSet c ρ
      · simp only [resp, Set.indicator_of_mem h, Pi.one_apply]; ring
      · simp only [resp, Set.indicator_of_notMem h]; ring
    have i : Integrable (fun n => resp c ρ (x, n)) γ :=
      (integrable_const (1 : ℝ)).indicator (mSlice c ρ x)
    simp_rw [e]
    rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul, int_resp_slice]
    simp; ring
  have in2 : ∀ x, ENNReal.ofReal (predH c ρ x * (1 - predH c ρ x))
      = ∫⁻ n₁, ∫⁻ n₂, psi c (ρ * x + √(1 - ρ ^ 2) * n₁, ρ * x + √(1 - ρ ^ 2) * n₂) ∂γ ∂γ := by
    intro x
    rw [← prob_eq c (A := fun p => ρ * x + √(1 - ρ ^ 2) * p.1)
      (B := fun p => ρ * x + √(1 - ρ ^ 2) * p.2) (by fun_prop) (by fun_prop)]
    have hset : {p : ℝ × ℝ | ρ * x + √(1 - ρ ^ 2) * p.1 ≤ c ∧ c < ρ * x + √(1 - ρ ^ 2) * p.2}
        = {n : ℝ | ρ * x + √(1 - ρ ^ 2) * n ≤ c} ×ˢ {n : ℝ | ρ * x + √(1 - ρ ^ 2) * n ≤ c}ᶜ := by
      ext p; simp
    rw [hset, ← ofReal_measureReal, measureReal_prod_prod,
      probReal_compl_eq_one_sub (mSlice c ρ x)]
    rfl
  have i := ((memLp_resp c ρ).sub (memLp_predH c ρ)).integrable_sq
  simp only [Pi.sub_apply] at i
  rw [integral_prod _ i]
  simp only [in1]
  have hq0 : 0 ≤ q c (ρ ^ 2) := measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (hnn x) (sub_nonneg.2 (hle x)))
    ((measurable_predH c ρ).mul (measurable_const.sub (measurable_predH c ρ))).aestronglyMeasurable]
  simp_rw [in2]
  rw [q_two_draws c h0 h1, ENNReal.toReal_ofReal hq0]

/-- **The exact gate formula**, equation (4) of the note. -/
theorem gate_exact (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (p0 : pp c ≠ 0) (p1 : pp c ≠ 1) :
    gain ((γ).prod γ) (sigF c) sigH (resp c ρ)
      = 2 * q c ρ - q c (ρ ^ 2) - q c ρ ^ 2 / (pp c * (1 - pp c)) := by
  have eF : ∫ ω, (resp c ρ ω - (((γ).prod γ)[resp c ρ | sigF c]) ω) ^ 2 ∂((γ).prod γ)
      = ∫ ω, (resp c ρ ω - predF c ρ ω) ^ 2 ∂((γ).prod γ) :=
    integral_congr_ae (by filter_upwards [condExp_F c h0 h1 p0 p1] with ω h; rw [h])
  have eH : ∫ ω, (resp c ρ ω - (((γ).prod γ)[resp c ρ | sigH]) ω) ^ 2 ∂((γ).prod γ)
      = ∫ ω, (resp c ρ ω - predH c ρ ω.1) ^ 2 ∂((γ).prod γ) :=
    integral_congr_ae (by filter_upwards [condExp_H c ρ] with ω h; rw [← h])
  rw [gain, eF, eH, mse_F c h0 h1 p0 p1, mse_H c h0 h1]; ring

lemma interval_pos (a b : ℝ) (h : a < b) : 0 < (γ).real (Set.Ioc a b) := by
  obtain ⟨ξ, -, e⟩ := gauss_Ioc h
  rw [e]
  exact mul_pos (gaussianPDFReal_pos 0 1 ξ one_ne_zero) (sub_pos.2 h)

lemma pp_pos (c : ℝ) : 0 < pp c :=
  (interval_pos (c - 1) c (by linarith)).trans_le (measureReal_mono fun _ h => h.2)

lemma pp_lt_one (c : ℝ) : pp c < 1 := by
  have h1 := interval_pos c (c + 1) (by linarith)
  have h2 : (γ).real (Set.Ioc c (c + 1)) ≤ (γ).real (Set.Iic c)ᶜ :=
    measureReal_mono fun x h => by simpa using h.1
  rw [probReal_compl_eq_one_sub measurableSet_Iic] at h2
  rw [pp]; linarith

/-- **One gate, end to end**: from the Gaussian model, `Δ/√(1-ρ) → (2-√2) φ(c)/√π`. -/
theorem gate_end_to_end (c : ℝ) :
    Tendsto (fun ρ => gain ((γ).prod γ) (sigF c) sigH (resp c ρ) / √(1 - ρ)) (𝓝[<] 1)
      (𝓝 ((2 - √2) * (phi c / √Real.pi))) := by
  refine (gate_gain c (pp_pos c).ne' (pp_lt_one c).ne).congr' ?_
  filter_upwards [near_one] with ρ hρ
  rw [gate_exact c hρ.1 hρ.2.le (pp_pos c).ne' (pp_lt_one c).ne]

end Quantify
