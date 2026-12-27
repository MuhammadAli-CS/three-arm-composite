/-
The gate formula from the Gaussian processes: several checks, any number of observations for
Composite, one observation for BlackBox-Induced, and the two limits (weak correlation, rare
passes).
-/
import Leanproj.SizeGP
import Leanproj.QuantifyGateExact

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

namespace SizeGP

open Herm Quantify

local notation "γ" => gaussianReal 0 1

/-- `Φ₂(a,b;r)`: standard bivariate normal distribution function with correlation `r`. -/
noncomputable def Phi2 (a b r : ℝ) : ℝ :=
  ((γ).prod γ).real {p | p.1 ≤ a ∧ r * p.1 + √(1 - r ^ 2) * p.2 ≤ b}

lemma mPhi2 (a b r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ≤ a ∧ r * p.1 + √(1 - r ^ 2) * p.2 ≤ b} :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le (f := fun p : ℝ × ℝ => r * p.1 + √(1 - r ^ 2) * p.2) (by fun_prop)
      measurable_const)

lemma Phi2_self (c : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Phi2 c c r = pp c - q c r := by
  rw [← pr_both c h0 h1]; rfl

/-- `Φ₂` as an average of the conditional pass probability. -/
lemma Phi2_eq (a c r : ℝ) : Phi2 a c r = ∫ x, (Set.Iic a).indicator (predH c r) x ∂γ := by
  have h := mPhi2 a c r
  have i : Integrable ({p : ℝ × ℝ | p.1 ≤ a ∧ r * p.1 + √(1 - r ^ 2) * p.2 ≤ c}.indicator
      (1 : ℝ × ℝ → ℝ)) ((γ).prod γ) := (integrable_const (1 : ℝ)).indicator h
  rw [Phi2, ← integral_indicator_one h, integral_prod _ i]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ≤ a
  · have e : (fun y => {p : ℝ × ℝ | p.1 ≤ a ∧ r * p.1 + √(1 - r ^ 2) * p.2 ≤ c}.indicator
        (1 : ℝ × ℝ → ℝ) (x, y)) = {n : ℝ | r * x + √(1 - r ^ 2) * n ≤ c}.indicator 1 := by
      ext y; simp [Set.indicator, hx]
    simp only [e]
    rw [integral_indicator_one (mSlice c r x), Set.indicator_of_mem (Set.mem_Iic.2 hx)]; rfl
  · have e : (fun y => {p : ℝ × ℝ | p.1 ≤ a ∧ r * p.1 + √(1 - r ^ 2) * p.2 ≤ c}.indicator
        (1 : ℝ × ℝ → ℝ) (x, y)) = fun _ => 0 := by
      ext y; simp [Set.indicator, hx]
    simp only [e]
    rw [Set.indicator_of_notMem (by simpa using hx)]; simp

/-- Two draws that are independent given the known part both pass with probability `Φ₂(c,c;ρ²)`. -/
lemma int_predH_sq (c : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫ x, predH c ρ x ^ 2 ∂γ = Phi2 c c (ρ ^ 2) := by
  have hb : ∀ x, ‖predH c ρ x‖ ≤ 1 := fun x => by
    rw [predH, Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have i1 : Integrable (predH c ρ) γ :=
    Integrable.of_bound (measurable_predH c ρ).aestronglyMeasurable 1 (ae_of_all _ hb)
  have i2 : Integrable (fun x => predH c ρ x ^ 2) γ :=
    Integrable.of_bound ((measurable_predH c ρ).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb x))
  have hm := mse_H c h0 h1
  have iR := (memLp_resp c ρ).integrable one_le_two
  have i := ((memLp_resp c ρ).sub (memLp_predH c ρ)).integrable_sq
  simp only [Pi.sub_apply] at i
  rw [integral_prod _ i] at hm
  have in1 : ∀ x, ∫ n, (resp c ρ (x, n) - predH c ρ x) ^ 2 ∂γ
      = predH c ρ x - predH c ρ x ^ 2 := by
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
  simp only [in1] at hm
  rw [integral_sub i1 i2] at hm
  have hp : ∫ x, predH c ρ x ∂γ = pp c := by
    rw [← pr_pass c h0 h1, ← integral_indicator_one (mPass c ρ)]
    change _ = ∫ p, resp c ρ p ∂((γ).prod γ)
    rw [integral_prod _ iR]
    simp only [int_resp_slice]
  rw [Phi2_self c (sq_nonneg _) (pow_le_one₀ h0 h1)]
  linarith

/-! ## Several checks -/

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype ι] {n : ℕ}
  {H : ι → Fin n → Ω → ℝ} {Y : ι → Ω → ℝ}

/-- The pass/fail rule `∏ 1{y_j ≤ a_j}`. -/
noncomputable def gate (a : ι → ℝ) : (ι → ℝ) → ℝ := {y | ∀ j, y j ≤ a j}.indicator 1

lemma mGate (a : ι → ℝ) : MeasurableSet {y : ι → ℝ | ∀ j, y j ≤ a j} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const

lemma measurable_gate (a : ι → ℝ) : Measurable (gate a) := measurable_one.indicator (mGate a)

lemma gate_prod (a y : ι → ℝ) : gate a y = ∏ j, (Set.Iic (a j)).indicator (1 : ℝ → ℝ) (y j) := by
  classical
  by_cases h : ∀ j, y j ≤ a j
  · rw [gate, Set.indicator_of_mem (by exact h)]
    exact (Finset.prod_eq_one fun j _ => by simp [h j]).symm
  · rw [gate, Set.indicator_of_notMem (by exact h)]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm

/-- Standardized thresholds `z_j = (a_j - m_j(x))/s_j`. -/
noncomputable def zz (μ : Measure Ω) (Y : ι → Ω → ℝ) (a : ι → ℝ) (j : ι) : ℝ :=
  (a j - μ[Y j]) / sd μ Y j

variable [IsProbabilityMeasure μ]

lemma std_gate (M : Model μ H Y) (a : ι → ℝ) : std μ Y (gate a) = gate (zz μ Y a) := by
  ext z
  have : (∀ j, μ[Y j] + sd μ Y j * z j ≤ a j) ↔ ∀ j, z j ≤ zz μ Y a j :=
    forall_congr' fun j => by
      rw [zz, le_div_iff₀ (sd_pos M j)]; constructor <;> intro h <;> linarith
  by_cases h : ∀ j, z j ≤ zz μ Y a j
  · rw [std, gate, gate, Set.indicator_of_mem (by exact this.2 h), Set.indicator_of_mem (by exact h)]
    rfl
  · rw [std, gate, gate, Set.indicator_of_notMem (by exact fun k => h (this.1 k)),
      Set.indicator_of_notMem (by exact h)]

lemma memLp_gate (M : Model μ H Y) (a : ι → ℝ) : MemLp (fun ω => gate a fun j => Y j ω) 2 μ := by
  refine MemLp.of_bound ((measurable_gate a).comp (measurable_pi_iff.2 M.mY)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)
  rw [gate]; unfold Set.indicator; split_ifs <;> simp

lemma P_gate (r c u : ι → ℝ) : P r (gate c) u = ∏ j, predH (c j) (r j) (u j) := by
  simp only [P, gate_prod]
  rw [integral_fintype_prod_eq_prod
    (f := fun j x => (Set.Iic (c j)).indicator (1 : ℝ → ℝ) (r j * u j + cs (r j) * x))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have e : (fun x => (Set.Iic (c j)).indicator (1 : ℝ → ℝ) (r j * u j + cs (r j) * x))
      = {n : ℝ | r j * u j + √(1 - r j ^ 2) * n ≤ c j}.indicator 1 := by
    ext x; simp [Set.indicator, cs]
  rw [e, integral_indicator_one (mSlice _ _ _), predH]

/-- The pass probability `p = ∏ Φ(z_j)`. -/
lemma pass_prob (M : Model μ H Y) (a : ι → ℝ) :
    ∫ ω, gate a (fun j => Y j ω) ∂μ = ∏ j, pp (zz μ Y a j) := by
  rw [mean_eq M (measurable_gate a), std_gate M, c0]
  simp only [gate_prod]
  rw [integral_fintype_prod_eq_prod
    (f := fun j x => (Set.Iic (zz μ Y a j)).indicator (1 : ℝ → ℝ) x)]
  exact Finset.prod_congr rfl fun j _ => integral_indicator_one measurableSet_Iic

/-- **Gates, Composite's part, any number of checks and observations**:
`Var E[f|H] = ∏ Φ₂(z_j, z_j; R_j²) - p²`. -/
theorem gate_composite (M : Model μ H Y) (a : ι → ℝ) :
    Var[μ[fun ω => gate a fun j => Y j ω | sigH H]; μ]
      = ∏ j, Phi2 (zz μ Y a j) (zz μ Y a j) (R μ H Y j ^ 2) - (∏ j, pp (zz μ Y a j)) ^ 2 := by
  have hf := memLp_gate M a
  have hML := Quantify.memLp_ce (μ := μ) hf (sigH H)
  rw [variance_eq_sub hML, integral_condExp (sigH_le M), pass_prob M]
  congr 1
  have h5 := transfer_D M (k := fun d => psi μ H Y (gate a) d ^ 2)
    ((measurable_psi (measurable_gate a)).pow_const 2)
  simp only [psi_scaled, std_gate M, P_gate, ← Finset.prod_pow] at h5
  rw [integral_fintype_prod_eq_prod
    (f := fun j x => predH (zz μ Y a j) (R μ H Y j) x ^ 2)] at h5
  simp_rw [int_predH_sq _ (R_nonneg M _) (one M _).1] at h5
  rw [← h5]
  refine integral_congr_ae ?_
  filter_upwards [condExp_eq M (measurable_gate a) (hf.integrable one_le_two)] with ω h
  rw [Pi.pow_apply, h]

/-! ## One bit of data -/

/-- What a predictor explains from the single bit `1_A`: `Cov(f,1_A)²/Var 1_A`. -/
theorem var_bit {f : Ω → ℝ} (hf : MemLp f 2 μ) {A : Set Ω} (hA : MeasurableSet A)
    (p0 : μ.real A ≠ 0) (p1 : μ.real A ≠ 1) :
    Var[μ[f | MeasurableSpace.comap (fun ω => ω ∈ A) ⊤]; μ]
      = (∫ ω in A, f ω ∂μ - μ.real A * ∫ ω, f ω ∂μ) ^ 2 / (μ.real A * (1 - μ.real A)) := by
  classical
  set 𝓕 : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => ω ∈ A) ⊤ with h𝓕
  have hAF : MeasurableSet[𝓕] A := ⟨{True}, trivial, by ext ω; simp⟩
  have hsets : ∀ U, MeasurableSet[𝓕] U → U = Set.univ ∨ U = A ∨ U = Aᶜ ∨ U = ∅ := by
    rintro U ⟨T, -, rfl⟩
    by_cases h1 : True ∈ T <;> by_cases h2 : False ∈ T
    · left; ext ω; by_cases h : ω ∈ A <;> simp [h, h1, h2]
    · right; left; ext ω; by_cases h : ω ∈ A <;> simp [h, h1, h2]
    · right; right; left; ext ω; by_cases h : ω ∈ A <;> simp [h, h1, h2]
    · right; right; right; ext ω; by_cases h : ω ∈ A <;> simp [h, h1, h2]
  have hle : 𝓕 ≤ m₀ := by
    intro U hU
    rcases hsets U hU with rfl | rfl | rfl | rfl
    exacts [MeasurableSet.univ, hA, @MeasurableSet.compl _ _ m₀ hA, @MeasurableSet.empty _ m₀]
  set p := μ.real A with hp
  have p2 : 1 - p ≠ 0 := sub_ne_zero.2 (Ne.symm p1)
  have hc : μ.real Aᶜ = 1 - p := probReal_compl_eq_one_sub hA
  set x := (∫ ω in A, f ω ∂μ) / p with hx
  set y := (∫ ω in Aᶜ, f ω ∂μ) / (1 - p) with hy
  set F : Ω → ℝ := fun ω => if ω ∈ A then x else y with hF
  have sF : StronglyMeasurable[𝓕] F :=
    StronglyMeasurable.ite hAF stronglyMeasurable_const stronglyMeasurable_const
  have hF2 : MemLp F 2 μ := by
    refine MemLp.of_bound (sF.mono hle).aestronglyMeasurable (max ‖x‖ ‖y‖) (ae_of_all _ fun ω => ?_)
    simp only [hF]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have iF := hF2.integrable one_le_two
  have iF2 := hF2.integrable_sq
  have ifn := hf.integrable one_le_two
  have on : ∀ k : ℝ → ℝ, ∫ ω in A, k (F ω) ∂μ = p * k x := by
    intro k
    rw [setIntegral_congr_fun hA (g := fun _ => k x) fun ω h => by simp [hF, h]]
    simp [hp]
  have off : ∀ k : ℝ → ℝ, ∫ ω in Aᶜ, k (F ω) ∂μ = (1 - p) * k y := by
    intro k
    rw [setIntegral_congr_fun hA.compl (g := fun _ => k y) fun ω h => by
      simp [hF, show ω ∉ A from h]]
    simp [hc]
  have a1 : ∫ ω in A, F ω ∂μ = ∫ ω in A, f ω ∂μ := by
    rw [on fun t => t, hx, mul_div_cancel₀ _ p0]
  have a2 : ∫ ω in Aᶜ, F ω ∂μ = ∫ ω in Aᶜ, f ω ∂μ := by
    rw [off fun t => t, hy, mul_div_cancel₀ _ p2]
  have hce : F =ᵐ[μ] μ[f | 𝓕] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle ifn (fun _ _ _ => iF.integrableOn)
      (fun U hU _ => ?_) sF.aestronglyMeasurable
    rcases hsets U hU with rfl | rfl | rfl | rfl
    · rw [setIntegral_univ, setIntegral_univ, ← integral_add_compl hA iF,
        ← integral_add_compl hA ifn, a1, a2]
    · exact a1
    · exact a2
    · simp
  rw [← variance_congr hce, variance_eq_sub hF2]
  have t1 : μ[F] = p * x + (1 - p) * y := by
    rw [← integral_add_compl hA iF, on fun t => t, off fun t => t]
  have t2 : μ[F ^ 2] = p * x ^ 2 + (1 - p) * y ^ 2 := by
    have := (integral_add_compl hA iF2).symm
    rw [on fun t => t ^ 2, off fun t => t ^ 2] at this
    simpa using this
  have t3 : ∫ ω, f ω ∂μ = p * x + (1 - p) * y := by
    rw [← integral_add_compl hA ifn, hx, hy, mul_div_cancel₀ _ p0, mul_div_cancel₀ _ p2]
  have t4 : ∫ ω in A, f ω ∂μ = p * x := by rw [hx, mul_div_cancel₀ _ p0]
  rw [t1, t2, t3, t4]
  field_simp
  ring

/-! ## One observation -/

section OneObs

variable {H : ι → Fin 1 → Ω → ℝ}

/-- `θ_j = Corr(h_j(x₁), h_j(x))`. -/
noncomputable def th (μ : Measure Ω) (H : ι → Fin 1 → Ω → ℝ) (Y : ι → Ω → ℝ) (j : ι) : ℝ :=
  cov[H j 0, Y j; μ] / (sd μ (fun j => H j 0) j * sd μ Y j)

lemma w_one (M : Model μ H Y) (j : ι) :
    w μ H Y j 0 = cov[H j 0, Y j; μ] / Var[H j 0; μ] := by
  have h := congrFun (Kw M j) 0
  have hv : cov[H j 0, H j 0; μ] = Var[H j 0; μ] := covariance_self (M.mH j 0).aemeasurable
  simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, hv] at h
  have hne : Var[H j 0; μ] ≠ 0 := by
    intro h0
    have hd := M.gram j
    rw [Matrix.det_fin_one, Matrix.of_apply, hv, h0] at hd
    exact not_isUnit_zero hd
  rw [eq_div_iff hne, mul_comm]; exact h

lemma varH_pos (M : Model μ H Y) (j : ι) : 0 < Var[H j 0; μ] := by
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 => ?_
  have hd := M.gram j
  rw [Matrix.det_fin_one, Matrix.of_apply, covariance_self (M.mH j 0).aemeasurable, ← h0] at hd
  exact not_isUnit_zero hd

lemma R_sq_one (M : Model μ H Y) (j : ι) : R μ H Y j ^ 2 = th μ H Y j ^ 2 := by
  have hv := varH_pos M j
  have hy := M.var_pos j
  have hc : cov[H j 0, H j 0; μ] = Var[H j 0; μ] := covariance_self (M.mH j 0).aemeasurable
  have hq : w μ H Y j ⬝ᵥ (Matrix.of fun i k => cov[H j i, H j k; μ]) *ᵥ w μ H Y j
      = cov[H j 0, Y j; μ] ^ 2 / Var[H j 0; μ] := by
    rw [Kw M j]
    simp only [dotProduct, Fin.sum_univ_one, w_one M]; ring
  rw [R, Real.sq_sqrt (by rw [hq]; positivity), hq, th, div_pow, mul_pow, sd_sq M j, sd,
    Real.sq_sqrt hv.le, div_div]

/-- Law of the observed value `h_j(x₁)`. -/
lemma lawH0 (M : Model μ H Y) (j : ι) :
    μ.map (H j 0) = (γ).map (fun x => μ[H j 0] + sd μ (fun j => H j 0) j * x) := by
  have s1q : sd μ (fun j => H j 0) j ^ 2 = Var[H j 0; μ] := Real.sq_sqrt (varH_pos M j).le
  have hG : HasGaussianLaw (H j 0) μ := (M.gauss j).fst.eval 0
  rw [hG.map_eq_gaussianReal]
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (sd μ (fun j => H j 0) j)
  have h2 := gaussianReal_map_const_add (μ := 0)
    (v := (Var[H j 0; μ]).toNNReal) (μ[H j 0])
  have h3 : (γ).map (fun x => sd μ (fun j => H j 0) j * x)
      = gaussianReal 0 (Var[H j 0; μ]).toNNReal := by
    rw [h1, mul_zero, mul_one, ← s1q]; congr 1
    exact (Real.toNNReal_of_nonneg (sq_nonneg _)).symm
  rw [← h3, Measure.map_map (by fun_prop) (by fun_prop)] at h2
  refine Eq.trans ?_ h2.symm
  rw [zero_add]

lemma pair_marg (M : Model μ H Y) (a : ι → ℝ) (j : ι) :
    μ.real {ω | H j 0 ω ≤ a j} = pp (zz μ (fun j => H j 0) a j) := by
  have s1 : 0 < sd μ (fun j => H j 0) j := Real.sqrt_pos.2 (varH_pos M j)
  have e : {ω | H j 0 ω ≤ a j} = H j 0 ⁻¹' Set.Iic (a j) := rfl
  rw [e, ← map_measureReal_apply (M.mH j 0) measurableSet_Iic, lawH0 M j,
    map_measureReal_apply (by fun_prop) measurableSet_Iic, pp]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic, zz]
  rw [le_div_iff₀ s1]; constructor <;> intro h <;> linarith

lemma halfplane_iff {a m₁ m₂ s₁ s₂ w t r x y : ℝ} (h1 : 0 < s₁) (h2 : 0 < s₂)
    (hw : w * s₁ = s₂ * t) :
    (m₁ + s₁ * x ≤ a ∧ m₂ + w * (m₁ + s₁ * x - m₁) + s₂ * r * y ≤ a)
      ↔ (x ≤ (a - m₁) / s₁ ∧ t * x + r * y ≤ (a - m₂) / s₂) := by
  rw [le_div_iff₀ h1, le_div_iff₀ h2]
  have e : m₂ + w * (m₁ + s₁ * x - m₁) + s₂ * r * y = m₂ + (t * x + r * y) * s₂ := by
    linear_combination x * hw
  rw [e]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma mHalf (a m w m₁ : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ≤ a ∧ m + w * (p.1 - m₁) + p.2 ≤ a} :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le (f := fun p : ℝ × ℝ => m + w * (p.1 - m₁) + p.2)
      (by fun_prop) measurable_const)

lemma weight_eq {c v s₁ s₂ : ℝ} (h1 : 0 < s₁) (h2 : 0 < s₂) (hv : s₁ ^ 2 = v) :
    c / v * s₁ = s₂ * (c / (s₁ * s₂)) := by
  subst hv; field_simp

/-- The pair `(h_j(x₁), h_j(x))` passes both thresholds with probability `Φ₂(z_{1j}, z_j; θ_j)`. -/
lemma pair_prob (M : Model μ H Y) (a : ι → ℝ) (j : ι) :
    μ.real {ω | H j 0 ω ≤ a j ∧ Y j ω ≤ a j}
      = Phi2 (zz μ (fun j => H j 0) a j) (zz μ Y a j) (th μ H Y j) := by
  have hv := varH_pos M j
  have s1 : 0 < sd μ (fun j => H j 0) j := Real.sqrt_pos.2 hv
  have s2 := sd_pos M j
  have s1q : sd μ (fun j => H j 0) j ^ 2 = Var[H j 0; μ] := Real.sq_sqrt hv.le
  obtain ⟨-, -, lres, hind, -⟩ := one M j
  have hind' : IndepFun (H j 0) (res μ H Y j) μ :=
    hind.comp (measurable_pi_apply 0) measurable_id
  -- law of `(h(x₁), residual)`
  have lH := lawH0 M j
  have law : μ.map (fun ω => (H j 0 ω, res μ H Y j ω)) = ((γ).prod γ).map
      (Prod.map (fun x => μ[H j 0] + sd μ (fun j => H j 0) j * x)
        (fun x => sd μ Y j * cs (R μ H Y j) * x)) := by
    rw [hind'.map_prod_eq_prod_map_map (M.mH j 0).aemeasurable (mres M j).aemeasurable, lH, lres,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have hcs : cs (R μ H Y j) = √(1 - th μ H Y j ^ 2) := by rw [cs, R_sq_one M]
  have hY : ∀ ω, Y j ω = μ[Y j] + w μ H Y j 0 * (H j 0 ω - μ[H j 0]) + res μ H Y j ω := by
    intro ω; simp only [res, D, Fin.sum_univ_one]; ring
  let S : Set (ℝ × ℝ) := {p | p.1 ≤ a j ∧ μ[Y j] + w μ H Y j 0 * (p.1 - μ[H j 0]) + p.2 ≤ a j}
  have mS : MeasurableSet S := mHalf _ _ _ _
  have e1 : {ω | H j 0 ω ≤ a j ∧ Y j ω ≤ a j} = (fun ω => (H j 0 ω, res μ H Y j ω)) ⁻¹' S := by
    ext ω; simp only [S, Set.mem_preimage, Set.mem_setOf_eq, ← hY]
  rw [e1, ← map_measureReal_apply ((M.mH j 0).prodMk (mres M j)) mS, law,
    map_measureReal_apply (by fun_prop) mS, Phi2]
  congr 1
  ext p
  rw [← hcs]
  exact halfplane_iff s1 s2 (by rw [w_one M, th]; exact weight_eq s1 s2 s1q)

/-- The observed score `F`: did the measured design pass? -/
abbrev sigBit (H : ι → Fin 1 → Ω → ℝ) (a : ι → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => ω ∈ {ω | ∀ j, H j 0 ω ≤ a j}) ⊤

/-- **Proposition (pass/fail gates), `n = 1`, any number of checks**, from the Gaussian
processes, with different pass probabilities at the two points. -/
theorem gate_formula (M : Model μ H Y) (a : ι → ℝ) [Nonempty ι] :
    let p := ∏ j, pp (zz μ Y a j)
    let p₁ := ∏ j, pp (zz μ (fun j => H j 0) a j)
    gain μ (sigBit H a) (sigH H) (fun ω => gate a fun j => Y j ω)
      = ∏ j, Phi2 (zz μ Y a j) (zz μ Y a j) (th μ H Y j ^ 2) - p ^ 2
        - (∏ j, Phi2 (zz μ (fun j => H j 0) a j) (zz μ Y a j) (th μ H Y j) - p₁ * p) ^ 2
          / (p₁ * (1 - p₁)) := by
  classical
  intro p p₁
  have hf := memLp_gate M a
  set A : Set Ω := {ω | ∀ j, H j 0 ω ≤ a j} with hA
  have mA : MeasurableSet A := by
    rw [hA, Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (M.mH j 0) measurable_const
  have hle : sigBit H a ≤ sigH H := by
    rintro U ⟨T, -, rfl⟩
    refine ⟨(fun v : ι → Fin 1 → ℝ => ∀ j, v j 0 ≤ a j) ⁻¹' T, ?_, rfl⟩
    have hm : MeasurableSet {v : ι → Fin 1 → ℝ | ∀ j, v j 0 ≤ a j} := by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
    by_cases h1 : True ∈ T <;> by_cases h2 : False ∈ T
    · have e : (fun v : ι → Fin 1 → ℝ => ∀ j, v j 0 ≤ a j) ⁻¹' T = Set.univ := by
        ext v; by_cases h : ∀ j, v j 0 ≤ a j <;> simp [h, h1, h2]
      rw [e]; exact MeasurableSet.univ
    · have e : (fun v : ι → Fin 1 → ℝ => ∀ j, v j 0 ≤ a j) ⁻¹' T = {v | ∀ j, v j 0 ≤ a j} := by
        ext v; by_cases h : ∀ j, v j 0 ≤ a j <;> simp [h, h1, h2]
      rw [e]; exact hm
    · have e : (fun v : ι → Fin 1 → ℝ => ∀ j, v j 0 ≤ a j) ⁻¹' T = {v | ∀ j, v j 0 ≤ a j}ᶜ := by
        ext v; by_cases h : ∀ j, v j 0 ≤ a j <;> simp [h, h1, h2]
      rw [e]; exact hm.compl
    · have e : (fun v : ι → Fin 1 → ℝ => ∀ j, v j 0 ≤ a j) ⁻¹' T = ∅ := by
        ext v; by_cases h : ∀ j, v j 0 ≤ a j <;> simp [h, h1, h2]
      rw [e]; exact MeasurableSet.empty
  -- products over independent components
  have prodrule : ∀ S : ι → Set ((Fin 1 → ℝ) × ℝ), (∀ j, MeasurableSet (S j)) →
      μ.real {ω | ∀ j, ((fun i => H j i ω), Y j ω) ∈ S j}
        = ∏ j, μ.real {ω | ((fun i => H j i ω), Y j ω) ∈ S j} := by
    intro S hS
    have h := M.indep.measure_inter_preimage_eq_mul Finset.univ (sets := S) fun j _ => hS j
    simp only [Measure.real, ← ENNReal.toReal_prod]
    congr 1
    refine Eq.trans ?_ h
    congr 1; ext ω; simp
  have hpA : μ.real A = p₁ := by
    have h := prodrule (fun j => {v | v.1 0 ≤ a j}) fun j =>
      measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) measurable_const
    refine h.trans (Finset.prod_congr rfl fun j _ => ?_)
    have hG : HasGaussianLaw (H j 0) μ := (M.gauss j).fst.eval 0
    have s1 : 0 < sd μ (fun j => H j 0) j := Real.sqrt_pos.2 (varH_pos M j)
    have h2 := pair_marg M a j
    exact h2
  have hboth : ∫ ω in A, gate a (fun j => Y j ω) ∂μ
      = ∏ j, Phi2 (zz μ (fun j => H j 0) a j) (zz μ Y a j) (th μ H Y j) := by
    have h := prodrule (fun j => {v | v.1 0 ≤ a j ∧ v.2 ≤ a j}) fun j =>
      (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) measurable_const).inter
        (measurableSet_le measurable_snd measurable_const)
    have mY : MeasurableSet {ω | ∀ j, Y j ω ≤ a j} := by
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le (M.mY j) measurable_const
    have e : (fun ω => gate a fun j => Y j ω) = {ω | ∀ j, Y j ω ≤ a j}.indicator 1 := by
      ext ω; simp [gate, Set.indicator]
    rw [e, integral_indicator_one mY, measureReal_restrict_apply mY]
    have e2 : {ω | ∀ j, Y j ω ≤ a j} ∩ A
        = {ω | ∀ j, ((fun i => H j i ω), Y j ω) ∈ {v : (Fin 1 → ℝ) × ℝ | v.1 0 ≤ a j ∧ v.2 ≤ a j}} := by
      ext ω; simp only [hA, Set.mem_inter_iff, Set.mem_setOf_eq, ← forall_and, and_comm]
    rw [e2, h]
    exact Finset.prod_congr rfl fun j _ => pair_prob M a j
  have hp10 : p₁ ≠ 0 := (Finset.prod_pos fun j _ => pp_pos _).ne'
  have hp11 : p₁ ≠ 1 := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    have h1 : ∏ j ∈ Finset.univ.erase j₀, pp (zz μ (fun j => H j 0) a j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => (pp_pos _).le) fun j _ => (pp_lt_one _).le
    have h2 := Finset.mul_prod_erase Finset.univ (fun j => pp (zz μ (fun j => H j 0) a j))
      (Finset.mem_univ j₀)
    have h3 := pp_lt_one (zz μ (fun j => H j 0) a j₀)
    have h4 := pp_pos (zz μ (fun j => H j 0) a j₀)
    refine ne_of_lt ?_
    change ∏ j, pp (zz μ (fun j => H j 0) a j) < 1
    rw [← h2]
    nlinarith
  rw [gain_eq_variance hle (sigH_le M) hf, gate_composite M a]
  have hb := var_bit hf mA (by rw [hpA]; exact hp10) (by rw [hpA]; exact hp11)
  rw [hpA, hboth, pass_prob M] at hb
  rw [show sigBit H a = MeasurableSpace.comap (fun ω => ω ∈ A) ⊤ from rfl, hb]
  simp_rw [R_sq_one M]
  rfl

end OneObs

end SizeGP
