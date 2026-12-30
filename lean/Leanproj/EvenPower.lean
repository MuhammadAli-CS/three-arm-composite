/-
The even-power example for every exponent `2b`: the posterior law of the sign given `|h(x₁)|`,
the moment formula, and the conditional variance.
-/
import Leanproj.NearGP

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace SizeGP

open Herm Quantify

local notation "γ" => gaussianReal 0 1

/-! ## Moments -/

/-- `E ζ^{2i} = (2i-1)!!`, `E ζ^{2i+1} = 0`. -/
lemma gauss_moments (i : ℕ) :
    ∫ x, x ^ (2 * i) ∂γ = ((2 * i - 1).doubleFactorial : ℝ) ∧ ∫ x, x ^ (2 * i + 1) ∂γ = 0 := by
  have hrec : ∀ n : ℕ, ∫ x, x ^ (n + 2) ∂γ = (n + 1) * ∫ x, x ^ n ∂γ := by
    intro n
    have h := stein (Polynomial.X ^ (n + 1))
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Nat.add_sub_cancel] at h
    rw [integral_const_mul] at h
    calc _ = ∫ x, x * x ^ (n + 1) ∂γ := by congr 1; ext x; ring
      _ = _ := by rw [h]; push_cast; ring
  induction i with
  | zero => simp [integral_id_gaussianReal]
  | succ i ih =>
    constructor
    · rw [show 2 * (i + 1) = 2 * i + 2 by ring, hrec, ih.1,
        show 2 * i + 2 - 1 = 2 * i + 1 by omega]
      rcases i with _ | i
      · simp
      · rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, Nat.doubleFactorial_add_two,
          show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
        push_cast; ring
    · rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, hrec, ih.2, mul_zero]

lemma sum_even {f : ℕ → ℝ} (h : ∀ i, f (2 * i + 1) = 0) (b : ℕ) :
    ∑ k ∈ Finset.range (2 * b + 1), f k = ∑ i ∈ Finset.range (b + 1), f (2 * i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show 2 * (b + 1) + 1 = 2 * b + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, h, Finset.sum_range_succ _ (b + 1),
      show 2 * b + 1 + 1 = 2 * (b + 1) by ring]
    ring

/-- `E (a + σ ζ)^{2b} = ∑ C(2b,2i) (2i-1)!! σ^{2i} a^{2b-2i}`. -/
theorem moment_formula (a σ : ℝ) (b : ℕ) :
    ∫ x, (a + σ * x) ^ (2 * b) ∂γ = ∑ i ∈ Finset.range (b + 1),
      ((2 * b).choose (2 * i) : ℝ) * ((2 * i - 1).doubleFactorial : ℝ) * (σ ^ 2) ^ i
        * a ^ (2 * b - 2 * i) := by
  have e : ∀ x : ℝ, (a + σ * x) ^ (2 * b) = ∑ k ∈ Finset.range (2 * b + 1),
      (((2 * b).choose k : ℝ) * σ ^ k * a ^ (2 * b - k)) * x ^ k := by
    intro x
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => (int_pow k).const_mul _]
  simp_rw [integral_const_mul]
  rw [sum_even (f := fun k => (((2 * b).choose k : ℝ) * σ ^ k * a ^ (2 * b - k))
    * ∫ x, x ^ k ∂γ) (fun i => by simp only [(gauss_moments i).2, mul_zero])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(gauss_moments i).1, ← pow_mul]; ring

/-! ## The sign given the absolute value -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Posterior probability of the sign `+` given `|h(x₁)| = u`. -/
noncomputable def sgn (m₁ : ℝ) (v : ℝ≥0) (u : ℝ) : ℝ := 1 / (1 + Real.exp (-(2 * (m₁ * u / v))))

/-- Average over the two signs. -/
noncomputable def avg (m₁ : ℝ) (v : ℝ≥0) (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  sgn m₁ v u * ψ u + (1 - sgn m₁ v u) * ψ (-u)

lemma sgn_pos (m₁ : ℝ) (v : ℝ≥0) (u : ℝ) : 0 < sgn m₁ v u := by unfold sgn; positivity

lemma sgn_le (m₁ : ℝ) (v : ℝ≥0) (u : ℝ) : sgn m₁ v u ≤ 1 := by
  unfold sgn; rw [div_le_one (by positivity)]; linarith [Real.exp_pos (-(2 * (m₁ * u / v)))]

lemma sgn_neg (m₁ : ℝ) (v : ℝ≥0) (u : ℝ) : sgn m₁ v (-u) = 1 - sgn m₁ v u := by
  unfold sgn
  have h : Real.exp (-(2 * (m₁ * -u / v))) * Real.exp (-(2 * (m₁ * u / v))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have h1 := Real.exp_pos (-(2 * (m₁ * -u / v)))
  have h2 := Real.exp_pos (-(2 * (m₁ * u / v)))
  generalize Real.exp (-(2 * (m₁ * -u / v))) = A at *
  generalize Real.exp (-(2 * (m₁ * u / v))) = B at *
  have hA : 1 + A ≠ 0 := by positivity
  have hB : 1 + B ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, div_add_div _ _ hA hB, div_eq_one_iff_eq (mul_ne_zero hA hB)]
  linear_combination -h

lemma avg_neg (m₁ : ℝ) (v : ℝ≥0) (ψ : ℝ → ℝ) (u : ℝ) : avg m₁ v ψ (-u) = avg m₁ v ψ u := by
  simp only [avg, sgn_neg, neg_neg]; ring

lemma avg_abs (m₁ : ℝ) (v : ℝ≥0) (ψ : ℝ → ℝ) (u : ℝ) : avg m₁ v ψ |u| = avg m₁ v ψ u := by
  rcases abs_choice u with h | h <;> rw [h]
  exact avg_neg _ _ _ _

/-- Bayes' rule for the sign: `π(u) (p(u) + p(-u)) = p(u)`. -/
lemma bayes (m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ) :
    sgn m₁ v u * (gaussianPDFReal m₁ v u + gaussianPDFReal m₁ v (-u)) = gaussianPDFReal m₁ v u := by
  have h := sign_odds m₁ u v (by exact_mod_cast hv)
  have p1 := Real.exp_pos (-(u - m₁) ^ 2 / (2 * v))
  have p2 := Real.exp_pos (-(-u - m₁) ^ 2 / (2 * v))
  rw [sgn, ← h, gaussianPDFReal, gaussianPDFReal]
  field_simp

lemma sym_vol {f : ℝ → ℝ} {T : Set ℝ} (hT : ∀ x, -x ∈ T ↔ x ∈ T) :
    ∫ x in T, f (-x) = ∫ x in T, f x := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding f T
  rw [← h]
  congr 2
  ext x; exact (hT x).symm

/-- **The posterior mean given `|Z|`** averages `ψ` over the two signs. -/
theorem condExp_abs {Z : Ω → ℝ} (hZ : Measurable Z) {m₁ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (law : μ.map Z = gaussianReal m₁ v) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hi : Integrable (fun ω => ψ (Z ω)) μ) :
    μ[fun ω => ψ (Z ω) | MeasurableSpace.comap (fun ω => |Z ω|) inferInstance]
      =ᵐ[μ] fun ω => avg m₁ v ψ (Z ω) := by
  set p := gaussianPDFReal m₁ v with hp
  have mA : Measurable (avg m₁ v ψ) := by unfold avg sgn; fun_prop
  have hi' : Integrable ψ (gaussianReal m₁ v) := by
    rw [← law]; exact (integrable_map_measure hψ.aestronglyMeasurable hZ.aemeasurable).2 hi
  have toV : ∀ {f : ℝ → ℝ}, Integrable f (gaussianReal m₁ v) ↔ Integrable (fun x => f x * p x) := by
    intro f
    rw [gaussianReal_of_var_ne_zero m₁ hv, integrable_withDensity_iff (measurable_gaussianPDF m₁ v)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, hp]
  have iv := toV.1 hi'
  have ivn : Integrable (fun x => ψ (-x) * p (-x)) := iv.comp_neg
  -- pointwise: `avg(z)(p(z)+p(-z)) = ψ(z)p(z) + ψ(-z)p(-z)`
  have pt : ∀ x, avg m₁ v ψ x * (p x + p (-x)) = ψ x * p x + ψ (-x) * p (-x) := by
    intro x
    have h := bayes m₁ hv x
    rw [← hp] at h
    rw [avg]; linear_combination (ψ x - ψ (-x)) * h
  have pnn : ∀ x, 0 ≤ p x := fun x => gaussianPDFReal_nonneg _ _ _
  have mp : Measurable p := measurable_gaussianPDFReal m₁ v
  have iA : Integrable (fun x => avg m₁ v ψ x * p x) := by
    refine Integrable.mono' (iv.norm.add ivn.norm) (mA.mul mp).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pnn x)]
    calc |avg m₁ v ψ x| * p x ≤ |avg m₁ v ψ x| * (p x + p (-x)) := by
          gcongr; linarith [pnn (-x)]
      _ = |avg m₁ v ψ x * (p x + p (-x))| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (pnn x) (pnn (-x)))]
      _ ≤ _ := by rw [pt]; exact abs_add_le _ _
  have iAm : Integrable (fun ω => avg m₁ v ψ (Z ω)) μ := by
    have := toV.2 iA
    rw [← law] at this
    exact (integrable_map_measure mA.aestronglyMeasurable hZ.aemeasurable).1 this
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((continuous_abs.measurable.comp hZ).comap_le) hi
    (fun _ _ _ => iAm.integrableOn) ?_ ?_
  · rintro U ⟨T, hT, rfl⟩ -
    set S : Set ℝ := (fun x => |x|) ⁻¹' T with hS
    have mS : MeasurableSet S := continuous_abs.measurable hT
    have sS : ∀ x, -x ∈ S ↔ x ∈ S := fun x => by simp [hS]
    have tr : ∀ {f : ℝ → ℝ}, Measurable f →
        ∫ ω in (fun ω => |Z ω|) ⁻¹' T, f (Z ω) ∂μ = ∫ x in S, f x * p x := by
      intro f hf
      have h1 := setIntegral_map (μ := μ) (g := Z) mS hf.aestronglyMeasurable hZ.aemeasurable
      rw [law, gaussianReal_of_var_ne_zero m₁ hv] at h1
      rw [show (fun ω => |Z ω|) ⁻¹' T = Z ⁻¹' S from rfl, ← h1,
        setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF m₁ v)
          (ae_of_all _ fun x => gaussianPDF_lt_top) _ mS]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [toReal_gaussianPDF, smul_eq_mul, hp]; ring
    change ∫ ω in (fun ω => |Z ω|) ⁻¹' T, avg m₁ v ψ (Z ω) ∂μ
      = ∫ ω in (fun ω => |Z ω|) ⁻¹' T, ψ (Z ω) ∂μ
    rw [tr mA, tr hψ]
    -- symmetrize both sides
    have iAn : Integrable (fun x => avg m₁ v ψ x * p (-x)) := by
      have := iA.comp_neg; simpa only [avg_neg] using this
    have e1 := sym_vol (f := fun x => avg m₁ v ψ x * p x) sS
    have e2 := sym_vol (f := fun x => ψ x * p x) sS
    simp only [avg_neg] at e1
    have a1 : ∫ x in S, avg m₁ v ψ x * (p x + p (-x))
        = 2 * ∫ x in S, avg m₁ v ψ x * p x := by
      simp_rw [mul_add]; rw [integral_add iA.integrableOn iAn.integrableOn, e1]; ring
    have a2 : ∫ x in S, (ψ x * p x + ψ (-x) * p (-x)) = 2 * ∫ x in S, ψ x * p x := by
      rw [integral_add iv.integrableOn ivn.integrableOn, e2]; ring
    simp_rw [pt] at a1
    linarith
  · have : (fun ω => avg m₁ v ψ (Z ω)) = (avg m₁ v ψ) ∘ fun ω => |Z ω| := by
      ext ω; exact (avg_abs m₁ v ψ (Z ω)).symm
    rw [this]
    exact (mA.comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable

/-- The even power hides exactly the sign. -/
lemma sigG_pow (Z : Ω → ℝ) {b : ℕ} (hb : 1 ≤ b) : sigG Z (fun z => z ^ (2 * b))
    = MeasurableSpace.comap (fun ω => |Z ω|) inferInstance := by
  have mroot : Measurable fun y : ℝ => |y| ^ ((1 : ℝ) / (2 * b)) := by fun_prop
  refine le_antisymm ?_ ?_
  · rintro U ⟨T, hT, rfl⟩
    refine ⟨(fun x : ℝ => x ^ (2 * b)) ⁻¹' T, (measurable_id.pow_const _) hT, ?_⟩
    ext ω; simp [pow_mul]
  · rintro U ⟨T, hT, rfl⟩
    refine ⟨(fun y : ℝ => |y| ^ ((1 : ℝ) / (2 * b))) ⁻¹' T, mroot hT, ?_⟩
    ext ω
    simp only [Set.mem_preimage]
    have : |Z ω ^ (2 * b)| ^ ((1 : ℝ) / (2 * b)) = |Z ω| := by
      rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      have : ((2 * b : ℕ) : ℝ) * (1 / (2 * b)) = 1 := by
        have : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        push_cast; field_simp
      rw [this, Real.rpow_one]
    rw [this]

/-- `f̂±` of the example: `M(u) = ∑ C(2b,2i)(2i-1)!! vⁱ (β+θu)^{2b-2i}`; `f̂₋ = M(-u)`. -/
noncomputable def powMean (b : ℕ) (v β θ u : ℝ) : ℝ := ∑ i ∈ Finset.range (b + 1),
  ((2 * b).choose (2 * i) : ℝ) * ((2 * i - 1).doubleFactorial : ℝ) * v ^ i
    * (β + θ * u) ^ (2 * b - 2 * i)

/-- **Example (even powers), every `b ≥ 1`.** `Z = h(x₁) ~ N(m₁, s²)` and, given `Z`,
`h(x) = β + θ Z + σ N` with `N` an independent standard normal, `σ² = v`. -/
theorem even_power {Z N : Ω → ℝ} (hZ : Measurable Z) (hN : Measurable N) (hind : IndepFun Z N μ)
    {m₁ : ℝ} {s2 : ℝ≥0} (hs : s2 ≠ 0) (lZ : μ.map Z = gaussianReal m₁ s2) (lN : μ.map N = γ)
    (β θ σ : ℝ) {b : ℕ} (hb : 1 ≤ b) :
    let f := fun ω => (β + θ * Z ω + σ * N ω) ^ (2 * b)
    let M := powMean b (σ ^ 2) β θ
    μ[f | MeasurableSpace.comap Z inferInstance] =ᵐ[μ] (fun ω => M (Z ω)) ∧
    Var[μ[f | MeasurableSpace.comap Z inferInstance]; μ | sigG Z fun z => z ^ (2 * b)]
      =ᵐ[μ] fun ω => (M |Z ω| - M (-|Z ω|)) ^ 2 / (4 * Real.cosh (m₁ * |Z ω| / s2) ^ 2) := by
  intro f M
  have cM : Continuous M := by simp only [M]; unfold powMean; fun_prop
  -- integrability of the score
  have hf : Integrable f μ := by
    have lZN : ∀ (X : Ω → ℝ) (a : ℝ) (w : ℝ≥0), Measurable X → μ.map X = gaussianReal a w →
        MemLp X (2 * b : ℕ) μ := by
      intro X a w hX l
      have h1 := memLp_id_gaussianReal' (μ := a) (v := w) ((2 * b : ℕ) : ENNReal)
        (ENNReal.natCast_ne_top _)
      rw [← l] at h1
      exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).1 h1
    have h1 : MemLp (fun ω => β + θ * Z ω + σ * N ω) (2 * b : ℕ) μ :=
      ((memLp_const β).add ((lZN Z _ _ hZ lZ).const_mul θ)).add ((lZN N _ _ hN lN).const_mul σ)
    refine (h1.integrable_norm_pow (by omega)).congr (ae_of_all _ fun ω => ?_)
    simp only [f, Real.norm_eq_abs, pow_mul, sq_abs]
  -- Composite's prediction
  have hM : μ[f | MeasurableSpace.comap Z inferInstance] =ᵐ[μ] fun ω => M (Z ω) := by
    have hk : StronglyMeasurable fun p : ℝ × ℝ => (β + θ * p.1 + σ * p.2) ^ (2 * b) :=
      Continuous.stronglyMeasurable (by fun_prop)
    have h1 := condExp_prod_ae_eq_integral_condDistrib hZ hN.aemeasurable hk hf
    have h2 := ae_of_ae_map hZ.aemeasurable
      ((indepFun_iff_condDistrib_ae_eq_const hZ.aemeasurable hN.aemeasurable).1 hind)
    filter_upwards [h1, h2] with ω a c
    rw [a, c, Kernel.const_apply, lN]
    exact moment_formula _ _ _
  refine ⟨hM, ?_⟩
  -- all moments of the prediction are finite
  have growth : ∃ C : ℝ, ∀ x, |M x| ≤ C * (1 + |x|) ^ (2 * b) := by
    refine ⟨∑ i ∈ Finset.range (b + 1), |((2 * b).choose (2 * i) : ℝ)
      * ((2 * i - 1).doubleFactorial : ℝ) * (σ ^ 2) ^ i| * (1 + |β| + |θ|) ^ (2 * b), fun x => ?_⟩
    simp only [M, powMean]
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc |((2 * b).choose (2 * i) : ℝ) * ((2 * i - 1).doubleFactorial : ℝ)
      * (σ ^ 2) ^ i|, ← mul_pow]
    gcongr
    have h0 := abs_nonneg x
    have h1 := abs_nonneg β
    have h2 := abs_nonneg θ
    have t : |β + θ * x| ≤ (1 + |β| + |θ|) * (1 + |x|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; nlinarith [mul_nonneg h1 h0]
    have t1 : 1 ≤ (1 + |β| + |θ|) * (1 + |x|) := by nlinarith [mul_nonneg h1 h0, mul_nonneg h2 h0]
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) t _).trans (pow_le_pow_right₀ t1 (Nat.sub_le _ _))
  obtain ⟨C, hC⟩ := growth
  have hM2 : MemLp (fun ω => M (Z ω)) 2 μ := memLp_of_growth hZ lZ cM.measurable hC
  rw [sigG_pow Z hb]
  have hle : MeasurableSpace.comap (fun ω => |Z ω|) inferInstance ≤ m₀ :=
    (continuous_abs.measurable.comp hZ).comap_le
  have hce : MemLp (μ[f | MeasurableSpace.comap Z inferInstance]) 2 μ := hM2.ae_eq hM.symm
  have a1 := condVar_ae_eq_condExp_sq_sub_sq_condExp hle hce
  have a2 : μ[μ[f | MeasurableSpace.comap Z inferInstance] ^ 2 |
      MeasurableSpace.comap (fun ω => |Z ω|) inferInstance] =ᵐ[μ]
      μ[fun ω => M (Z ω) ^ 2 | MeasurableSpace.comap (fun ω => |Z ω|) inferInstance] :=
    condExp_congr_ae (by filter_upwards [hM] with ω h; rw [Pi.pow_apply, h])
  have a3 := condExp_congr_ae (m := MeasurableSpace.comap (fun ω => |Z ω|) inferInstance) hM
  have a4 := condExp_abs hZ hs lZ (ψ := fun x => M x ^ 2) (by fun_prop) hM2.integrable_sq
  have a5 := condExp_abs hZ hs lZ cM.measurable (hM2.integrable one_le_two)
  filter_upwards [a1, a2, a3, a4, a5] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, Pi.pow_apply, h2, h3, h4, h5, ← avg_abs m₁ s2 (fun x => M x ^ 2),
    ← avg_abs m₁ s2 M]
  have hp := sign_prob (m₁ * |Z ω| / s2)
  rw [show 1 / (1 + Real.exp (-(2 * (m₁ * |Z ω| / s2)))) = sgn m₁ s2 |Z ω| from rfl] at hp
  simp only [avg]
  rw [div_eq_mul_one_div, ← hp]; ring

end SizeGP

#print axioms SizeGP.moment_formula
#print axioms SizeGP.condExp_abs
#print axioms SizeGP.even_power
