/-
Theorem 4 of note/vector/vector_theory.tex: a pass/fail gate near a measured point.
Built from the flip lemma (Vector3) and the statements about yes/no variables (Vector4).
-/
import Leanproj.Vector4

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace VectorH

variable {N r : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

/-- `(h_j(x) - h_j(x₁)) / τ` given the data `β`: prediction plus Gaussian remainder. -/
noncomputable def lin (b : J → ℝ) (D : J → Fin (N + 1) → ℝ) (S : J → EuclideanSpace ℝ (Fin r))
    (β : Fin (N + 1) → ℝ) (w : EuclideanSpace ℝ (Fin r)) (j : J) : ℝ := b j + ∑ i, D j i * β i + ⟪S j, w⟫

variable {b : ℝ → J → ℝ} {D : ℝ → J → Fin (N + 1) → ℝ} {S : ℝ → J → EuclideanSpace ℝ (Fin r)}
  {b0 : J → ℝ} {D0 : J → Fin (N + 1) → ℝ} {S0 : J → EuclideanSpace ℝ (Fin r)}

lemma lin_bound (hb : ∀ j, Tendsto (fun τ => b τ j) (𝓝[>] 0) (𝓝 (b0 j)))
    (hD : ∀ j i, Tendsto (fun τ => D τ j i) (𝓝[>] 0) (𝓝 (D0 j i)))
    (hS : ∀ j, Tendsto (fun τ => S τ j) (𝓝[>] 0) (𝓝 (S0 j))) :
    ∃ K τ₀ : ℝ, 0 ≤ K ∧ 0 < τ₀ ∧ ∀ τ ∈ Ioo 0 τ₀, ∀ (β : Fin (N + 1) → ℝ) (w : EuclideanSpace ℝ (Fin r)) j,
      |lin (b τ) (D τ) (S τ) β w j| ≤ K * (1 + ‖β‖ + ‖w‖) := by
  set K0 : J → ℝ := fun j => |b0 j| + ∑ i, |D0 j i| + ‖S0 j‖ + 1
  have hK0 : ∀ j, 0 ≤ K0 j := fun j => by positivity
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j, |b τ j| + ∑ i, |D τ j i| + ‖S τ j‖ < K0 j := by
    refine eventually_all.2 fun j => ?_
    have h := (((hb j).abs).add (tendsto_finsetSum Finset.univ fun i _ => (hD j i).abs)).add
      (hS j).norm
    exact h.eventually_lt_const (by simp only [K0]; linarith)
  obtain ⟨τ₀, h0, hτ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  refine ⟨∑ j, K0 j, τ₀, Finset.sum_nonneg fun j _ => hK0 j, h0, fun τ hτ' β w j => ?_⟩
  have h1 : |b τ j| + ∑ i, |D τ j i| + ‖S τ j‖ < K0 j := hτ hτ' j
  have h2 : K0 j ≤ ∑ j, K0 j := Finset.single_le_sum (fun j _ => hK0 j) (Finset.mem_univ j)
  have h3 : |∑ i, D τ j i * β i| ≤ (∑ i, |D τ j i|) * ‖β‖ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm β i) (abs_nonneg _)
  have h4 : |⟪S τ j, w⟫| ≤ ‖S τ j‖ * ‖w‖ := abs_real_inner_le_norm _ _
  have h5 : 0 ≤ ∑ i, |D τ j i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h6 := abs_nonneg (b τ j)
  have h7 := norm_nonneg (S τ j)
  have hβ := norm_nonneg β
  have hw := norm_nonneg w
  calc |lin (b τ) (D τ) (S τ) β w j|
      ≤ |b τ j| + |∑ i, D τ j i * β i| + |⟪S τ j, w⟫| := abs_add_three _ _ _
    _ ≤ |b τ j| + (∑ i, |D τ j i|) * ‖β‖ + ‖S τ j‖ * ‖w‖ := by gcongr
    _ ≤ (|b τ j| + ∑ i, |D τ j i| + ‖S τ j‖) * (1 + ‖β‖ + ‖w‖) := by
        have := mul_nonneg h6 hβ; have := mul_nonneg h6 hw; have := mul_nonneg h5 hw
        have := mul_nonneg h7 hβ; nlinarith
    _ ≤ (∑ j, K0 j) * (1 + ‖β‖ + ‖w‖) := by
        exact mul_le_mul_of_nonneg_right (h1.le.trans h2) (by positivity)

lemma continuous_lin (b : J → ℝ) (D : J → Fin (N + 1) → ℝ) (S : J → EuclideanSpace ℝ (Fin r)) (j : J) :
    Continuous fun q : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin r) => lin b D S q.1 q.2 j := by
  unfold lin; fun_prop

lemma pert_lin {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {g : Ω' → ℝ} {π : Ω' → EuclideanSpace ℝ (Fin r)}
    (hπ : Measurable π) (hg : ∀ ω, ‖π ω‖ ≤ g ω) {K τ₀ : ℝ} (hK : 0 ≤ K)
    (hb : ∀ j, Tendsto (fun τ => b τ j) (𝓝[>] 0) (𝓝 (b0 j)))
    (hD : ∀ j i, Tendsto (fun τ => D τ j i) (𝓝[>] 0) (𝓝 (D0 j i)))
    (hS : ∀ j, Tendsto (fun τ => S τ j) (𝓝[>] 0) (𝓝 (S0 j)))
    (hB : ∀ τ ∈ Ioo 0 τ₀, ∀ (β : Fin (N + 1) → ℝ) (w : EuclideanSpace ℝ (Fin r)) j,
      |lin (b τ) (D τ) (S τ) β w j| ≤ K * (1 + ‖β‖ + ‖w‖)) :
    Pert ν g K τ₀ (fun τ β ω j => lin (b τ) (D τ) (S τ) β (π ω) j)
      (fun β ω j => lin b0 D0 S0 β (π ω) j) where
  meas τ j := (continuous_lin (b τ) (D τ) (S τ) j).measurable.comp
    (measurable_fst.prodMk (hπ.comp measurable_snd))
  meas0 j := (continuous_lin b0 D0 S0 j).measurable.comp
    (measurable_fst.prodMk (hπ.comp measurable_snd))
  growth τ hτ β ω j := (hB τ hτ β (π ω) j).trans
    (mul_le_mul_of_nonneg_left (by linarith [hg ω]) hK)
  lim β ω j c hc := by
    unfold lin
    refine ((hb j).add (tendsto_finsetSum _ fun i _ => (hD j i).mul ?_)).add
      ((hS j).inner tendsto_const_nhds)
    exact ((continuous_apply i).tendsto β).comp hc

lemma pert_zero {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {g : Ω' → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) {K τ₀ : ℝ} (hK : 0 ≤ K) :
    Pert (N := N) (J := J) ν g K τ₀ (fun _ _ _ _ => 0) (fun _ _ _ => 0) where
  meas _ _ := measurable_const
  meas0 _ := measurable_const
  growth τ _ β ω j := by
    have := hg ω; simp only [abs_zero]; positivity
  lim _ _ _ _ _ := tendsto_const_nhds

/-- The law of the data. -/
noncomputable def law (p : (Fin (N + 1) → ℝ) → ℝ) : Measure (Fin (N + 1) → ℝ) :=
  volume.withDensity fun β => ENNReal.ofReal (p β)

variable {p : (Fin (N + 1) → ℝ) → ℝ} {P : Fin (N + 1) → (Fin N → ℝ) → ℝ}

lemma law_prob (hc : Continuous p) (h0 : ∀ β, 0 ≤ p β) (hi : Integrable p) (h1 : ∫ β, p β = 1) :
    IsProbabilityMeasure (law p) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1, ENNReal.ofReal_one]

lemma integral_law {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [SFinite ν]
    (hc : Continuous p) (h0 : ∀ β, 0 ≤ p β) (φ : (Fin (N + 1) → ℝ) × Ω' → ℝ) :
    ∫ q, φ q ∂((law p).prod ν) = ∫ q, p q.1 * φ q ∂((volume : Measure (Fin (N + 1) → ℝ)).prod ν) := by
  have hm : Measurable fun β => ENNReal.ofReal (p β) := hc.measurable.ennreal_ofReal
  rw [law, prod_withDensity_left hm, integral_withDensity_eq_integral_toReal_smul
    (f := fun z : (Fin (N + 1) → ℝ) × Ω' => ENNReal.ofReal (p z.1))
    (hm.comp measurable_fst) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp [ENNReal.toReal_ofReal (h0 _)]

variable {e : J → Fin (N + 1)} {a : J → ℝ}

/-- The gate at the new point: `(data, ω)` such that every check passes at distance `τ`. -/
def pass (e : J → Fin (N + 1)) (a : J → ℝ) (b : ℝ → J → ℝ) (D : ℝ → J → Fin (N + 1) → ℝ)
    (S : ℝ → J → EuclideanSpace ℝ (Fin r)) (τ : ℝ) : Set ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin r)) :=
  {q | ∀ j, q.1 (e j) + τ * lin (b τ) (D τ) (S τ) q.1 q.2 j ≤ a j}

lemma measurableSet_pass (τ : ℝ) : MeasurableSet (pass e a b D S τ) := by
  have : pass e a b D S τ = ⋂ j, {q | q.1 (e j) + τ * lin (b τ) (D τ) (S τ) q.1 q.2 j ≤ a j} := by
    ext q; simp [pass]
  rw [this]
  refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
  have := (continuous_lin (b τ) (D τ) (S τ) j).measurable
  fun_prop

/-- Mean squared error of Composite and of BlackBox-Induced at distance `τ`. -/
noncomputable def errH (p : (Fin (N + 1) → ℝ) → ℝ) (s : Set ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin r))) : ℝ :=
  ∫ q, (yn s q - (((law p).prod (stdGaussian (EuclideanSpace ℝ (Fin r))))[yn s |
    MeasurableSpace.comap Prod.fst inferInstance]) q) ^ 2 ∂((law p).prod (stdGaussian (EuclideanSpace ℝ (Fin r))))

noncomputable def errF {C : Type*} [MeasurableSpace C] (F : (Fin (N + 1) → ℝ) → C)
    (p : (Fin (N + 1) → ℝ) → ℝ) (s : Set ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin r))) : ℝ :=
  ∫ q, (yn s q - (((law p).prod (stdGaussian (EuclideanSpace ℝ (Fin r))))[yn s |
    MeasurableSpace.comap (fun q : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin r) => F q.1) inferInstance]) q) ^ 2
    ∂((law p).prod (stdGaussian (EuclideanSpace ℝ (Fin r))))

open Classical in
/-- Density of `h_j(x₁)` at the limit `a_j`, times the event that the other checks pass. -/
noncomputable def wgt (p : (Fin (N + 1) → ℝ) → ℝ) (e : J → Fin (N + 1)) (a : J → ℝ) (j : J)
    (y : Fin N → ℝ) : ℝ :=
  p (Fin.insertNth (e j) (a j) y) *
    (if ∀ l, l ≠ j → (Fin.insertNth (e j) (a j) y : Fin (N + 1) → ℝ) (e l) < a l then 1 else 0)

/-- `E|ḣ_j|` given data with `h_j(x₁) = a_j`. -/
noncomputable def absSlope (e : J → Fin (N + 1)) (a : J → ℝ) (b0 : J → ℝ)
    (D0 : J → Fin (N + 1) → ℝ) (S0 : J → EuclideanSpace ℝ (Fin r)) (j : J) (y : Fin N → ℝ) : ℝ :=
  ∫ w, |lin b0 D0 S0 (Fin.insertNth (e j) (a j) y) w j| ∂(stdGaussian (EuclideanSpace ℝ (Fin r)))

section main

lemma integrable_norm_std : Integrable (fun w : EuclideanSpace ℝ (Fin r) => ‖w‖) (stdGaussian (EuclideanSpace ℝ (Fin r))) :=
  (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin r)))).norm

lemma slice_eq {Ω' : Type*} (X0 X0' : (Fin (N + 1) → ℝ) → Ω' → J → ℝ) (j : J)
    (z : (Fin N → ℝ) × Ω') : slice p e a X0 X0' j z = wgt p e a j z.1 *
      |X0 (Fin.insertNth (e j) (a j) z.1) z.2 j - X0' (Fin.insertNth (e j) (a j) z.1) z.2 j| := by
  classical
  unfold slice wgt; congr!

lemma wgt_nonneg (h0 : ∀ β, 0 ≤ p β) (j : J) (y : Fin N → ℝ) : 0 ≤ wgt p e a j y := by
  unfold wgt; split_ifs <;> simp [h0]

lemma integrable_wgt (he : Function.Injective e) (hp : Dens p P) (j : J) :
    Integrable (wgt p e a j) := by
  have h1 : Pert (N := N) (J := J) (stdGaussian (EuclideanSpace ℝ (Fin 0))) (fun _ => 1) 1 1
      (fun _ _ _ _ => 1) (fun _ _ _ => 1) :=
    { meas := fun _ _ => measurable_const
      meas0 := fun _ => measurable_const
      growth := fun τ _ β ω j => by have := norm_nonneg β; rw [abs_one]; linarith
      lim := fun _ _ _ _ _ => tendsto_const_nhds }
  have h2 := pert_zero (N := N) (J := J) (ν := stdGaussian (EuclideanSpace ℝ (Fin 0)))
    (g := fun _ => 1) (K := 1) (τ₀ := 1) (fun _ => zero_le_one) zero_le_one
  have h := (slice_limit (a := a) he hp (fun _ => zero_le_one) (integrable_const _) zero_le_one
    one_pos h1 h2 j).1.integral_prod_left
  refine h.congr (ae_of_all _ fun y => ?_)
  simp [slice_eq]

/-- Composite's error, divided by the distance. -/
theorem errH_limit (he : Function.Injective e) (hp : Dens p P) (hpi : Integrable p)
    (h1 : ∫ β, p β = 1)
    (hb : ∀ j, Tendsto (fun τ => b τ j) (𝓝[>] 0) (𝓝 (b0 j)))
    (hD : ∀ j i, Tendsto (fun τ => D τ j i) (𝓝[>] 0) (𝓝 (D0 j i)))
    (hS : ∀ j, Tendsto (fun τ => S τ j) (𝓝[>] 0) (𝓝 (S0 j))) :
    Tendsto (fun τ => τ⁻¹ * errH p (pass e a b D S τ)) (𝓝[>] 0)
      (𝓝 (∑ j, ∫ y, wgt p e a j y * (‖S0 j‖ / √Real.pi))) := by
  classical
  have := law_prob hp.cont hp.nonneg hpi h1
  obtain ⟨K, τ₀, hK, hτ₀, hB⟩ := lin_bound hb hD hS
  let g : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) → ℝ := fun w => ‖w.1‖ + ‖w.2‖
  have hg0 : ∀ w, 0 ≤ g w := fun w => by positivity
  have hg : Integrable g ((stdGaussian (EuclideanSpace ℝ (Fin r))).prod (stdGaussian (EuclideanSpace ℝ (Fin r)))) :=
    (integrable_norm_std.comp_fst _).add (integrable_norm_std.comp_snd _)
  have hX := pert_lin (ν := (stdGaussian (EuclideanSpace ℝ (Fin r))).prod (stdGaussian (EuclideanSpace ℝ (Fin r)))) (g := g) (π := Prod.fst)
    measurable_fst (fun w => le_add_of_nonneg_right (norm_nonneg _)) hK hb hD hS hB
  have hX' := pert_lin (ν := (stdGaussian (EuclideanSpace ℝ (Fin r))).prod (stdGaussian (EuclideanSpace ℝ (Fin r)))) (g := g) (π := Prod.snd)
    measurable_snd (fun w => le_add_of_nonneg_left (norm_nonneg _)) hK hb hD hS hB
  have hfl := (flip_limit (a := a) he hp hpi hg0 hg hK hτ₀ hX hX').const_mul 2⁻¹
  have hlim : 2⁻¹ * ∑ j, ∫ z, slice p e a
        (fun β (ω : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) j => lin b0 D0 S0 β ω.1 j) (fun β ω j => lin b0 D0 S0 β ω.2 j) j z
        ∂((volume : Measure (Fin N → ℝ)).prod ((stdGaussian (EuclideanSpace ℝ (Fin r))).prod (stdGaussian (EuclideanSpace ℝ (Fin r)))))
      = ∑ j, ∫ y, wgt p e a j y * (‖S0 j‖ / √Real.pi) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_prod _ (slice_limit (a := a) he hp hg0 hg hK hτ₀ hX hX' j).1,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [slice_eq]
    rw [integral_const_mul]
    have : ∀ w : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r), lin b0 D0 S0 (Fin.insertNth (e j) (a j) y) w.1 j
        - lin b0 D0 S0 (Fin.insertNth (e j) (a j) y) w.2 j = ⟪S0 j, w.1⟫ - ⟪S0 j, w.2⟫ := by
      intro w; unfold lin; ring
    simp_rw [this]
    rw [abs_mean_diff]; ring
  rw [hlim] at hfl
  refine hfl.congr fun τ => ?_
  rw [errH, condVar_two_draws (measurableSet_pass τ), integral_law hp.cont hp.nonneg]
  rw [mul_left_comm]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [dec, yn, pass, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  by_cases h : ∀ j, q.1 (e j) + τ * lin (b τ) (D τ) (S τ) q.1 q.2.1 j ≤ a j <;>
  by_cases h' : ∀ j, q.1 (e j) + τ * lin (b τ) (D τ) (S τ) q.1 q.2.2 j ≤ a j <;>
  simp [h, h']

/-- The probability that the gate at distance `τ` and the gate at `x₁` differ. -/
theorem flip_first (he : Function.Injective e) (hp : Dens p P) (hpi : Integrable p)
    (hb : ∀ j, Tendsto (fun τ => b τ j) (𝓝[>] 0) (𝓝 (b0 j)))
    (hD : ∀ j i, Tendsto (fun τ => D τ j i) (𝓝[>] 0) (𝓝 (D0 j i)))
    (hS : ∀ j, Tendsto (fun τ => S τ j) (𝓝[>] 0) (𝓝 (S0 j))) :
    (∀ j, Integrable fun y => wgt p e a j y * absSlope e a b0 D0 S0 j y) ∧
    Tendsto (fun τ => τ⁻¹ * ∫ q, |yn (pass e a b D S τ) q - yn (pass e a b D S 0) q|
        ∂((law p).prod (stdGaussian (EuclideanSpace ℝ (Fin r))))) (𝓝[>] 0)
      (𝓝 (∑ j, ∫ y, wgt p e a j y * absSlope e a b0 D0 S0 j y)) := by
  classical
  obtain ⟨K, τ₀, hK, hτ₀, hB⟩ := lin_bound hb hD hS
  have hX := pert_lin (ν := stdGaussian (EuclideanSpace ℝ (Fin r))) (g := fun w => ‖w‖) (π := id)
    measurable_id (fun w => le_rfl) hK hb hD hS hB
  have hX' := pert_zero (N := N) (J := J) (ν := stdGaussian (EuclideanSpace ℝ (Fin r))) (g := fun w => ‖w‖) (τ₀ := τ₀)
    (fun w => norm_nonneg w) hK
  have hs : ∀ j y, ∫ w, slice p e a (fun β (ω : EuclideanSpace ℝ (Fin r)) j => lin b0 D0 S0 β (id ω) j)
      (fun _ _ _ => 0) j (y, w) ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) = wgt p e a j y * absSlope e a b0 D0 S0 j y := by
    intro j y
    simp only [slice_eq, sub_zero, id]
    rw [integral_const_mul]; rfl
  have hsl := fun j => (slice_limit (a := a) he hp (fun w => norm_nonneg w) integrable_norm_std
    hK hτ₀ hX hX' j).1
  refine ⟨fun j => (hsl j).integral_prod_left.congr (ae_of_all _ fun y => hs j y), ?_⟩
  have hfl := flip_limit (a := a) he hp hpi (fun w => norm_nonneg w) integrable_norm_std
    hK hτ₀ hX hX'
  have hlim : ∑ j, ∫ z, slice p e a (fun β (ω : EuclideanSpace ℝ (Fin r)) j => lin b0 D0 S0 β (id ω) j)
        (fun _ _ _ => 0) j z ∂((volume : Measure (Fin N → ℝ)).prod (stdGaussian (EuclideanSpace ℝ (Fin r))))
      = ∑ j, ∫ y, wgt p e a j y * absSlope e a b0 D0 S0 j y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_prod _ (hsl j)]
    exact integral_congr_ae (ae_of_all _ fun y => hs j y)
  rw [hlim] at hfl
  refine hfl.congr fun τ => ?_
  rw [integral_law hp.cont hp.nonneg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [dec, yn, pass, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, id, zero_mul,
    mul_zero, add_zero]
  by_cases h : ∀ j, q.1 (e j) + τ * lin (b τ) (D τ) (S τ) q.1 q.2 j ≤ a j <;>
  by_cases h' : ∀ j, q.1 (e j) ≤ a j <;>
  simp [h, h']

variable {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- BlackBox-Induced's error, divided by the distance. The scores `F` take finitely many values and
determine whether `x₁` passes. -/
theorem errF_limit (he : Function.Injective e) (hp : Dens p P) (hpi : Integrable p)
    (h1 : ∫ β, p β = 1)
    (hb : ∀ j, Tendsto (fun τ => b τ j) (𝓝[>] 0) (𝓝 (b0 j)))
    (hD : ∀ j i, Tendsto (fun τ => D τ j i) (𝓝[>] 0) (𝓝 (D0 j i)))
    (hS : ∀ j, Tendsto (fun τ => S τ j) (𝓝[>] 0) (𝓝 (S0 j)))
    {F : (Fin (N + 1) → ℝ) → C} (hF : Measurable F)
    (hG : ∃ A : Set C, ∀ β, (∀ j, β (e j) ≤ a j) ↔ F β ∈ A) :
    Tendsto (fun τ => τ⁻¹ * errF F p (pass e a b D S τ)) (𝓝[>] 0)
      (𝓝 (∑ j, ∫ y, wgt p e a j y * absSlope e a b0 D0 S0 j y)) := by
  classical
  have := law_prob hp.cont hp.nonneg hpi h1
  obtain ⟨A, hA⟩ := hG
  set μ := (law p).prod (stdGaussian (EuclideanSpace ℝ (Fin r))) with hμ
  have hF' : Measurable fun q : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin r) => F q.1 := hF.comp measurable_fst
  have hGm : StronglyMeasurable[MeasurableSpace.comap
      (fun q : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin r) => F q.1) inferInstance] (yn (pass e a b D S 0)) := by
    have : yn (pass e a b D S 0)
        = (A.indicator (1 : C → ℝ)) ∘ fun q : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin r) => F q.1 := by
      funext q
      have h := hA q.1
      simp only [yn, pass, Set.indicator_apply, Set.mem_ofPred_eq, zero_mul, add_zero, h,
        Function.comp, Pi.one_apply]
    rw [this]
    exact ((measurable_of_finite _).comp (comap_measurable _)).stronglyMeasurable
  set c := ∑ x, ((μ.map fun q : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin r) => F q.1).real {x})⁻¹
  set R : ℝ → ℝ := fun τ => ∫ q, |yn (pass e a b D S τ) q - yn (pass e a b D S 0) q| ∂μ
  set L := ∑ j, ∫ y, wgt p e a j y * absSlope e a b0 D0 S0 j y
  have hR : Tendsto (fun τ => τ⁻¹ * R τ) (𝓝[>] 0) (𝓝 L) :=
    (flip_first (a := a) he hp hpi hb hD hS).2
  have hbd : ∀ τ, |errF F p (pass e a b D S τ) - R τ| ≤ c * R τ ^ 2 := by
    intro τ
    have h := condVar_finite (μ := μ) hF' (memLp_yn (measurableSet_pass (e := e) (a := a) (b := b)
      (D := D) (S := S) τ)) (memLp_yn (measurableSet_pass (e := e) (a := a) (b := b)
      (D := D) (S := S) 0)) hGm
    have h2 : ∫ q, (yn (pass e a b D S τ) q - yn (pass e a b D S 0) q) ^ 2 ∂μ = R τ := by
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      by_cases h : q ∈ pass e a b D S τ <;> by_cases h' : q ∈ pass e a b D S 0 <;>
        simp [yn, h, h']
    rw [h2] at h
    exact h
  have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun τ => c * (τ⁻¹ * R τ) ^ 2 * τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hR.pow 2).const_mul c).mul hid
  have hd : Tendsto (fun τ => τ⁻¹ * errF F p (pass e a b D S τ) - τ⁻¹ * R τ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hτ')]
    calc τ⁻¹ * |errF F p (pass e a b D S τ) - R τ| ≤ τ⁻¹ * (c * R τ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbd τ) (inv_pos.2 hτ').le
      _ = c * (τ⁻¹ * R τ) ^ 2 * τ := by field_simp
  simpa using hd.add hR

/-- **Theorem 4.** `N + 1` real data with a positive density, a gate with checks `j ∈ J`, and scores
`F` with finitely many values that include the gate at `x₁`. The gain divided by the distance
converges to the stated constant, which is positive as soon as one check has an uncertain slope, and
in the limit the gain is at least `1 - 1/√2` of BlackBox-Induced's error. -/
theorem gate_near_data (he : Function.Injective e) (hp : Dens p P) (hpi : Integrable p)
    (h1 : ∫ β, p β = 1) (hpos : ∀ β, 0 < p β)
    (hb : ∀ j, Tendsto (fun τ => b τ j) (𝓝[>] 0) (𝓝 (b0 j)))
    (hD : ∀ j i, Tendsto (fun τ => D τ j i) (𝓝[>] 0) (𝓝 (D0 j i)))
    (hS : ∀ j, Tendsto (fun τ => S τ j) (𝓝[>] 0) (𝓝 (S0 j)))
    {F : (Fin (N + 1) → ℝ) → C} (hF : Measurable F)
    (hG : ∃ A : Set C, ∀ β, (∀ j, β (e j) ≤ a j) ↔ F β ∈ A) :
    Tendsto (fun τ => τ⁻¹ * (errF F p (pass e a b D S τ) - errH p (pass e a b D S τ))) (𝓝[>] 0)
      (𝓝 (∑ j, ∫ y, wgt p e a j y * (absSlope e a b0 D0 S0 j y - ‖S0 j‖ / √Real.pi))) ∧
    ((∃ j, S0 j ≠ 0) →
      0 < ∑ j, ∫ y, wgt p e a j y * (absSlope e a b0 D0 S0 j y - ‖S0 j‖ / √Real.pi) ∧
      ∃ ℓ, 1 - 1 / √2 ≤ ℓ ∧
        Tendsto (fun τ => (errF F p (pass e a b D S τ) - errH p (pass e a b D S τ))
          / errF F p (pass e a b D S τ)) (𝓝[>] 0) (𝓝 ℓ)) := by
  classical
  have iw := fun j => integrable_wgt (a := a) he hp j
  have iA := (flip_first (a := a) he hp hpi hb hD hS).1
  have lH := errH_limit (a := a) he hp hpi h1 hb hD hS
  have lF := errF_limit (a := a) he hp hpi h1 hb hD hS hF hG
  set LF := ∑ j, ∫ y, wgt p e a j y * absSlope e a b0 D0 S0 j y with hLF
  set LH := ∑ j, ∫ y, wgt p e a j y * (‖S0 j‖ / √Real.pi) with hLH
  have hL : ∑ j, ∫ y, wgt p e a j y * (absSlope e a b0 D0 S0 j y - ‖S0 j‖ / √Real.pi)
      = LF - LH := by
    rw [hLF, hLH, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_sub (iA j) ((iw j).mul_const _)]
    simp_rw [mul_sub]
  have hG' : Tendsto (fun τ => τ⁻¹ * (errF F p (pass e a b D S τ) - errH p (pass e a b D S τ)))
      (𝓝[>] 0) (𝓝 (LF - LH)) := by
    simp_rw [mul_sub]; exact lF.sub lH
  rw [hL]
  refine ⟨hG', fun ⟨j₀, hj₀⟩ => ?_⟩
  -- the comparison `LH ≤ LF / √2`
  have hs2 : √(2 / Real.pi) = √2 / √Real.pi := Real.sqrt_div (by norm_num) _
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2pos : 0 < √2 := by positivity
  have hpt : ∀ j y, √2 * (‖S0 j‖ / √Real.pi) ≤ absSlope e a b0 D0 S0 j y := by
    intro j y
    have h := abs_mean_shift (b0 j + ∑ i, D0 j i * (Fin.insertNth (e j) (a j) y : Fin (N + 1) → ℝ) i)
      (S0 j)
    rw [hs2] at h
    calc √2 * (‖S0 j‖ / √Real.pi) = ‖S0 j‖ * (√2 / √Real.pi) := by ring
      _ ≤ _ := h
  have hle : √2 * LH ≤ LF := by
    rw [hLF, hLH, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← integral_const_mul]
    refine integral_mono (((iw j).mul_const _).const_mul _) (iA j) fun y => ?_
    calc √2 * (wgt p e a j y * (‖S0 j‖ / √Real.pi))
        = wgt p e a j y * (√2 * (‖S0 j‖ / √Real.pi)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpt j y) (wgt_nonneg hp.nonneg j y)
  -- positivity
  have hHpos : 0 < LH := by
    have hnn : ∀ j, 0 ≤ ∫ y, wgt p e a j y * (‖S0 j‖ / √Real.pi) := fun j =>
      integral_nonneg fun y => mul_nonneg (wgt_nonneg hp.nonneg j y) (by positivity)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₀))
    have hc : 0 < ‖S0 j₀‖ / √Real.pi := div_pos (norm_pos_iff.2 hj₀) (by positivity)
    rw [integral_mul_const]
    refine mul_pos ?_ hc
    rw [integral_pos_iff_support_of_nonneg (fun y => wgt_nonneg hp.nonneg j₀ y) (iw j₀)]
    let U : Set (Fin N → ℝ) := {y | ∀ l, l ≠ j₀ →
      (Fin.insertNth (e j₀) (a j₀) y : Fin (N + 1) → ℝ) (e l) < a l}
    have hUo : IsOpen U := by
      have : U = ⋂ l, ⋂ _ : l ≠ j₀,
          {y | (Fin.insertNth (e j₀) (a j₀) y : Fin (N + 1) → ℝ) (e l) < a l} := by
        ext y; simp [U]
      rw [this]
      refine isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => ?_
      refine isOpen_lt ?_ continuous_const
      have hc : Continuous fun y : Fin N → ℝ =>
          (Fin.insertNth (e j₀) (a j₀) y : Fin (N + 1) → ℝ) :=
        Continuous.finInsertNth (A := fun _ => ℝ) (e j₀) continuous_const continuous_id
      exact (continuous_apply (e l)).comp hc
    have hUne : U.Nonempty := by
      obtain ⟨m, hm⟩ := (Set.finite_range a).bddBelow
      refine ⟨fun _ => m - 1, fun l hl => ?_⟩
      have hel : e l ≠ e j₀ := fun h => hl (he h)
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hel
      rw [← hz, Fin.insertNth_apply_succAbove]
      have := hm ⟨l, rfl⟩
      linarith
    refine lt_of_lt_of_le (hUo.measure_pos volume hUne) (measure_mono fun y hy => ?_)
    have : wgt p e a j₀ y = p (Fin.insertNth (e j₀) (a j₀) y) := by
      have hy' : ∀ l, l ≠ j₀ →
          (Fin.insertNth (e j₀) (a j₀) y : Fin (N + 1) → ℝ) (e l) < a l := hy
      unfold wgt
      split_ifs with h
      · rw [mul_one]
    rw [Function.mem_support, this]
    exact (hpos _).ne'
  have hFpos : 0 < LF := lt_of_lt_of_le (mul_pos h2pos hHpos) hle
  have h12 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨by nlinarith, (LF - LH) / LF, ?_, ?_⟩
  · rw [sub_div, div_self hFpos.ne']
    have : LH / LF ≤ 1 / √2 := by
      rw [div_le_div_iff₀ hFpos h2pos]; linarith
    linarith
  · refine (hG'.div lF hFpos.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    exact mul_div_mul_left _ _ (inv_pos.2 hτ').ne'

end main

end VectorH
#print axioms VectorH.gate_near_data
