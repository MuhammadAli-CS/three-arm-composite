/-
Theorem 1 of note/vector/vector_theory.tex as an equivalence, stated for posteriors.
`z` is the data (all observed `h(xᵢ)`), `ω` the residual, `f(x) = g (c + ∑ Wᵢ zᵢ + ω)`.
"Seeing `h` does not help" means that every conditional probability of `f(x)` is the same given
the data `z` and given only the scores `g(zᵢ)`.
-/
import Leanproj.Vector2
import Leanproj.Vector4

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace VectorH

variable {m k : ℕ}

/-- Normalizing constant of the standard normal density on `ℝᵐ`. -/
noncomputable def κ₀ (m : ℕ) : ℝ := ∫ z : EuclideanSpace ℝ (Fin m), w0 z

lemma integrable_w0 : Integrable (w0 : EuclideanSpace ℝ (Fin m) → ℝ) := by simpa using integrable_exp_w0 (0 : EuclideanSpace ℝ (Fin m))

lemma κ₀_pos : 0 < κ₀ m := by
  rw [κ₀, integral_pos_iff_support_of_nonneg (fun z => (w0_pos z).le) integrable_w0]
  have : Function.support (w0 : EuclideanSpace ℝ (Fin m) → ℝ) = univ := by
    ext z; simp [(w0_pos z).ne']
  rw [this]; exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- The standard normal law on `ℝᵐ`, given by its density. -/
noncomputable def γ₀ (m : ℕ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  volume.withDensity fun z => ENNReal.ofReal ((κ₀ m)⁻¹ * w0 z)

instance : IsProbabilityMeasure (γ₀ m) := by
  constructor
  have h0 : ∀ z : EuclideanSpace ℝ (Fin m), 0 ≤ (κ₀ m)⁻¹ * w0 z := fun z =>
    mul_nonneg (inv_pos.2 κ₀_pos).le (w0_pos z).le
  rw [γ₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_w0.const_mul _) (ae_of_all _ h0),
    integral_const_mul]
  have : (κ₀ m)⁻¹ * ∫ z : EuclideanSpace ℝ (Fin m), w0 z = 1 := inv_mul_cancel₀ κ₀_pos.ne'
  rw [this, ENNReal.ofReal_one]

lemma measurable_dens : Measurable fun z : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal ((κ₀ m)⁻¹ * w0 z) :=
  (continuous_const.mul continuous_w0).measurable.ennreal_ofReal

lemma integral_γ₀ (φ : EuclideanSpace ℝ (Fin m) → ℝ) : ∫ z, φ z ∂(γ₀ m) = (κ₀ m)⁻¹ * ∫ z, φ z * w0 z := by
  rw [γ₀, integral_withDensity_eq_integral_toReal_smul measurable_dens
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (mul_nonneg (inv_pos.2 κ₀_pos).le (w0_pos z).le), smul_eq_mul]
  ring

/-- The unknown value `f(x)` as a function of data and residual. -/
noncomputable def fx (g : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m)) (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : ℝ := g (pm c W q.1 + q.2)

lemma continuous_pm (c : EuclideanSpace ℝ (Fin m)) (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : Continuous (pm c W) := by
  unfold pm
  exact continuous_const.add (continuous_finsetSum _ fun l _ =>
    ((W l).continuous_of_finiteDimensional).comp (continuous_apply l))

lemma measurable_fx {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g) (c : EuclideanSpace ℝ (Fin m))
    (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : Measurable (fx g c W) :=
  hg.comp (((continuous_pm c W).measurable.comp measurable_fst).add measurable_snd)

/-- The observed scores. -/
def sc (g : EuclideanSpace ℝ (Fin m) → ℝ) (q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : Fin (k + 1) → ℝ := fun l => g (q.1 l)

lemma measurable_sc {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g) : Measurable (sc (k := k) g) :=
  measurable_pi_iff.2 fun l => hg.comp ((measurable_pi_apply l).comp measurable_fst)

/-- Seeing `h` does not help: the posterior of `f(x)` given the data equals the posterior given the
scores. -/
def NoHelp (ρ : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) (ν : Measure (EuclideanSpace ℝ (Fin m))) (g : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m))
    (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B →
    (ρ.prod ν)[yn (fx g c W ⁻¹' B) | MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[ρ.prod ν] (ρ.prod ν)[yn (fx g c W ⁻¹' B) | MeasurableSpace.comap (sc g) inferInstance]

variable {ρ : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure ρ]

lemma comap_sc_le {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : Measurable g) :
    MeasurableSpace.comap (sc (k := k) g) inferInstance
      ≤ MeasurableSpace.comap (Prod.fst : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) → _) inferInstance := by
  have : sc (k := k) g = (fun z l => g (z l)) ∘ Prod.fst := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_pi_iff.2 fun l => hg.comp (measurable_pi_apply l)).comap_le

/-- **Theorem 1, backward direction.** Any law of the data, any law of the residual, and any
injective Borel `φ`. -/
theorem noHelp_of_aligned {ν : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure ν] {g : EuclideanSpace ℝ (Fin m) → ℝ} {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hinj : Function.Injective φ) (a : EuclideanSpace ℝ (Fin m)) (hgφ : ∀ y, g y = φ ⟪a, y⟫)
    (c : EuclideanSpace ℝ (Fin m)) (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (w : Fin (k + 1) → ℝ)
    (hal : ∀ l y, ⟪a, W l y⟫ = w l * ⟪a, y⟫) : NoHelp ρ ν g c W := by
  have hg : Measurable g := by
    have : g = fun y => φ ⟪a, y⟫ := funext hgφ
    rw [this]; exact hφ.comp (by fun_prop)
  intro B hB
  set s := fx g c W ⁻¹' B with hs
  have hsm : MeasurableSet s := measurable_fx hg c W hB
  -- a measurable inverse of `φ`: the scores determine `a · h(xᵢ)`
  obtain ⟨ψ, hψ, hψφ⟩ := (hφ.measurableEmbedding hinj).exists_measurable_extend
    (measurable_id : Measurable (id : ℝ → ℝ)) (fun _ => ⟨0⟩)
  have hψ' : ∀ t, ψ (φ t) = t := fun t => congrFun hψφ t
  let K : ℝ → ℝ := fun t => ν.real {ω | φ (t + ⟪a, ω⟫) ∈ B}
  have hK : Measurable K := by
    have h : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin m) | φ (q.1 + ⟪a, q.2⟫) ∈ B} :=
      (hφ.comp (by fun_prop : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin m) => q.1 + ⟪a, q.2⟫)) hB
    exact (measurable_measure_prodMk_left (ν := ν) h).ennreal_toReal
  let T : (Fin (k + 1) → ℝ) → ℝ := fun F => K (⟪a, c⟫ + ∑ l, w l * ψ (F l))
  have hT : Measurable T := hK.comp (by fun_prop)
  have hpr : (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => pr ν s q.1) = T ∘ sc g := by
    funext q
    have h1 : ⟪a, pm c W q.1⟫ = ⟪a, c⟫ + ∑ l, w l * ψ (g (q.1 l)) := by
      rw [pm, inner_add_right, inner_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by rw [hal, hgφ, hψ']
    show ν.real _ = ν.real _
    congr 1
    ext ω
    simp only [hs, fx, Set.mem_preimage, Set.mem_ofPred_eq, hgφ, inner_add_right, h1, sc]
  have hH := condExp_yn (ρ := ρ) (γ := ν) hsm
  have hle := comap_sc_le (k := k) hg
  have hle' : MeasurableSpace.comap (Prod.fst : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) → _) inferInstance
      ≤ (inferInstance : MeasurableSpace ((Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m))) := measurable_fst.comap_le
  have hm : StronglyMeasurable[MeasurableSpace.comap (sc (k := k) g) inferInstance]
      (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => pr ν s q.1) := by
    rw [hpr]; exact (hT.comp (comap_measurable _)).stronglyMeasurable
  have h1 := condExp_condExp_of_le (f := yn s) (μ := ρ.prod ν) hle hle'
  have h2 := condExp_congr_ae (m := MeasurableSpace.comap (sc (k := k) g) inferInstance) hH
  have h3 := condExp_of_stronglyMeasurable (μ := ρ.prod ν) (hle.trans hle') hm
    ((memLp_pr hsm).integrable one_le_two)
  rw [h3] at h2
  exact hH.symm.trans (h2.trans h1)

/-- If seeing `h` does not help, Composite's conditional CDFs are functions of the scores. -/
theorem factor_of_noHelp (hac : (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) ≪ ρ) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : Measurable g) (c : EuclideanSpace ℝ (Fin m)) (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (h : NoHelp ρ (γ₀ m) g c W)
    (t : ℝ) : ∃ q : (Fin (k + 1) → ℝ) → ℝ,
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))), Mt g t (pm c W z) = q (g ∘ z) := by
  set s := fx g c W ⁻¹' Iic t with hs
  have hsm : MeasurableSet s := measurable_fx hg c W measurableSet_Iic
  obtain ⟨T, -, hT⟩ := StronglyMeasurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (f := yn s) (μ := ρ.prod (γ₀ m))
      (m := MeasurableSpace.comap (sc (k := k) g) inferInstance))
  have h1 := (condExp_yn (ρ := ρ) (γ := γ₀ m) hsm).trans (h _ measurableSet_Iic)
  have h2 : ∀ᵐ z ∂ρ, pr (γ₀ m) s z = T (g ∘ z) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with z hz
    have hz' : ∀ᵐ _ω ∂(γ₀ m), pr (γ₀ m) s z = T (g ∘ z) := by
      filter_upwards [hz] with ω hω
      rw [hT] at hω
      exact hω
    obtain ⟨_, hω⟩ := hz'.exists
    exact hω
  refine ⟨fun F => κ₀ m * T F, ?_⟩
  filter_upwards [hac.ae_le h2] with z hz
  rw [← hz, ← int_yn hsm, integral_γ₀, ← mul_assoc, mul_inv_cancel₀ κ₀_pos.ne', one_mul, Mt, smooth]
  rfl

/-- **Theorem 1.** `g` continuous with Lusin's property (N) on lines and not constant, the data have
a law with the same null sets as Lebesgue measure (as every nondegenerate normal law), and two
weight matrices are invertible. Seeing `h` does not help at `x` if and only if
`g = φ (a · y)` with `φ` strictly monotone and `a` aligned with every weight matrix. -/
theorem vector_iff (hac : (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) ≪ ρ) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hc : Continuous g)
    (hN : ∀ y a : EuclideanSpace ℝ (Fin m), ∀ s : Set ℝ, volume s = 0 → volume ((fun r => g (y + r • a)) '' s) = 0)
    (hnc : ∃ y z, g y ≠ g z) (c : EuclideanSpace ℝ (Fin m)) (W : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) {i j : Fin (k + 1)}
    (hij : i ≠ j) (hi : Function.Bijective (W i)) (hj : Function.Bijective (W j)) :
    NoHelp ρ (γ₀ m) g c W ↔
      ∃ a : EuclideanSpace ℝ (Fin m), a ≠ 0 ∧ (∃ φ : ℝ → ℝ, (StrictMono φ ∨ StrictAnti φ) ∧ ∀ y, g y = φ ⟪a, y⟫) ∧
        ∀ l, ∃ w : ℝ, ∀ y, ⟪a, W l y⟫ = w * ⟪a, y⟫ := by
  constructor
  · intro h
    exact vector_converse hc hN hnc c W hij hi hj fun t =>
      factor_of_noHelp hac hc.measurable c W h t
  · rintro ⟨a, -, ⟨φ, hφ, hgφ⟩, hal⟩
    choose w hw using hal
    rcases hφ with hφ | hφ
    · exact noHelp_of_aligned (ρ := ρ) (ν := γ₀ m) hφ.monotone.measurable hφ.injective a hgφ c W w hw
    · exact noHelp_of_aligned (ρ := ρ) (ν := γ₀ m) hφ.antitone.measurable hφ.injective a hgφ c W w hw

end VectorH
#print axioms VectorH.vector_iff
