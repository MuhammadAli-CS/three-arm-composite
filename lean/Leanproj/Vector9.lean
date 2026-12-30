/-
Theorem 5(c) of note/vector/vector_theory.tex: one observation, one measurement. The exact amount by
which Composite beats the best predictor `α + β F₁`, in terms of the Hermite coefficients of `g`.
Coordinates are standardized: `u` is the standardized `h(x₁)` and `θ u + √(1-θ²) ζ` that of `h(x)`.
-/
import Leanproj.Hermite3
import Leanproj.Vector8

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace VectorH

open Herm

/-- Coefficient of `φ` at the normalized Hermite polynomial of degree `q`. -/
noncomputable def hc (φ : (Unit → ℝ) → ℝ) (q : ℕ) : ℝ := co φ fun _ => q

lemma hasSum_unit {a : (Unit → ℕ) → ℝ} {t : ℝ} (h : HasSum a t) :
    HasSum (fun q : ℕ => a fun _ => q) t :=
  (Equiv.funUnique Unit ℕ).symm.hasSum_iff.2 h

lemma hasSum_tail {a : ℕ → ℝ} {t : ℝ} (h : HasSum a t) : HasSum (fun q => a (q + 1)) (t - a 0) := by
  simpa using (hasSum_nat_add_iff' 1).2 h

lemma hc_zero (φ : (Unit → ℝ) → ℝ) : hc φ 0 = ∫ z, φ z ∂(G Unit) := by
  simp [hc, co, fac, HH]

/-- The value at `x` in standardized coordinates. -/
noncomputable def fθ (θ : ℝ) (φ : (Unit → ℝ) → ℝ) (p : (Unit → ℝ) × (Unit → ℝ)) : ℝ :=
  φ fun j => θ * p.1 j + cs θ * p.2 j

/-- **Theorem 5(c).** With `c_q` the Hermite coefficients and `S0 = ∑_{q≥1} c_q²` (the variance of
`f(x)`), the least value over all `α, β` of the excess error of `α + β F₁` over Composite is
`S0 · Var (θ^T)` with `P(T = q) = c_q² / S0`, `q ≥ 1`. -/
theorem hermite_gap {θ : ℝ} (hθ : |θ| ≤ 1) {φ : (Unit → ℝ) → ℝ} (hm : Measurable φ)
    (hφ : MemLp φ 2 (G Unit)) (hv : hc φ 0 ^ 2 < ∫ z, φ z ^ 2 ∂(G Unit)) :
    ∃ S0 S1 S2 : ℝ, HasSum (fun q => hc φ (q + 1) ^ 2) S0 ∧
      HasSum (fun q => hc φ (q + 1) ^ 2 * θ ^ (q + 1)) S1 ∧
      HasSum (fun q => hc φ (q + 1) ^ 2 * (θ ^ (q + 1)) ^ 2) S2 ∧
      S0 = ∫ z, φ z ^ 2 ∂(G Unit) - (∫ z, φ z ∂(G Unit)) ^ 2 ∧
      IsLeast (range fun ab : ℝ × ℝ =>
        ∫ p, (fθ θ φ p - (ab.1 + ab.2 * φ p.1)) ^ 2 ∂((G Unit).prod (G Unit))
        - ∫ p, (fθ θ φ p - (((G Unit).prod (G Unit))[fθ θ φ |
            MeasurableSpace.comap Prod.fst inferInstance]) p) ^ 2 ∂((G Unit).prod (G Unit)))
        (S0 * (S2 / S0 - (S1 / S0) ^ 2)) := by
  set r : Unit → ℝ := fun _ => θ with hr
  have hr1 : ∀ j, |r j| ≤ 1 := fun _ => hθ
  have hP := memLp_P hr1 hφ
  have hcP : ∀ q, hc (P r φ) q = θ ^ q * hc φ q := fun q => by
    rw [hc, co_P hr1 hφ]; simp [Herm.wt, hr, hc]
  have s0 := hasSum_tail (hasSum_unit (parseval hφ))
  have s1 := hasSum_tail (hasSum_unit (parseval_mul hφ hP))
  have s2 := hasSum_tail (hasSum_unit (parseval hP))
  change HasSum (fun q => hc φ (q + 1) ^ 2) (_ - hc φ 0 ^ 2) at s0
  change HasSum (fun q => hc φ (q + 1) * hc (P r φ) (q + 1)) (_ - hc φ 0 * hc (P r φ) 0) at s1
  change HasSum (fun q => hc (P r φ) (q + 1) ^ 2) (_ - hc (P r φ) 0 ^ 2) at s2
  simp only [hcP, pow_zero, one_mul] at s1 s2
  set A0 := ∫ z, φ z ^ 2 ∂(G Unit)
  set A1 := ∫ z, φ z * P r φ z ∂(G Unit)
  set A2 := ∫ z, P r φ z ^ 2 ∂(G Unit)
  set c := hc φ 0
  have hS0 : 0 < A0 - c ^ 2 := by linarith
  -- the excess error for given `α, β`
  have hfm : Measurable (fθ θ φ) := hm.comp (by fun_prop)
  have hfL : MemLp (fθ θ φ) 2 ((G Unit).prod (G Unit)) := memLp_T hr1 hφ
  have hce := condExp_fst (ρ := G Unit) (ν := G Unit) hfm (hfL.integrable one_le_two)
  have ex : ∀ α β : ℝ,
      ∫ p, (fθ θ φ p - (α + β * φ p.1)) ^ 2 ∂((G Unit).prod (G Unit))
        - ∫ p, (fθ θ φ p - (((G Unit).prod (G Unit))[fθ θ φ |
            MeasurableSpace.comap Prod.fst inferInstance]) p) ^ 2 ∂((G Unit).prod (G Unit))
      = (c - α - β * c) ^ 2 + ((A2 - c * c) - 2 * β * (A1 - c * c) + β ^ 2 * (A0 - c ^ 2)) := by
    intro α β
    have hD : MemLp (fun p : (Unit → ℝ) × (Unit → ℝ) => α + β * φ p.1) 2
        ((G Unit).prod (G Unit)) :=
      (memLp_const α).add ((hφ.comp_fst (G Unit)).const_mul β)
    have hDm : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun p : (Unit → ℝ) × (Unit → ℝ) => α + β * φ p.1) := by
      have h1 : Measurable fun u : Unit → ℝ => α + β * φ u := by fun_prop
      exact (h1.comp (comap_measurable Prod.fst)).stronglyMeasurable
    rw [Quantify.pyth (μ := (G Unit).prod (G Unit)) measurable_fst.comap_le hfL hD hDm,
      add_sub_cancel_left]
    have e1 : ∫ p, ((α + β * φ p.1) - (((G Unit).prod (G Unit))[fθ θ φ |
            MeasurableSpace.comap Prod.fst inferInstance]) p) ^ 2 ∂((G Unit).prod (G Unit))
        = ∫ p, (fun u => ((α + β * φ u) - P r φ u) ^ 2) p.1 ∂((G Unit).prod (G Unit)) := by
      refine integral_congr_ae ?_
      filter_upwards [hce] with p hp
      rw [← hp]; rfl
    rw [e1, integral_fun_fst (f := fun u => ((α + β * φ u) - P r φ u) ^ 2)]
    simp only [probReal_univ, one_smul]
    have i1 := hφ.integrable one_le_two
    have i2 := hP.integrable one_le_two
    have i3 := hφ.integrable_sq
    have i4 := hP.integrable_sq
    have i5 : Integrable (fun z => φ z * P r φ z) (G Unit) := hφ.integrable_mul hP
    have hc1 : ∫ z, φ z ∂(G Unit) = c := (hc_zero φ).symm
    have hc2 : ∫ z, P r φ z ∂(G Unit) = c := by
      rw [← hc_zero, hcP]; simp [c]
    have e2 : ∀ u, ((α + β * φ u) - P r φ u) ^ 2 = (α ^ 2 + 2 * α * β * φ u)
        + (β ^ 2 * φ u ^ 2 + (-2 * α) * P r φ u) + ((-2 * β) * (φ u * P r φ u) + P r φ u ^ 2) :=
      fun u => by ring
    simp_rw [e2]
    have j1 : Integrable (fun u => α ^ 2 + 2 * α * β * φ u) (G Unit) :=
      (integrable_const _).add (i1.const_mul _)
    have j2 : Integrable (fun u => β ^ 2 * φ u ^ 2 + (-2 * α) * P r φ u) (G Unit) :=
      (i3.const_mul _).add (i2.const_mul _)
    have j3 : Integrable (fun u => (-2 * β) * (φ u * P r φ u) + P r φ u ^ 2) (G Unit) :=
      (i5.const_mul _).add i4
    have j12 : Integrable (fun u => (α ^ 2 + 2 * α * β * φ u)
        + (β ^ 2 * φ u ^ 2 + (-2 * α) * P r φ u)) (G Unit) := j1.add j2
    rw [integral_add j12 j3, integral_add j1 j2, integral_add (integrable_const _) (i1.const_mul _),
      integral_add (i3.const_mul _) (i2.const_mul _), integral_add (i5.const_mul _) i4]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hc1, hc2]
    ring
  refine ⟨A0 - c ^ 2, A1 - c * c, A2 - c ^ 2, s0, ?_, ?_, by rw [← hc_zero], ?_, ?_⟩
  · convert s1 using 2; ring
  · convert s2 using 2; ring
  · refine ⟨(c - (A1 - c * c) / (A0 - c ^ 2) * c, (A1 - c * c) / (A0 - c ^ 2)), ?_⟩
    simp only [ex]
    field_simp
    ring
  · rintro _ ⟨⟨α, β⟩, rfl⟩
    simp only [ex]
    have h1 : (A0 - c ^ 2) * ((A2 - c ^ 2) / (A0 - c ^ 2) - ((A1 - c * c) / (A0 - c ^ 2)) ^ 2)
        = (A2 - c ^ 2) - (A1 - c * c) ^ 2 / (A0 - c ^ 2) := by field_simp
    have h2 : (A2 - c * c) - 2 * β * (A1 - c * c) + β ^ 2 * (A0 - c ^ 2)
        = (A2 - c ^ 2) - (A1 - c * c) ^ 2 / (A0 - c ^ 2)
          + (β * (A0 - c ^ 2) - (A1 - c * c)) ^ 2 / (A0 - c ^ 2) := by field_simp; ring
    rw [h1, h2]
    have h3 : 0 ≤ (β * (A0 - c ^ 2) - (A1 - c * c)) ^ 2 / (A0 - c ^ 2) := by positivity
    have h4 := sq_nonneg (c - α - β * c)
    linarith

end VectorH
#print axioms VectorH.hermite_gap
