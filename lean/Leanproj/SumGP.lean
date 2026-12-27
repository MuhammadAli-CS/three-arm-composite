/-
Sums of independent GPs: the gain formula `(w₁-w₂)ᵀ(K₁⁻¹+K₂⁻¹)⁻¹(w₁-w₂)` from the processes.
-/
import Leanproj.SizeGP
import Leanproj.QuantifyAlg
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

namespace SizeGP

open Herm

local notation "γ" => gaussianReal 0 1

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] {n : ℕ}

lemma memLp_Y {H : ι → Fin n → Ω → ℝ} {Y : ι → Ω → ℝ} (M : Model μ H Y) (j : ι) :
    MemLp (Y j) 2 μ := (M.gauss j).snd.memLp_two

/-- For `f = ∑ h_j` the design explains `∑ w_jᵀ K_j w_j`. -/
lemma sum_explained {H : ι → Fin n → Ω → ℝ} {Y : ι → Ω → ℝ} (M : Model μ H Y) :
    Var[μ[fun ω => ∑ j, Y j ω | sigH H]; μ]
      = ∑ j, w μ H Y j ⬝ᵥ (Matrix.of fun i k => cov[H j i, H j k; μ]) *ᵥ w μ H Y j := by
  have hg : Measurable fun y : ι → ℝ => ∑ j, y j := by fun_prop
  have hf : MemLp (fun ω => ∑ j, Y j ω) 2 μ := memLp_finsetSum _ fun j _ => memLp_Y M j
  have hML := Quantify.memLp_ce (μ := μ) hf (sigH H)
  have hpsi : ∀ d, psi μ H Y (fun y => ∑ j, y j) d = ∑ j, μ[Y j] + ∑ j, d j := by
    intro d
    have e : ∀ ζ : ι → ℝ, ∑ j, (μ[Y j] + d j + sd μ Y j * cs (R μ H Y j) * ζ j)
        = (∑ j, μ[Y j] + ∑ j, d j) + ∑ j, (sd μ Y j * cs (R μ H Y j)) * ζ j := by
      intro ζ; simp only [Finset.sum_add_distrib]
    simp only [psi, e]; exact int_lin _ _
  have hc := condExp_eq M hg (hf.integrable one_le_two)
  have hmean : ∫ ω, ∑ j, Y j ω ∂μ = ∑ j, μ[Y j] :=
    integral_finsetSum _ fun j _ => (memLp_Y M j).integrable one_le_two
  rw [variance_eq_integral hML.aestronglyMeasurable.aemeasurable, integral_condExp (sigH_le M), hmean]
  have h5 := transfer_D M (k := fun d => (0 + ∑ j, 1 * d j) ^ 2) (by fun_prop)
  have e1 : ∀ ξ : ι → ℝ, (0 + ∑ j, 1 * (sd μ Y j * R μ H Y j * ξ j)) ^ 2
      = (0 + ∑ j, (sd μ Y j * R μ H Y j) * ξ j) ^ 2 := by intro ξ; simp only [one_mul]
  simp only [e1] at h5
  rw [int_lin_sq] at h5
  simp only [(one M _).2.2.2.2] at h5
  rw [zero_pow two_ne_zero, zero_add] at h5
  rw [← h5]
  refine integral_congr_ae ?_
  filter_upwards [hc] with ω h
  rw [h, hpsi]; simp

lemma measurable_coord (i : Fin n) : Measurable fun p : (Fin n → ℝ) × ℝ => p.1 i :=
  (measurable_pi_apply i).comp measurable_fst

/-- Functions of independent blocks are uncorrelated. -/
lemma cov_zero {A B : Ω → (Fin n → ℝ) × ℝ} (h : IndepFun A B μ) {φ ψ : (Fin n → ℝ) × ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) (h1 : MemLp (fun ω => φ (A ω)) 2 μ)
    (h2 : MemLp (fun ω => ψ (B ω)) 2 μ) :
    cov[fun ω => φ (A ω), fun ω => ψ (B ω); μ] = 0 :=
  (h.comp hφ hψ).covariance_eq_zero h1 h2

/-- Different components are uncorrelated. -/
lemma cross {H : ι → Fin n → Ω → ℝ} {Y : ι → Ω → ℝ} (M : Model μ H Y) {j k : ι} (hjk : j ≠ k) :
    (∀ i l, cov[H j i, H k l; μ] = 0) ∧ (∀ i, cov[H j i, Y k; μ] = 0) ∧ cov[Y j, Y k; μ] = 0 := by
  have hind : IndepFun (fun ω => (fun i => H j i ω, Y j ω)) (fun ω => (fun i => H k i ω, Y k ω)) μ :=
    M.indep.indepFun hjk
  have L2H : ∀ j i, MemLp (H j i) 2 μ := fun j i => ((M.gauss j).fst.eval i).memLp_two
  refine ⟨fun i l => ?_, fun i => ?_, ?_⟩
  · have h := cov_zero hind (φ := fun p => p.1 i) (ψ := fun p => p.1 l) (measurable_coord i)
      (measurable_coord l) (L2H j i) (L2H k l)
    exact h
  · have h := cov_zero hind (φ := fun p => p.1 i) (ψ := fun p => p.2) (measurable_coord i)
      measurable_snd (L2H j i) (memLp_Y M k)
    exact h
  · have h := cov_zero hind (φ := fun p => p.2) (ψ := fun p => p.2) measurable_snd
      measurable_snd (memLp_Y M j) (memLp_Y M k)
    exact h

/-- The sum of the two processes is again a model, with one component. -/
lemma sum_model {H : Fin 2 → Fin n → Ω → ℝ} {Y : Fin 2 → Ω → ℝ} (M : Model μ H Y)
    (hK : ∀ j, (Matrix.of fun i k => cov[H j i, H j k; μ]).PosDef) :
    (∀ i k, cov[fun ω => H 0 i ω + H 1 i ω, fun ω => H 0 k ω + H 1 k ω; μ]
      = cov[H 0 i, H 0 k; μ] + cov[H 1 i, H 1 k; μ]) ∧
    (∀ i, cov[fun ω => H 0 i ω + H 1 i ω, fun ω => Y 0 ω + Y 1 ω; μ]
      = cov[H 0 i, Y 0; μ] + cov[H 1 i, Y 1; μ]) ∧
    Model μ (fun (_ : Unit) i ω => H 0 i ω + H 1 i ω) (fun _ ω => Y 0 ω + Y 1 ω) := by
  have hind : IndepFun (fun ω => (fun i => H 0 i ω, Y 0 ω)) (fun ω => (fun i => H 1 i ω, Y 1 ω)) μ :=
    M.indep.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have L2H : ∀ j i, MemLp (H j i) 2 μ := fun j i => ((M.gauss j).fst.eval i).memLp_two
  have L2Y := memLp_Y M
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨x1, x2, x4⟩ := cross M h01
  obtain ⟨-, x3, -⟩ := cross M h01.symm
  have c1 : ∀ i k, cov[fun ω => H 0 i ω + H 1 i ω, fun ω => H 0 k ω + H 1 k ω; μ]
      = cov[H 0 i, H 0 k; μ] + cov[H 1 i, H 1 k; μ] := by
    intro i k
    change cov[H 0 i + H 1 i, H 0 k + H 1 k; μ] = _
    rw [covariance_add_left (L2H 0 i) (L2H 1 i) ((L2H 0 k).add (L2H 1 k)),
      covariance_add_right (L2H 0 i) (L2H 0 k) (L2H 1 k),
      covariance_add_right (L2H 1 i) (L2H 0 k) (L2H 1 k), x1, covariance_comm (H 1 i) (H 0 k), x1]
    ring
  have c2 : ∀ i, cov[fun ω => H 0 i ω + H 1 i ω, fun ω => Y 0 ω + Y 1 ω; μ]
      = cov[H 0 i, Y 0; μ] + cov[H 1 i, Y 1; μ] := by
    intro i
    change cov[H 0 i + H 1 i, Y 0 + Y 1; μ] = _
    rw [covariance_add_left (L2H 0 i) (L2H 1 i) ((L2Y 0).add (L2Y 1)),
      covariance_add_right (L2H 0 i) (L2Y 0) (L2Y 1),
      covariance_add_right (L2H 1 i) (L2Y 0) (L2Y 1), x2, x3]
    ring
  refine ⟨c1, c2, ?_⟩
  have hsum : HasGaussianLaw (fun ω => (fun i => H 0 i ω + H 1 i ω, Y 0 ω + Y 1 ω)) μ := by
    have h := hind.hasGaussianLaw (M.gauss 0) (M.gauss 1)
    exact h.add
  refine ⟨fun _ i => (M.mH 0 i).add (M.mH 1 i), fun _ => (M.mY 0).add (M.mY 1), fun _ => hsum,
    iIndepFun.of_subsingleton, fun _ => ?_, fun _ => ?_⟩
  · have : (Matrix.of fun i k => cov[fun ω => H 0 i ω + H 1 i ω, fun ω => H 0 k ω + H 1 k ω; μ])
        = (Matrix.of fun i k => cov[H 0 i, H 0 k; μ]) + Matrix.of fun i k => cov[H 1 i, H 1 k; μ] := by
      ext i k; exact c1 i k
    rw [this]
    exact ((hK 0).add (hK 1)).det_pos.ne'.isUnit
  · have hv := variance_add (L2Y 0) (L2Y 1)
    rw [x4, mul_zero, add_zero] at hv
    change 0 < Var[Y 0 + Y 1; μ]
    rw [hv]; exact add_pos (M.var_pos 0) (M.var_pos 1)

/-- **Proposition (sums), part (a), from the processes.** `f(x) = h₁(x) + h₂(x)`; Composite sees
both designs, BlackBox-Induced sees the sums `h₁(x_i) + h₂(x_i)`. -/
theorem sum_formula {H : Fin 2 → Fin n → Ω → ℝ} {Y : Fin 2 → Ω → ℝ} (M : Model μ H Y)
    (hK : ∀ j, (Matrix.of fun i k => cov[H j i, H j k; μ]).PosDef) :
    Quantify.gain μ (MeasurableSpace.comap (fun ω i => H 0 i ω + H 1 i ω) inferInstance) (sigH H)
        (fun ω => Y 0 ω + Y 1 ω)
      = (w μ H Y 0 - w μ H Y 1) ⬝ᵥ ((Matrix.of fun i k => cov[H 0 i, H 0 k; μ])⁻¹
          + (Matrix.of fun i k => cov[H 1 i, H 1 k; μ])⁻¹)⁻¹ *ᵥ (w μ H Y 0 - w μ H Y 1) := by
  classical
  obtain ⟨c1, c2, M'⟩ := sum_model M hK
  have hF : MeasurableSpace.comap (fun ω i => H 0 i ω + H 1 i ω) inferInstance
      = sigH (fun (_ : Unit) i ω => H 0 i ω + H 1 i ω) := by
    refine le_antisymm ?_ ?_
    · rintro U ⟨T, hT, rfl⟩
      exact ⟨(fun v : Unit → Fin n → ℝ => v ()) ⁻¹' T, (measurable_pi_apply ()) hT, rfl⟩
    · rintro U ⟨T, hT, rfl⟩
      exact ⟨(fun (v : Fin n → ℝ) (_ : Unit) => v) ⁻¹' T,
        (measurable_pi_iff.2 fun _ => measurable_id) hT, rfl⟩
  have hle : MeasurableSpace.comap (fun ω i => H 0 i ω + H 1 i ω) inferInstance ≤ sigH H := by
    rintro U ⟨T, hT, rfl⟩
    exact ⟨(fun (v : Fin 2 → Fin n → ℝ) i => v 0 i + v 1 i) ⁻¹' T,
      (by fun_prop : Measurable fun (v : Fin 2 → Fin n → ℝ) i => v 0 i + v 1 i) hT, rfl⟩
  have hf : MemLp (fun ω => Y 0 ω + Y 1 ω) 2 μ := (memLp_Y M 0).add (memLp_Y M 1)
  rw [Quantify.gain_eq_variance hle (sigH_le M) hf, hF]
  have e1 := sum_explained M
  have e2 := sum_explained M'
  simp only [Fin.sum_univ_two] at e1
  simp only [Finset.univ_unique, Finset.sum_singleton] at e2
  rw [e1, e2]
  set K₁ := Matrix.of fun i k => cov[H 0 i, H 0 k; μ]
  set K₂ := Matrix.of fun i k => cov[H 1 i, H 1 k; μ]
  have hS : (Matrix.of fun i k => cov[fun ω => H 0 i ω + H 1 i ω, fun ω => H 0 k ω + H 1 k ω; μ])
      = K₁ + K₂ := by ext i k; exact c1 i k
  have hk : (K₁ *ᵥ w μ H Y 0 + K₂ *ᵥ w μ H Y 1)
      = fun i => cov[fun ω => H 0 i ω + H 1 i ω, fun ω => Y 0 ω + Y 1 ω; μ] := by
    rw [Kw M 0, Kw M 1]; ext i; exact (c2 i).symm
  rw [← Quantify.sum_gain (hK 0) (hK 1), hk]
  congr 1
  have hKw := Kw M' ()
  rw [hKw, dotProduct_comm]
  have hw : w μ (fun (_ : Unit) i ω => H 0 i ω + H 1 i ω) (fun _ ω => Y 0 ω + Y 1 ω) ()
      = (K₁ + K₂)⁻¹ *ᵥ fun i => cov[fun ω => H 0 i ω + H 1 i ω, fun ω => Y 0 ω + Y 1 ω; μ] := by
    rw [w, hS]
  rw [hw]

end SizeGP

#print axioms SizeGP.sum_formula
