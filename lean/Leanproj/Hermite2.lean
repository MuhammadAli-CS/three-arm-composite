/-
Products of Hermite polynomials are a complete orthogonal system in `L²` of the standard normal
law on `ℝ^ι`.
-/
import Leanproj.Hermite1
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory ProbabilityTheory Filter Topology Polynomial

namespace Herm

local notation "γ" => gaussianReal 0 1

variable {ι : Type*} [Fintype ι]

/-- Standard normal law on `ℝ^ι`. -/
noncomputable abbrev G (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => γ

/-- `H_α(z) = ∏ he_{α_j}(z_j)`. -/
noncomputable def HH (α : ι → ℕ) (z : ι → ℝ) : ℝ := ∏ j, (he (α j)).eval (z j)

/-- Squared norm `α! = ∏ α_j!`. -/
noncomputable def fac (α : ι → ℕ) : ℝ := ∏ j, ((α j).factorial : ℝ)

lemma fac_pos (α : ι → ℕ) : 0 < fac α :=
  Finset.prod_pos fun j _ => by exact_mod_cast (α j).factorial_pos

lemma continuous_HH (α : ι → ℕ) : Continuous (HH α) :=
  continuous_finsetProd _ fun j _ => (he (α j)).continuous.comp (continuous_apply j)

lemma int_HH_mul (α β : ι → ℕ) : Integrable (fun z => HH α z * HH β z) (G ι) := by
  have : (fun z => HH α z * HH β z) = fun z : ι → ℝ => ∏ j, (he (α j) * he (β j)).eval (z j) := by
    ext z; simp [HH, Finset.prod_mul_distrib]
  rw [this]
  exact Integrable.fintype_prod (f := fun j x => (he (α j) * he (β j)).eval x) fun j => int_poly _

lemma orth_HH (α β : ι → ℕ) [Decidable (α = β)] :
    ∫ z, HH α z * HH β z ∂(G ι) = if α = β then fac α else 0 := by
  have : (fun z => HH α z * HH β z)
      = fun z : ι → ℝ => ∏ j, ((he (α j)).eval (z j) * (he (β j)).eval (z j)) := by
    ext z; simp [HH, Finset.prod_mul_distrib]
  rw [this, integral_fintype_prod_eq_prod (f := fun j x => (he (α j)).eval x * (he (β j)).eval x)]
  simp_rw [he_orth]
  split_ifs with h
  · subst h; simp [fac]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma memLp_HH (α : ι → ℕ) : MemLp (HH α) 2 (G ι) := by
  rw [memLp_two_iff_integrable_sq (continuous_HH α).aestronglyMeasurable]
  simpa [pow_two] using int_HH_mul α α

/-- Finite combinations of the `H_α`. -/
noncomputable def S (ι : Type*) [Fintype ι] : Submodule ℝ ((ι → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range HH)

lemma one_mem_S : (fun _ => 1) ∈ S ι := by
  have : (fun _ => 1 : (ι → ℝ) → ℝ) = HH 0 := by ext z; simp [HH]
  rw [this]; exact Submodule.subset_span ⟨0, rfl⟩

lemma coord_mul_HH [DecidableEq ι] (α : ι → ℕ) (j : ι) (z : ι → ℝ) :
    z j * HH α z = HH (Function.update α j (α j + 1)) z
      + α j * HH (Function.update α j (α j - 1)) z := by
  have split : ∀ k, HH (Function.update α j k) z
      = (he k).eval (z j) * ∏ i ∈ Finset.univ.erase j, (he (α i)).eval (z i) := by
    intro k
    rw [HH, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h0 : HH α z = HH (Function.update α j (α j)) z := by rw [Function.update_eq_self]
  rw [h0, split, split, split, ← mul_assoc, he_rec]; ring

lemma coord_mul_mem (j : ι) {f : (ι → ℝ) → ℝ} (hf : f ∈ S ι) : (fun z => z j * f z) ∈ S ι := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨α, rfl⟩ := hf
    have : (fun z => z j * HH α z) = HH (Function.update α j (α j + 1))
        + (α j : ℝ) • HH (Function.update α j (α j - 1)) := by
      ext z; simpa using coord_mul_HH α j z
    rw [this]
    exact (S ι).add_mem (Submodule.subset_span ⟨_, rfl⟩)
      ((S ι).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
  | zero =>
    have : (fun z : ι → ℝ => z j * (0 : (ι → ℝ) → ℝ) z) = 0 := by ext z; simp
    rw [this]; exact (S ι).zero_mem
  | add f g _ _ hf hg =>
    have : (fun z => z j * (f + g) z) = (fun z => z j * f z) + fun z => z j * g z := by
      ext z; simp [mul_add]
    rw [this]; exact (S ι).add_mem hf hg
  | smul a f _ hf =>
    have : (fun z => z j * (a • f) z) = a • fun z => z j * f z := by
      ext z; simp; ring
    rw [this]; exact (S ι).smul_mem _ hf

lemma lin_pow_mem (t : ι → ℝ) (n : ℕ) : (fun z => (∑ j, t j * z j) ^ n) ∈ S ι := by
  induction n with
  | zero => simpa using one_mem_S
  | succ n ih =>
    have : (fun z : ι → ℝ => (∑ j, t j * z j) ^ (n + 1))
        = ∑ j, t j • fun z : ι → ℝ => z j * (∑ j, t j * z j) ^ n := by
      ext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [pow_succ, mul_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact (S ι).sum_mem fun j _ => (S ι).smul_mem _ (coord_mul_mem j ih)

lemma memLp_exp_lin (t : ι → ℝ) : MemLp (fun z => Real.exp |∑ j, t j * z j|) 2 (G ι) := by
  have i : ∀ t : ι → ℝ, Integrable (fun z : ι → ℝ => Real.exp (∑ j, t j * z j)) (G ι) := by
    intro t
    simp_rw [Real.exp_sum]
    exact Integrable.fintype_prod (f := fun j x => Real.exp (t j * x))
      fun j => integrable_exp_mul_gaussianReal (t j)
  have hc : Continuous fun z : ι → ℝ => Real.exp |∑ j, t j * z j| :=
    Real.continuous_exp.comp (continuous_abs.comp (by fun_prop))
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine ((i fun j => 2 * t j).add (i fun j => -(2 * t j))).mono' (hc.pow 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have e1 : ∑ j, 2 * t j * z j = 2 * ∑ j, t j * z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ j, -(2 * t j) * z j = -(2 * ∑ j, t j * z j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Pi.add_apply, e1, e2]
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_nat_mul]
  rcases abs_cases (∑ j, t j * z j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · push_cast; linarith [Real.exp_pos (-(2 * ∑ j, t j * z j))]
  · push_cast; rw [mul_neg]; linarith [Real.exp_pos (2 * ∑ j, t j * z j)]

/-- The characteristic function of `φ·γ` vanishes when `φ` is orthogonal to all `H_α`. -/
lemma fourier_zero {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι))
    (h : ∀ α, ∫ z, φ z * HH α z ∂(G ι) = 0) (t : ι → ℝ) :
    ∫ z, (φ z : ℂ) * Complex.exp ((∑ j, t j * z j : ℝ) * Complex.I) ∂(G ι) = 0 := by
  have hS : ∀ f ∈ S ι, MemLp f 2 (G ι) ∧ ∫ z, φ z * f z ∂(G ι) = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨α, rfl⟩ := hf; exact ⟨memLp_HH α, h α⟩
    | zero => exact ⟨MemLp.zero, by simp⟩
    | add f g _ _ hf hg =>
      refine ⟨hf.1.add hg.1, ?_⟩
      have i1 : Integrable (fun z => φ z * f z) (G ι) := hφ.integrable_mul hf.1
      have i2 : Integrable (fun z => φ z * g z) (G ι) := hφ.integrable_mul hg.1
      simp only [Pi.add_apply, mul_add]
      rw [integral_add i1 i2, hf.2, hg.2, add_zero]
    | smul a f _ hf =>
      refine ⟨hf.1.const_smul a, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
      rw [integral_const_mul, hf.2, mul_zero]
  set X : (ι → ℝ) → ℝ := fun z => ∑ j, t j * z j with hX
  have hsum := hasSum_integral_of_dominated_convergence (μ := G ι)
    (F := fun n z => (φ z : ℂ) * (((X z : ℝ) * Complex.I) ^ n / (n.factorial : ℂ)))
    (f := fun z => (φ z : ℂ) * Complex.exp ((X z : ℝ) * Complex.I))
    (fun n z => |φ z| * (|X z| ^ n / n.factorial)) ?_ ?_ ?_ ?_ ?_
  · have hz : ∀ n : ℕ, ∫ z, (φ z : ℂ) * (((X z : ℝ) * Complex.I) ^ n / (n.factorial : ℂ)) ∂(G ι)
        = 0 := by
      intro n
      have e : ∀ z, (φ z : ℂ) * (((X z : ℝ) * Complex.I) ^ n / (n.factorial : ℂ))
          = (Complex.I ^ n / (n.factorial : ℂ)) * ((φ z * X z ^ n : ℝ) : ℂ) := by
        intro z; push_cast; ring
      simp_rw [e]
      rw [integral_const_mul, integral_complex_ofReal, (hS _ (lin_pow_mem t n)).2]; simp
    simp_rw [hz] at hsum
    exact (hsum.unique hasSum_zero)
  · intro n
    have h1 : AEStronglyMeasurable (fun z => (φ z : ℂ)) (G ι) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable
    exact h1.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · intro n
    refine ae_of_all _ fun z => le_of_eq ?_
    simp [abs_mul]
  · exact ae_of_all _ fun z => (Real.summable_pow_div_factorial _).mul_left _
  · have e : (fun z => ∑' n : ℕ, |φ z| * (|X z| ^ n / n.factorial))
        = fun z => |φ z| * Real.exp |X z| := by
      ext z
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [e]
    exact hφ.abs.integrable_mul (memLp_exp_lin t)
  · refine ae_of_all _ fun z => ?_
    have := (NormedSpace.expSeries_div_hasSum_exp ((X z : ℝ) * Complex.I)).mul_left (φ z : ℂ)
    rwa [← Complex.exp_eq_exp_ℂ] at this

/-- **Completeness**: a square-integrable `φ` orthogonal to every `H_α` is zero a.e. -/
theorem complete {φ : (ι → ℝ) → ℝ} (hφ : MemLp φ 2 (G ι))
    (h : ∀ α, ∫ z, φ z * HH α z ∂(G ι) = 0) : φ =ᵐ[G ι] 0 := by
  classical
  have hi : Integrable φ (G ι) := hφ.integrable one_le_two
  have hm : AEMeasurable φ (G ι) := hi.aemeasurable
  set P := (G ι).withDensity fun z => ENNReal.ofReal (φ z) with hP
  set N := (G ι).withDensity fun z => ENNReal.ofReal (-φ z) with hN
  have fP : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hi.2
  have fN : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have mP : AEMeasurable (fun z => ENNReal.ofReal (φ z)) (G ι) := hm.ennreal_ofReal
  have mN : AEMeasurable (fun z => ENNReal.ofReal (-φ z)) (G ι) := hm.neg.ennreal_ofReal
  have hPN : P = N := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    have hL : ∀ z, L z = ∑ j, L (Pi.single j 1) * z j := by
      intro z
      conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (Pi.single j (z j) : ι → ℝ) = z j • Pi.single j 1 by
        rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
    have hz := fourier_zero hφ h fun j => L (Pi.single j 1)
    simp_rw [← hL] at hz
    rw [charFunDual_apply, charFunDual_apply, hP, hN,
      integral_withDensity_eq_integral_toReal_smul₀ mP (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ mN (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← sub_eq_zero]
    have hexp : AEStronglyMeasurable (fun z => Complex.exp (L z * Complex.I)) (G ι) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have bd : ∀ {ψ : (ι → ℝ) → ℝ}, Integrable ψ (G ι) →
        Integrable (fun z => (ENNReal.ofReal (ψ z)).toReal • Complex.exp (L z * Complex.I))
          (G ι) := by
      intro ψ hψ
      refine (hψ.norm).mono' (hψ.aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
        hexp) (ae_of_all _ fun z => ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, ENNReal.toReal_ofReal',
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have b2 : Integrable (fun z => (ENNReal.ofReal (-φ z)).toReal •
        Complex.exp (L z * Complex.I)) (G ι) := bd hi.neg
    rw [← integral_sub (bd hi) b2, ← hz]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.neg_apply, ENNReal.toReal_ofReal', Complex.real_smul]
    rw [← sub_mul, ← Complex.ofReal_sub]
    congr 2
    rcases le_total 0 (φ z) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have := (withDensity_eq_iff mP mN (by
    have := fP.measure_univ_lt_top
    rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact this.ne)).1 hPN
  filter_upwards [this] with z hz
  have h2 := congrArg ENNReal.toReal hz
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h2
  rcases le_total 0 (φ z) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (by linarith)] at h2; exact h2
  · rw [max_eq_right h0, max_eq_left (by linarith)] at h2; simp only [Pi.zero_apply]; linarith

end Herm
