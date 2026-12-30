/-
Theorem 3 of note/vector/vector_theory.tex, second part: with two or more observations the `τ²` term
of the gain is zero only for constant rules and for aligned monotone rules.
-/
import Leanproj.Vector11
import Mathlib.MeasureTheory.Function.Jacobian

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace VectorH

variable {m r k : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ}

/-- `C¹` rules satisfy the regularity condition of Theorem 1. -/
lemma lusin_of_contDiff (hg : ContDiff ℝ 1 g) (y a : EuclideanSpace ℝ (Fin m)) (s : Set ℝ)
    (hs : volume s = 0) : volume ((fun r : ℝ => g (y + r • a)) '' s) = 0 := by
  have hd : Differentiable ℝ fun r : ℝ => g (y + r • a) := fun t =>
    (((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
      (line_deriv y a t)).differentiableAt
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn hs

lemma period_of_fderiv (hg : ContDiff ℝ 1 g) {d : EuclideanSpace ℝ (Fin m)}
    (h : ∀ y, fderiv ℝ g y d = 0) : d ∈ periods g := by
  intro z
  obtain ⟨t, -, ht⟩ := taylor_one hg z d
  rw [h] at ht
  exact sub_eq_zero.1 ht

lemma fderiv_of_period {v : EuclideanSpace ℝ (Fin m)} (h : v ∈ periods g)
    (y : EuclideanSpace ℝ (Fin m)) : fderiv ℝ g (y + v) = fderiv ℝ g y := by
  have e : (fun x => g (x + v)) = g := funext h
  rw [← fderiv_comp_add_right (f := g) v, e]

variable {b0 : EuclideanSpace ℝ (Fin m)}
  {D0 : Fin (k + 1) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}

lemma continuous_Bg (hg : ContDiff ℝ 1 g) : Continuous (Bg g b0 D0) := by
  have h1 := continuous_bz b0 D0
  have h2 : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  unfold Bg; fun_prop

lemma bz_add (z : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) (l : Fin (k + 1))
    (v : EuclideanSpace ℝ (Fin m)) : bz b0 D0 (z + Pi.single l v) = bz b0 D0 z + D0 l v := by
  have : ∑ i, D0 i ((Pi.single l v : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) i) = D0 l v := by
    rw [Finset.sum_eq_single l (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
  simp only [bz, Pi.add_apply, map_add, Finset.sum_add_distrib, this, add_assoc]

lemma bz_insert (l : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin m))
    (y : Fin k → EuclideanSpace ℝ (Fin m)) :
    bz b0 D0 (Fin.insertNth l u y) = b0 + (D0 l u + ∑ i, D0 (l.succAbove i) (y i)) := by
  rw [bz, Fin.sum_univ_succAbove _ l]; simp

/-- Equal scores at an observation other than `x₁` give a direction that `g` ignores. -/
lemma fibre_of_Bg (hg : ContDiff ℝ 1 g) {T : (Fin (k + 1) → ℝ) → ℝ}
    (hT : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))),
      Bg g b0 D0 z = T (g ∘ z)) {l : Fin (k + 1)} (hl : l ≠ 0) :
    ∃ A : Set (EuclideanSpace ℝ (Fin m)),
      (∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), u ∈ A) ∧
        FibreCond g A (D0 l : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin m)) l
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => (volume : Measure (EuclideanSpace ℝ (Fin m)))) l
  rw [← volume_pi, ← volume_pi] at hmp
  have hsymm : ∀ p : EuclideanSpace ℝ (Fin m) × (Fin k → EuclideanSpace ℝ (Fin m)),
      e.symm p = Fin.insertNth l p.1 p.2 := fun p => rfl
  have hae2 := Measure.ae_ae_of_ae_prod (hmp.symm.quasiMeasurePreserving.ae hT)
  refine ⟨{u | ∀ᵐ y ∂(volume : Measure (Fin k → EuclideanSpace ℝ (Fin m))),
    Bg g b0 D0 (e.symm (u, y)) = T (g ∘ e.symm (u, y))}, hae2, ?_⟩
  intro u hu u' hu' hgu
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := (0 : Fin (k + 1))) (y := l) hl.symm
  have h0 : ∀ (u : EuclideanSpace ℝ (Fin m)) (y : Fin k → EuclideanSpace ℝ (Fin m)),
      (Fin.insertNth l u y : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) 0 = y j := fun u y => by
    rw [← hj, Fin.insertNth_apply_succAbove]
  have hae : (fun y : Fin k → EuclideanSpace ℝ (Fin m) => fderiv ℝ g (y j) (D0 l (u - u')))
      =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hu, hu'] with y hy hy'
    simp only [hsymm] at hy hy'
    rw [scores_insert l hgu y, ← hy'] at hy
    simp only [Bg, h0, bz_insert, map_add] at hy
    rw [_root_.map_sub, _root_.map_sub]
    linarith
  have hc : Continuous fun y : Fin k → EuclideanSpace ℝ (Fin m) =>
      fderiv ℝ g (y j) (D0 l (u - u')) := by
    have h2 : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
    fun_prop
  have heq := (Continuous.ae_eq_iff_eq volume hc continuous_const).1 hae
  exact period_of_fderiv hg fun y => congrFun heq fun _ => y

lemma aligned_of_orth {a : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0)
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (h : ∀ v, ⟪a, v⟫ = 0 → ⟪a, L v⟫ = 0) : ∃ d : ℝ, ∀ y, ⟪a, L y⟫ = d * ⟪a, y⟫ := by
  have hn : ⟪a, a⟫ ≠ 0 := by simpa using ha
  refine ⟨⟪a, L a⟫ / ⟪a, a⟫, fun y => ?_⟩
  have h1 := h (y - (⟪a, y⟫ / ⟪a, a⟫) • a) (by
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hn, sub_self])
  rw [_root_.map_sub, map_smul, inner_sub_right, inner_smul_right] at h1
  rw [sub_eq_zero.1 h1]; ring

lemma comap_scr_le (hg : Measurable g) :
    MeasurableSpace.comap (scr (k := k) (r := r) g) inferInstance ≤ (inferInstance : MeasurableSpace
      ((Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r))) :=
  (measurable_pi_iff.2 fun l => hg.comp ((measurable_pi_apply l).comp measurable_fst)).comap_le

/-- **Theorem 3, when the `τ²` term of the gain vanishes.** The law of the data has the same null
sets as Lebesgue measure (as every nondegenerate normal law), and the slope depends on some
observation other than `x₁` through an invertible matrix. -/
theorem gamma_zero_iff {ρ : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure ρ] {ν : Measure (EuclideanSpace ℝ (Fin r))} [IsProbabilityMeasure ν]
    (hac : (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) ≪ ρ)
    (hg : ContDiff ℝ 1 g)
    (hB : MemLp (fun q : _ × EuclideanSpace ℝ (Fin r) => Bg g b0 D0 q.1) 2 (ρ.prod ν))
    {i : Fin (k + 1)} (hi0 : i ≠ 0) (hi : Function.Injective (D0 i)) :
    err (ρ.prod ν) (MeasurableSpace.comap (scr g) inferInstance) (fun q => Bg g b0 D0 q.1) = 0 ↔
      (∀ y z, g y = g z) ∨ ∃ a : EuclideanSpace ℝ (Fin m), a ≠ 0 ∧
        (∃ φ : ℝ → ℝ, (StrictMono φ ∨ StrictAnti φ) ∧ ∀ y, g y = φ ⟪a, y⟫) ∧
        ∀ l, ∃ d : ℝ, ∀ y, ⟪a, D0 l y⟫ = d * ⟪a, y⟫ := by
  have hBc : Continuous (Bg g b0 D0) := continuous_Bg hg
  constructor
  · intro hz
    by_cases hconst : ∀ y z, g y = g z
    · exact Or.inl hconst
    right
    push Not at hconst
    -- the slope term is a function of the scores
    obtain ⟨T, -, hT⟩ := StronglyMeasurable.exists_eq_measurable_comp
      (stronglyMeasurable_condExp (f := fun q : _ × EuclideanSpace ℝ (Fin r) => Bg g b0 D0 q.1)
        (μ := ρ.prod ν) (m := MeasurableSpace.comap (scr (k := k) (r := r) g) inferInstance))
    have hz2 := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _)
      (hB.sub (Quantify.memLp_ce hB _)).integrable_sq).1 hz
    have hz3 : ∀ᵐ q ∂(ρ.prod ν), Bg g b0 D0 q.1 = T (g ∘ q.1) := by
      filter_upwards [hz2] with q hq
      have h1 := pow_eq_zero_iff two_ne_zero |>.1 hq
      rw [hT] at h1
      exact sub_eq_zero.1 h1
    have hTz : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))),
        Bg g b0 D0 z = T (g ∘ z) := by
      refine hac.ae_le ?_
      filter_upwards [Measure.ae_ae_of_ae_prod hz3] with z h
      obtain ⟨_, h'⟩ := h.exists
      exact h'
    obtain ⟨A, hA, hAf⟩ := fibre_of_Bg hg hTz hi0
    obtain ⟨a, ha, ⟨φ, hφc, hφi, hφ⟩, -⟩ := vector_core hg.continuous (lusin_of_contDiff hg) hconst
      hA (W := (D0 i : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) hi hAf
    refine ⟨a, ha, ⟨φ, hφc.strictMono_of_inj hφi, hφ⟩, fun l => aligned_of_orth ha fun v hv => ?_⟩
    -- moving one observation orthogonally to `a` keeps all scores
    have hper : v ∈ periods g := fun y => by rw [hφ, hφ, inner_add_right, hv, add_zero]
    have hae : (fun z => Bg g b0 D0 (z + Pi.single l v)) =ᵐ[volume] Bg g b0 D0 := by
      have h1 := (quasiMeasurePreserving_add_right
        (volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin m))) (Pi.single l v)).ae hTz
      filter_upwards [h1, hTz] with z h2 h3
      rw [h2, h3]
      congr 1; funext l'
      by_cases h : l' = l
      · subst h; simpa using hper (z l')
      · simp [h]
    have heq := (Continuous.ae_eq_iff_eq volume
      (hBc.comp (continuous_id.add continuous_const)) hBc).1 hae
    have hd : D0 l v ∈ periods g := by
      refine period_of_fderiv hg fun y => ?_
      let Y : Fin (k + 1) → EuclideanSpace ℝ (Fin m) := fun _ => y
      have h1 := congrFun heq Y
      have h2 : fderiv ℝ g ((Y + Pi.single l v : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) 0) = fderiv ℝ g y := by
        by_cases h : (0 : Fin (k + 1)) = l
        · subst h; simpa [Y] using fderiv_of_period hper y
        · simp [Y, h]
      have h3 : fderiv ℝ g ((Y + Pi.single l v : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) 0) (bz b0 D0 (Y + Pi.single l v))
          = fderiv ℝ g y (bz b0 D0 Y) := h1
      rw [h2, bz_add, map_add] at h3
      linarith
    have h1 := hd 0
    rw [hφ, hφ, zero_add, inner_zero_right] at h1
    exact hφi h1
  · intro h
    have hle := comap_scr_le (k := k) (r := r) hg.continuous.measurable
    suffices hm : StronglyMeasurable[MeasurableSpace.comap (scr (k := k) (r := r) g) inferInstance]
        (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r) =>
          Bg g b0 D0 q.1) by
      rw [err, condExp_of_stronglyMeasurable hle hm (hB.integrable one_le_two)]
      simp
    rcases h with hconst | ⟨a, ha, ⟨φ, hφ, hgφ⟩, hal⟩
    · have h0 : ∀ y, fderiv ℝ g y = 0 := fun y => by
        have : g = fun _ => g 0 := funext fun y => hconst y 0
        rw [this]; simp
      have h1 : ∀ z, Bg g b0 D0 z = 0 := fun z => by unfold Bg; rw [h0]; rfl
      simp only [h1]
      exact stronglyMeasurable_const
    · choose d hd using hal
      have hφm : Measurable φ ∧ Function.Injective φ := by
        rcases hφ with h | h
        · exact ⟨h.monotone.measurable, h.injective⟩
        · exact ⟨h.antitone.measurable, h.injective⟩
      obtain ⟨ψ, hψ, hψφ⟩ := (hφm.1.measurableEmbedding hφm.2).exists_measurable_extend
        (measurable_id : Measurable (id : ℝ → ℝ)) (fun _ => ⟨0⟩)
      have hψ' : ∀ t, ψ (φ t) = t := fun t => congrFun hψφ t
      have hn : ⟪a, a⟫ ≠ 0 := by simpa using ha
      have hper : ∀ v, ⟪a, v⟫ = 0 → v ∈ periods g := fun v hv y => by
        rw [hgφ, hgφ, inner_add_right, hv, add_zero]
      let P : ℝ → EuclideanSpace ℝ (Fin m) := fun t => (t / ⟪a, a⟫) • a
      have hP : ∀ y, ⟪a, y - P ⟪a, y⟫⟫ = 0 := fun y => by
        simp only [P]
        rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hn, sub_self]
      have h1 : ∀ y, fderiv ℝ g y = fderiv ℝ g (P ⟪a, y⟫) := fun y => by
        have := fderiv_of_period (hper _ (hP y)) (P ⟪a, y⟫)
        rwa [add_sub_cancel] at this
      have h2 : ∀ y v, ⟪a, v⟫ = 0 → fderiv ℝ g y v = 0 := fun y v hv => by
        have h3 := ((hg.differentiable one_ne_zero _).hasFDerivAt (x := y + (0 : ℝ) • v)
          ).comp_hasDerivAt (0 : ℝ) (line_deriv y v 0)
        have h4 : (g ∘ fun t : ℝ => y + t • v) = fun _ => g y := funext fun t =>
          hper (t • v) (by rw [inner_smul_right, hv, mul_zero]) y
        rw [h4] at h3
        have := h3.unique (hasDerivAt_const (0 : ℝ) (g y))
        simpa using this
      have h3 : ∀ y v, fderiv ℝ g y v = fderiv ℝ g y (P ⟪a, v⟫) := fun y v => by
        have := h2 y _ (hP v)
        rw [_root_.map_sub] at this
        exact sub_eq_zero.1 this
      have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
      have hPc : Continuous P := by simp only [P]; fun_prop
      let Q : ℝ × ℝ → ℝ := fun p => fderiv ℝ g (P p.1) (P p.2)
      have hQ : Measurable Q := by
        have c1 : Continuous Q :=
          (hg'.comp (hPc.comp continuous_fst)).clm_apply (hPc.comp continuous_snd)
        exact c1.measurable
      let sel : (Fin (k + 1) → ℝ) → ℝ × ℝ := fun F => (ψ (F 0), ⟪a, b0⟫ + ∑ l, d l * ψ (F l))
      have hsel : Measurable sel := by
        refine (hψ.comp (measurable_pi_apply 0)).prodMk (measurable_const.add ?_)
        have h : ∀ l, Measurable fun F : Fin (k + 1) → ℝ => d l * ψ (F l) := fun l =>
          (hψ.comp (measurable_pi_apply l)).const_mul _
        exact Finset.measurable_fun_sum Finset.univ fun l _ => h l
      let T : (Fin (k + 1) → ℝ) → ℝ := fun F => Q (sel F)
      have hT : Measurable T := hQ.comp hsel
      have e : (fun q : (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin r) =>
          Bg g b0 D0 q.1) = T ∘ scr g := by
        funext q
        have h5 : ⟪a, bz b0 D0 q.1⟫ = ⟪a, b0⟫ + ∑ l, d l * ψ (g (q.1 l)) := by
          rw [bz, inner_add_right, inner_sum]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by rw [hd, hgφ, hψ']
        show fderiv ℝ g (q.1 0) (bz b0 D0 q.1)
          = fderiv ℝ g (P (ψ (g (q.1 0)))) (P (⟪a, b0⟫ + ∑ l, d l * ψ (g (q.1 l))))
        rw [← h5, h3, h1 (q.1 0), hgφ (q.1 0), hψ']
      rw [e]
      exact (hT.comp (comap_measurable _)).stronglyMeasurable

end VectorH
#print axioms VectorH.gamma_zero_iff
