/-
Ricky's Theorem 2 (general Borel `g`, essential periods) and Corollary 3,
including the measurable-factorisation step via Lusin separation.
-/
import Leanproj.Extensions7
import Leanproj.Extensions5

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace CompositeExt

section Separation

/-- **Measurable factorisation (Lusin separation).** If `Φ` is Borel and constant on the fibres
of a Borel map `G` within a Borel set `A`, then `Φ = q ∘ G` on `A` for some Borel `q`. -/
theorem factor_of_fiber_const {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {G : X → Y} (hG : Measurable G) {Φ : X → ℝ} (hΦ : Measurable Φ)
    {A : Set X} (hA : MeasurableSet A)
    (hconst : ∀ x ∈ A, ∀ x' ∈ A, G x = G x' → Φ x = Φ x') :
    ∃ q : Y → ℝ, Measurable q ∧ ∀ x ∈ A, Φ x = q (G x) := by
  have : StandardBorelSpace A := hA.standardBorel
  -- for each `r`, separate the images of `{Φ < r}` and `{Φ ≥ r}` inside `A`
  have hsep : ∀ r : ℝ, ∃ C : Set Y, MeasurableSet C ∧
      ∀ x ∈ A, (G x ∈ C ↔ Φ x < r) := by
    intro r
    have h1 : AnalyticSet (G '' (A ∩ Φ ⁻¹' Iio r)) :=
      (hA.inter (hΦ measurableSet_Iio)).analyticSet_image hG
    have h2 : AnalyticSet (G '' (A \ Φ ⁻¹' Iio r)) :=
      (hA.diff (hΦ measurableSet_Iio)).analyticSet_image hG
    have hdisj : Disjoint (G '' (A ∩ Φ ⁻¹' Iio r)) (G '' (A \ Φ ⁻¹' Iio r)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, ⟨hxA, hx⟩, rfl⟩ ⟨x', ⟨hx'A, hx'⟩, he⟩
      exact hx' (by rw [mem_preimage, hconst x' hx'A x hxA he]; exact hx)
    obtain ⟨C, hsub, hdC, hC⟩ := h1.measurablySeparable h2 hdisj
    refine ⟨C, hC, fun x hx => ⟨fun hGC => ?_, fun hlt => hsub ⟨x, ⟨hx, hlt⟩, rfl⟩⟩⟩
    by_contra hge
    exact Set.disjoint_left.1 hdC ⟨x, ⟨hx, hge⟩, rfl⟩ hGC
  choose C hC hCiff using hsep
  -- `Φ` restricted to `A` is measurable for the pulled-back σ-algebra
  have hm : Measurable[MeasurableSpace.comap (G ∘ (Subtype.val : A → X)) inferInstance]
      (Φ ∘ (Subtype.val : A → X)) := by
    refine measurable_of_Iio (mδ := MeasurableSpace.comap (G ∘ (Subtype.val : A → X))
      inferInstance) fun r => ?_
    refine ⟨C r, hC r, ?_⟩
    ext ⟨x, hx⟩
    simp only [mem_preimage, Function.comp_apply, mem_Iio]
    exact hCiff r x hx
  obtain ⟨q, hq, hqe⟩ := hm.exists_eq_measurable_comp
  exact ⟨q, hq, fun x hx => congrFun hqe ⟨x, hx⟩⟩

end Separation

/-! ## Essential periods -/

section EssPer

/-- Essential periods `P_g = {d : g(z + d) = g(z) for a.e. z}`. -/
def essPer (g : ℝ → ℝ) : Set ℝ := {d | ∀ᵐ z ∂(volume : Measure ℝ), g (z + d) = g z}

lemma zero_mem_essPer (g : ℝ → ℝ) : (0 : ℝ) ∈ essPer g := ae_of_all _ fun z => by simp

lemma add_mem_essPer {g : ℝ → ℝ} {a b : ℝ} (ha : a ∈ essPer g) (hb : b ∈ essPer g) :
    a + b ∈ essPer g := by
  have hb' : ∀ᵐ z ∂(volume : Measure ℝ), g ((z + a) + b) = g (z + a) := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae hb
    exact h
  filter_upwards [ha, hb'] with z h1 h2
  rw [← add_assoc, h2, h1]

lemma sum_mem_essPer {g : ℝ → ℝ} {ι : Type*} (s : Finset ι) {d : ι → ℝ}
    (hd : ∀ i ∈ s, d i ∈ essPer g) : ∑ i ∈ s, d i ∈ essPer g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_essPer g
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_essPer (hd a (Finset.mem_insert_self _ _))
      (ih fun i hi => hd i (Finset.mem_insert_of_mem hi))

/-- Lemma 1, forward direction: essential periods leave `M_t` unchanged. -/
lemma Mt_add_essPer {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) {d : ℝ}
    (hd : d ∈ essPer g) (t s : ℝ) : Mt g v t (s + d) = Mt g v t s := by
  have hS : MeasurableSet {z | g z ≤ t} := measurableSet_le hg measurable_const
  have hset : {z | g (z + d) ≤ t} =ᵐ[volume] {z | g z ≤ t} := by
    filter_upwards [hd] with z hz
    rw [hz]
  unfold Mt
  rw [← gaussianReal_map_add_const, Measure.map_apply (measurable_add_const d) hS]
  exact measure_congr ((gaussianReal_absolutelyContinuous s hv).ae_le hset)

end EssPer

/-! ## Ricky's Theorem 2 -/

section Thm2

variable {v : ℝ≥0} {k : ℕ}

/-- The Fubini/continuity step of Theorem 2's necessity, for one index `i`, using a second
index `j ≠ i` with `w j ≠ 0`. -/
theorem shift_step (hv : v ≠ 0) {g : ℝ → ℝ} (w : Fin (k + 1) → ℝ) (c : ℝ)
    {i j : Fin (k + 1)} (hij : j ≠ i) (hj : w j ≠ 0)
    {q : ℚ → (Fin (k + 1) → ℝ) → ℝ≥0∞}
    (hall : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)),
      ∀ t : ℚ, Mt g v t (c + w ⬝ᵥ z) = q t (g ∘ z)) :
    ∃ E : Set ℝ, volume Eᶜ = 0 ∧ ∀ u ∈ E, ∀ u' ∈ E, g u = g u' → ∀ (t : ℚ) (s : ℝ),
      Mt g v t (s + w i * (u - u')) = Mt g v t s := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) i
  rw [← volume_pi, ← volume_pi] at hmp
  have hsymm : ∀ p : ℝ × (Fin k → ℝ), e.symm p = Fin.insertNth i p.1 p.2 := fun p => rfl
  have hprod := hmp.symm.quasiMeasurePreserving.ae hall
  have hae2 := Measure.ae_ae_of_ae_prod hprod
  set E : Set ℝ := {u | ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)),
    ∀ t : ℚ, Mt g v t (c + w ⬝ᵥ e.symm (u, y)) = q t (g ∘ e.symm (u, y))}
  refine ⟨E, by have : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ E := hae2; rwa [ae_iff] at this, ?_⟩
  set L : (Fin k → ℝ) → ℝ := fun y => ∑ l, w (i.succAbove l) * y l
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij
  intro u hu u' hu' hgu t s
  have hae : ∀ᵐ y ∂(volume : Measure (Fin k → ℝ)),
      (Mt g v t (c + w i * u + L y)).toReal = (Mt g v t (c + w i * u' + L y)).toReal := by
    filter_upwards [hu, hu'] with y hy hy'
    have h1 := hy t
    have h2 := hy' t
    simp only [hsymm, dot_insertNth] at h1 h2
    rw [comp_insertNth_eq i hgu y] at h1
    rw [add_assoc, add_assoc, h1, h2]
  have hcont : ∀ u₀ : ℝ, Continuous fun y => (Mt g v t (c + w i * u₀ + L y)).toReal :=
    fun u₀ => (continuous_gaussianReal_apply hv _).comp (by fun_prop)
  have heq := (Continuous.ae_eq_iff_eq volume (hcont u) (hcont u')).1 hae
  set y : Fin k → ℝ := Pi.single j' ((s - c - w i * u') / w j)
  have hLy : L y = s - c - w i * u' := by
    simp only [L, y]
    rw [Finset.sum_eq_single j' (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, hj']
    field_simp
  have := congrFun heq y
  simp only [hLy] at this
  rw [show c + w i * u + (s - c - w i * u') = s + w i * (u - u') by ring,
    show c + w i * u' + (s - c - w i * u') = s by ring] at this
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

/-- **Ricky's Theorem 2, necessity.** -/
theorem thm2_necessity (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Measurable g)
    (w : Fin (k + 1) → ℝ) (c : ℝ) {i₀ j₀ : Fin (k + 1)} (hne : i₀ ≠ j₀) (hi₀ : w i₀ ≠ 0)
    (hj₀ : w j₀ ≠ 0)
    (hfact : ∀ t : ℚ, ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞,
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z)) :
    ∃ E : Set ℝ, volume Eᶜ = 0 ∧
      ∀ u ∈ E, ∀ u' ∈ E, g u = g u' → ∀ i, w i * (u - u') ∈ essPer g := by
  choose q hq using hfact
  have hall : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)),
      ∀ t : ℚ, Mt g v t (c + w ⬝ᵥ z) = q t (g ∘ z) := ae_all_iff.2 hq
  have hpartner : ∀ i : Fin (k + 1), ∃ j, j ≠ i ∧ w j ≠ 0 := by
    intro i
    by_cases h : i = j₀
    · exact ⟨i₀, by rw [h]; exact hne, hi₀⟩
    · exact ⟨j₀, Ne.symm h, hj₀⟩
  choose j hji hj using hpartner
  have hstep := fun i => shift_step hv w c (hji i) (hj i) hall
  choose E hE hEs using hstep
  refine ⟨⋂ i, E i, ?_, fun u hu u' hu' hgu i => ?_⟩
  · rw [compl_iInter]; exact measure_iUnion_null hE
  · exact essPeriod_of_shift hv hg (hEs i u (mem_iInter.1 hu i) u' (mem_iInter.1 hu' i) hgu)

/-- **Ricky's Theorem 2, sufficiency** (any number of nonzero weights). -/
theorem thm2_sufficiency (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Measurable g)
    (w : Fin (k + 1) → ℝ) (c : ℝ) {E : Set ℝ} (hE : volume Eᶜ = 0)
    (hcond : ∀ u ∈ E, ∀ u' ∈ E, g u = g u' → ∀ i, w i * (u - u') ∈ essPer g) (t : ℝ) :
    ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable q ∧
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z) := by
  -- a Borel full-measure subset of `E`
  set E' : Set ℝ := (toMeasurable volume Eᶜ)ᶜ
  have hE'm : MeasurableSet E' := (measurableSet_toMeasurable _ _).compl
  have hE'E : E' ⊆ E := fun u hu => by
    by_contra h; exact hu (subset_toMeasurable _ _ h)
  have hE'c : volume E'ᶜ = 0 := by simp [E', measure_toMeasurable, hE]
  set A : Set (Fin (k + 1) → ℝ) := {z | ∀ i, z i ∈ E'}
  have hA : MeasurableSet A := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hE'm
  set Φ : (Fin (k + 1) → ℝ) → ℝ := fun z => (Mt g v t (c + w ⬝ᵥ z)).toReal
  have hΦ : Measurable Φ :=
    (measurable_Mt hv g t).ennreal_toReal.comp (Continuous.measurable (by fun_prop))
  have hG : Measurable fun z : Fin (k + 1) → ℝ => g ∘ z :=
    measurable_pi_iff.2 fun l => hg.comp (measurable_pi_apply l)
  have hconst : ∀ z ∈ A, ∀ z' ∈ A, g ∘ z = g ∘ z' → Φ z = Φ z' := by
    intro z hz z' hz' he
    have hper : ∑ i, w i * (z i - z' i) ∈ essPer g :=
      sum_mem_essPer _ fun i _ => hcond _ (hE'E (hz i)) _ (hE'E (hz' i)) (congrFun he i) i
    have : c + w ⬝ᵥ z = (c + w ⬝ᵥ z') + ∑ i, w i * (z i - z' i) := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]; ring
    simp only [Φ, this, Mt_add_essPer hv hg hper]
  obtain ⟨q, hq, hqe⟩ := factor_of_fiber_const hG hΦ hA hconst
  refine ⟨fun y => ENNReal.ofReal (q y), ENNReal.measurable_ofReal.comp hq, ?_⟩
  have hAae : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), z ∈ A := by
    rw [ae_iff]
    have : {z : Fin (k + 1) → ℝ | ¬ z ∈ A} = ⋃ i, (fun z : Fin (k + 1) → ℝ => z i) ⁻¹' E'ᶜ := by
      ext z; simp [A]
    rw [this, volume_pi]
    exact measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ hE'c
  filter_upwards [hAae] with z hz
  have hne : Mt g v t (c + w ⬝ᵥ z) ≠ ⊤ := measure_ne_top _ _
  rw [← hqe z hz, ENNReal.ofReal_toReal hne]

/-- **Ricky's Theorem 2** (factorised form). -/
theorem thm2_iff (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Measurable g)
    (w : Fin (k + 1) → ℝ) (c : ℝ) {i₀ j₀ : Fin (k + 1)} (hne : i₀ ≠ j₀) (hi₀ : w i₀ ≠ 0)
    (hj₀ : w j₀ ≠ 0) :
    (∀ t : ℝ, ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable q ∧
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z))
      ↔ ∃ E : Set ℝ, volume Eᶜ = 0 ∧
        ∀ u ∈ E, ∀ u' ∈ E, g u = g u' → ∀ i, w i * (u - u') ∈ essPer g := by
  constructor
  · intro h
    refine thm2_necessity hv hg w c hne hi₀ hj₀ fun t => ?_
    obtain ⟨q, -, hq⟩ := h t
    exact ⟨q, hq⟩
  · rintro ⟨E, hE, hcond⟩ t
    exact thm2_sufficiency hv hg w c hE hcond t

/-- **Corollary 3 (aperiodic `g`).** If `P_g = {0}`, equivalence holds iff `g` is injective on
a set of full measure. -/
theorem cor3 (hv : v ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) (hP : essPer g = {0})
    (w : Fin (k + 1) → ℝ) (c : ℝ) {i₀ j₀ : Fin (k + 1)} (hne : i₀ ≠ j₀) (hi₀ : w i₀ ≠ 0)
    (hj₀ : w j₀ ≠ 0) :
    (∀ t : ℝ, ∃ q : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable q ∧
      ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)), Mt g v t (c + w ⬝ᵥ z) = q (g ∘ z))
      ↔ ∃ E : Set ℝ, volume Eᶜ = 0 ∧ Set.InjOn g E := by
  rw [thm2_iff hv hg w c hne hi₀ hj₀, hP]
  constructor
  · rintro ⟨E, hE, h⟩
    refine ⟨E, hE, fun u hu u' hu' he => ?_⟩
    have := h u hu u' hu' he i₀
    rw [mem_singleton_iff, mul_eq_zero] at this
    exact sub_eq_zero.1 (this.resolve_left hi₀)
  · rintro ⟨E, hE, hinj⟩
    refine ⟨E, hE, fun u hu u' hu' he i => ?_⟩
    rw [hinj hu hu' he, sub_self, mul_zero, mem_singleton_iff]

end Thm2

/-! ## Ricky's Theorem 2 end to end -/

section Thm2Full

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem multivariateGaussian_ac_volume {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    multivariateGaussian m S ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  set A := CFC.sqrt S with hA
  have hS0 : 0 ≤ S := hS.posSemidef.nonneg
  have hAA : A * A = S := CFC.sqrt_mul_sqrt_self S hS0
  have hAu : IsUnit A := by
    have : IsUnit (A * A) := hAA ▸ hS.isUnit
    exact isUnit_of_mul_isUnit_left this
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    toEuclideanCLM (𝕜 := ℝ) A with hL
  have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    have hu : IsUnit (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      obtain ⟨B, hB⟩ := hAu.exists_right_inv
      obtain ⟨C, hC⟩ := hAu.exists_left_inv
      refine ⟨⟨_, (toEuclideanCLM (𝕜 := ℝ) B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _), ?_, ?_⟩, rfl⟩
      · ext x : 1
        have hBC : C = B := by
          calc C = C * (A * B) := by rw [hB, Matrix.mul_one]
            _ = B := by rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
        change toEuclideanCLM (𝕜 := ℝ) A (toEuclideanCLM (𝕜 := ℝ) B x) = x
        apply (WithLp.ofLp_injective 2)
        simp [Matrix.mulVec_mulVec, hB]
      · ext x : 1
        have hBC : C = B := by
          calc C = C * (A * B) := by rw [hB, Matrix.mul_one]
            _ = B := by rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
        change toEuclideanCLM (𝕜 := ℝ) B (toEuclideanCLM (𝕜 := ℝ) A x) = x
        apply (WithLp.ofLp_injective 2)
        simp [Matrix.mulVec_mulVec, ← hBC, hC]
    exact (LinearMap.isUnit_iff_isUnit_det _).1 hu |>.ne_zero
  have hmapL : Measure.map L (volume : Measure (EuclideanSpace ℝ (Fin n)))
      = ENNReal.ofReal |(LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hc : ENNReal.ofReal |(LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))⁻¹| ≠ 0 := by
    simpa using hdet
  have hT : (fun x => m + L x) = (fun y => m + y) ∘ L := rfl
  have hmapT : Measure.map (fun x => m + L x) (volume : Measure (EuclideanSpace ℝ (Fin n)))
      = ENNReal.ofReal |(LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))⁻¹| • volume := by
    rw [hT, ← Measure.map_map (measurable_const_add m) L.continuous.measurable, hmapL,
      Measure.map_smul, map_add_left_eq_self]
    exact (measurable_const_add m).aemeasurable
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin n)) ≪ volume := by
    rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin n)).map_eq, volume_pi]
    exact (pi_ac _ _ fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero).map
      (by fun_prop)
  unfold multivariateGaussian
  refine (hstd.map (by fun_prop : Measurable fun x => m + L x)).trans ?_
  rw [hmapT]
  exact Measure.smul_absolutelyContinuous


theorem law_ac_volume {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n : ℕ}
    {H : Ω → Fin n → ℝ} (hH : HasGaussianLaw H μ)
    (hK : (Matrix.of fun i j => cov[fun ω => H ω i, fun ω => H ω j; μ]).PosDef) :
    μ.map H ≪ (volume : Measure (Fin n → ℝ)) := by
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hX : HasGaussianLaw (fun ω => L (H ω)) μ := hH.map_equiv_fun L
  have hlaw := map_eq_multivariateGaussian hX hK.posSemidef
  have : μ.map H = (μ.map (fun ω => L (H ω))).map (WithLp.ofLp (p := 2)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.aemeasurable)]
    rfl
  rw [this, hlaw, ← (PiLp.volume_preserving_ofLp (ι := Fin n)).map_eq]
  exact (multivariateGaussian_ac_volume _ hK).map (by fun_prop)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {k : ℕ}

/-- **Ricky's Theorem 2, end to end.** From the joint Gaussian law of `(h(x_1..x_n), h(x))`
with a nondegenerate residual and at least two nonzero kriging weights: the Composite and
BlackBox-Induced posteriors of `g(h(x))` agree for every threshold iff, off a null set,
`g(u) = g(u')` forces every `w_i (u - u')` to be an essential period of `g`. -/
theorem ricky_thm2 {H : Fin (k + 1) → Ω → ℝ} {Y : Ω → ℝ}
    (hHm : ∀ i, Measurable (H i)) (hYm : Measurable Y)
    (hG : HasGaussianLaw (fun ω => (fun i => H i ω, Y ω)) μ)
    (hK : (Matrix.of fun i j => cov[H i, H j; μ]).PosDef)
    {w : Fin (k + 1) → ℝ}
    (hw : w = (Matrix.of fun i j => cov[H i, H j; μ])⁻¹ *ᵥ (fun j => cov[H j, Y; μ]))
    (hv : (Var[fun ω => Y ω - ∑ i, w i * H i ω; μ]).toNNReal ≠ 0)
    {g : ℝ → ℝ} (hgm : Measurable g)
    {i₀ j₀ : Fin (k + 1)} (hne : i₀ ≠ j₀) (hi₀ : w i₀ ≠ 0) (hj₀ : w j₀ ≠ 0) :
    (∀ t : ℝ,
      μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => g (H i ω)) inferInstance] =ᵐ[μ]
        μ[{ω | g (Y ω) ≤ t}.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω i => H i ω) inferInstance])
      ↔ ∃ E : Set ℝ, volume Eᶜ = 0 ∧
        ∀ u ∈ E, ∀ u' ∈ E, g u = g u' → ∀ i, w i * (u - u') ∈ essPer g := by
  have hP : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  obtain ⟨-, -, -, hlaw, hcond⟩ :=
    gp_conditioning hHm hYm hG ((Matrix.isUnit_iff_isUnit_det _).1 hK.isUnit)
  rw [← hw] at hlaw hcond
  set ε := fun ω => Y ω - ∑ i, w i * H i ω
  set v := (Var[ε; μ]).toNNReal
  set mε := μ[ε]
  set Hv : Ω → Fin (k + 1) → ℝ := fun ω i => H i ω
  have hHv : Measurable Hv := measurable_pi_iff.2 hHm
  set Gm : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun z => g ∘ z
  have hGm : Measurable Gm :=
    measurable_pi_iff.2 fun l => hgm.comp (measurable_pi_apply l)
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
  have hKH : (Matrix.of fun i j => cov[fun ω => Hv ω i, fun ω => Hv ω j; μ]).PosDef := by
    simpa using hK
  constructor
  · intro h
    refine thm2_necessity hv hgm w mε hne hi₀ hj₀ fun t => ?_
    obtain ⟨q, hq, hqe⟩ := h t
    refine ⟨fun y => ENNReal.ofReal (q y), ?_⟩
    have hset : MeasurableSet {z : Fin (k + 1) → ℝ |
        (Mt g v t (mε + w ⬝ᵥ z)).toReal = q (Gm z)} :=
      measurableSet_eq_fun (hMm t) (hq.comp hGm)
    have hlawae := (ae_map_iff hHv.aemeasurable hset).2 hqe
    have hvol := (volume_ac_law hG.fst hKH).ae_le hlawae
    filter_upwards [hvol] with z hz
    have hne : Mt g v t (mε + w ⬝ᵥ z) ≠ ⊤ := measure_ne_top _ _
    rw [← hz, ENNReal.ofReal_toReal hne]
  · rintro ⟨E, hE, hcond'⟩ t
    obtain ⟨q, hq, hqe⟩ := thm2_sufficiency hv hgm w mε hE hcond' t
    refine ⟨fun y => (q y).toReal, hq.ennreal_toReal, ?_⟩
    have hset : MeasurableSet {z : Fin (k + 1) → ℝ |
        (Mt g v t (mε + w ⬝ᵥ z)).toReal = (q (Gm z)).toReal} :=
      measurableSet_eq_fun (hMm t) (hq.ennreal_toReal.comp hGm)
    have hvol : ∀ᵐ z ∂(volume : Measure (Fin (k + 1) → ℝ)),
        (Mt g v t (mε + w ⬝ᵥ z)).toReal = (q (Gm z)).toReal := by
      filter_upwards [hqe] with z hz
      rw [hz]
    have hlawae := (law_ac_volume hG.fst hKH).ae_le hvol
    exact (ae_map_iff hHv.aemeasurable hset).1 hlawae

end Thm2Full

end CompositeExt

#print axioms CompositeExt.thm2_iff
#print axioms CompositeExt.cor3
#print axioms CompositeExt.ricky_thm2
