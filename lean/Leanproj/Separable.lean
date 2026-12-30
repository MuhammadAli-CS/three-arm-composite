/-
Main paper, Theorem 2(b), matrix version: under a separable covariance
`Cov(h(x)_a, h(x')_b) = k(x,x') B_{ab}`, condition (C) holds for every matrix `A`, any mean, any
design (singular Gram matrices included), jointly over every finite set of query points.
-/
import Leanproj.Extensions9
import Leanproj.Props2

open MeasureTheory ProbabilityTheory Matrix

namespace CompositeExt

section Separable

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {n q m p : ℕ}

/-- Selects the design rows of the stacked vector `(h(x_i)_a, h(x'_k)_a)`. -/
def selX (n q m : ℕ) : Matrix (Fin n × Fin m) ((Fin n ⊕ Fin q) × Fin m) ℝ :=
  Matrix.of fun u s => if s = (Sum.inl u.1, u.2) then 1 else 0

/-- `z(x'_k) = A h(x'_k)` as a linear image of the stacked vector. -/
def selZ (A : Matrix (Fin p) (Fin m) ℝ) (n q : ℕ) :
    Matrix (Fin q × Fin p) ((Fin n ⊕ Fin q) × Fin m) ℝ :=
  Matrix.of fun u s => if s.1 = Sum.inr u.1 then A u.2 s.2 else 0

/-- `A` applied to every design row. -/
def rowA (A : Matrix (Fin p) (Fin m) ℝ) (n : ℕ) : Matrix (Fin n × Fin p) (Fin n × Fin m) ℝ :=
  Matrix.of fun u s => if s.1 = u.1 then A u.2 s.2 else 0

lemma selX_mulVec (v : (Fin n ⊕ Fin q) × Fin m → ℝ) (u : Fin n × Fin m) :
    (selX n q m *ᵥ v) u = v (Sum.inl u.1, u.2) := by
  simp [selX, mulVec, dotProduct]

lemma selZ_mulVec (A : Matrix (Fin p) (Fin m) ℝ) (v : (Fin n ⊕ Fin q) × Fin m → ℝ)
    (u : Fin q × Fin p) :
    (selZ A n q *ᵥ v) u = (A *ᵥ fun a => v (Sum.inr u.1, a)) u.2 := by
  simp only [selZ, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (Sum.inr u.1)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma rowA_mulVec (A : Matrix (Fin p) (Fin m) ℝ) (v : Fin n × Fin m → ℝ) (u : Fin n × Fin p) :
    (rowA A n *ᵥ v) u = (A *ᵥ fun a => v (u.1, a)) u.2 := by
  simp only [rowA, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single u.1]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Kriging weights exist also when the design Gram matrix is singular. -/
lemma exists_weights {k : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} (hk : k.PosSemidef) :
    ∃ W : Matrix (Fin q) (Fin n) ℝ, ∀ l j,
      k (Sum.inr l) (Sum.inl j) = ∑ i, W l i * k (Sum.inl i) (Sum.inl j) := by
  classical
  let M : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ := Matrix.of fun l s => if s = Sum.inr l then 1 else 0
  let L : Matrix (Fin n) (Fin n ⊕ Fin q) ℝ := Matrix.of fun i s => if s = Sum.inl i then 1 else 0
  obtain ⟨W, hW⟩ := exists_regression hk M L
  refine ⟨W, fun l j => ?_⟩
  have h := congrFun (congrFun hW l) j
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero,
    Matrix.mul_assoc W, Matrix.mul_assoc W] at h
  have e1 : (M * k * Lᵀ) l j = k (Sum.inr l) (Sum.inl j) := by
    simp [Matrix.mul_apply, M, L]
  have e2 : ∀ i, (L * k * Lᵀ) i j = k (Sum.inl i) (Sum.inl j) := by
    intro i; simp [Matrix.mul_apply, L]
  rw [e1, Matrix.mul_apply] at h
  simpa [e2] using h

/-- **Theorem 2(b).** `X ω (s, a)` is `h(x_s)_a`, with `s` running over design and query points. -/
theorem thm2b {X : Ω → (Fin n ⊕ Fin q) × Fin m → ℝ} (hXm : Measurable X)
    (hG : HasGaussianLaw X μ) {k : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} (hk : k.PosSemidef)
    {B : Matrix (Fin m) (Fin m) ℝ}
    (hsep : ∀ s a t b, cov[fun ω => X ω (s, a), fun ω => X ω (t, b); μ] = k s t * B a b)
    (A : Matrix (Fin p) (Fin m) ℝ) (S : Set (Fin q × Fin p → ℝ)) (hS : MeasurableSet S) :
    μ⟦(fun ω (u : Fin q × Fin p) => (A *ᵥ fun a => X ω (Sum.inr u.1, a)) u.2) ⁻¹' S |
        MeasurableSpace.comap (fun ω (u : Fin n × Fin m) => X ω (Sum.inl u.1, u.2)) inferInstance⟧
      =ᵐ[μ]
    μ⟦(fun ω (u : Fin q × Fin p) => (A *ᵥ fun a => X ω (Sum.inr u.1, a)) u.2) ⁻¹' S |
        MeasurableSpace.comap
          (fun ω (u : Fin n × Fin p) => (A *ᵥ fun a => X ω (Sum.inl u.1, a)) u.2)
          inferInstance⟧ := by
  classical
  have := hG.isProbabilityMeasure
  have hX2 : ∀ i, MemLp (fun ω => X ω i) 2 μ := fun i => (hG.eval i).memLp_two
  set C := covMat X μ with hC
  set MV := selX n q m
  set MZ := selZ A n q
  set L := rowA A n
  obtain ⟨W, hW⟩ := exists_weights hk
  obtain ⟨P, hP⟩ := exists_regression (covMat_posSemidef hX2) MV (L * MV)
  -- `Cov(z', vec H) = (W ⊗ I) Cov(AH, vec H)`
  let W' : Matrix (Fin q × Fin p) (Fin n × Fin p) ℝ :=
    Matrix.of fun u s => if s.2 = u.2 then W u.1 s.1 else 0
  have hCa : ∀ s a t b, C (s, a) (t, b) = k s t * B a b := fun s a t b => hsep s a t b
  have c1 : ∀ (u : Fin q × Fin p) (v : Fin n × Fin m), (MZ * C * MVᵀ) u v
      = k (Sum.inr u.1) (Sum.inl v.1) * ∑ a, A u.2 a * B a v.2 := by
    intro u v
    have h1 : (MZ * C * MVᵀ) u v = (MZ *ᵥ fun s => C s (Sum.inl v.1, v.2)) u := by
      rw [Matrix.mul_apply]
      simp [MV, selX, Matrix.mul_apply, mulVec, dotProduct]
    rw [h1, selZ_mulVec, Finset.mul_sum]
    simp only [mulVec, dotProduct, hCa]
    exact Finset.sum_congr rfl fun a _ => by ring
  have c2 : ∀ (u : Fin n × Fin p) (v : Fin n × Fin m), (L * MV * C * MVᵀ) u v
      = k (Sum.inl u.1) (Sum.inl v.1) * ∑ a, A u.2 a * B a v.2 := by
    intro u v
    have h1 : (L * MV * C * MVᵀ) u v = (L *ᵥ (MV *ᵥ fun s => C s (Sum.inl v.1, v.2))) u := by
      rw [mulVec_mulVec, Matrix.mul_apply]
      simp [MV, selX, Matrix.mul_apply, mulVec, dotProduct]
    rw [h1, rowA_mulVec, Finset.mul_sum]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := selX_mulVec (n := n) (q := q) (fun s => C s (Sum.inl v.1, v.2)) (u.1, a)
    simp only [mulVec, dotProduct] at this
    rw [this, hCa]; ring
  have key : MZ * C * MVᵀ = W' * (L * MV * C * MVᵀ) := by
    ext u v
    rw [c1, Matrix.mul_apply, hW, Finset.sum_mul]
    simp only [c2, W', Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  have hcov : MZ * C * (MV - P * (L * MV))ᵀ = 0 := by
    have hR : MV - P * (L * MV) = (1 - P * L) * MV := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have h0 : L * MV * C * (MV - P * (L * MV))ᵀ = 0 := by
      have := congrArg Matrix.transpose hP
      have hs : (covMat X μ)ᵀ = covMat X μ := covMat_transpose X
      simpa [Matrix.transpose_mul, hC, hs, Matrix.mul_assoc] using this
    rw [hR, Matrix.transpose_mul, ← Matrix.mul_assoc] at h0 ⊢
    rw [key, Matrix.mul_assoc, h0, Matrix.mul_zero]
  have h := (thm2a hXm hG MV MZ L P hP).2 hcov S hS
  have e1 : (fun ω => MZ *ᵥ X ω)
      = fun ω (u : Fin q × Fin p) => (A *ᵥ fun a => X ω (Sum.inr u.1, a)) u.2 := by
    ext ω u; exact selZ_mulVec A (X ω) u
  have e2 : (fun ω => MV *ᵥ X ω) = fun ω (u : Fin n × Fin m) => X ω (Sum.inl u.1, u.2) := by
    ext ω u; exact selX_mulVec (X ω) u
  have e3 : (fun ω => (L * MV) *ᵥ X ω)
      = fun ω (u : Fin n × Fin p) => (A *ᵥ fun a => X ω (Sum.inl u.1, a)) u.2 := by
    ext ω u
    rw [← mulVec_mulVec, rowA_mulVec]
    congr 2; ext a; exact selX_mulVec (X ω) (u.1, a)
  rwa [e1, e2, e3] at h

/-- **Last sentence of Theorem 2(b).** With `g(y) = φ(A y + b)`, `φ : ℝᵖ → ℝʳ` Borel and
injective, the two posteriors of
`(f(x'_1), …, f(x'_q))` agree on every event. -/
theorem thm2b_posteriors {r : ℕ} [IsProbabilityMeasure μ]
    {X : Ω → (Fin n ⊕ Fin q) × Fin m → ℝ} (hXm : Measurable X)
    (hG : HasGaussianLaw X μ) {k : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} (hk : k.PosSemidef)
    {B : Matrix (Fin m) (Fin m) ℝ}
    (hsep : ∀ s a t b, cov[fun ω => X ω (s, a), fun ω => X ω (t, b); μ] = k s t * B a b)
    (A : Matrix (Fin p) (Fin m) ℝ) (b : Fin p → ℝ) {φ : (Fin p → ℝ) → Fin r → ℝ}
    (hφ : Measurable φ) (hinj : Function.Injective φ)
    (E : Set (Fin q → Fin r → ℝ)) (hE : MeasurableSet E) :
    μ⟦(fun ω (l : Fin q) => φ (A *ᵥ (fun a => X ω (Sum.inr l, a)) + b)) ⁻¹' E |
        MeasurableSpace.comap (fun ω (u : Fin n × Fin m) => X ω (Sum.inl u.1, u.2)) inferInstance⟧
      =ᵐ[μ]
    μ⟦(fun ω (l : Fin q) => φ (A *ᵥ (fun a => X ω (Sum.inr l, a)) + b)) ⁻¹' E |
        MeasurableSpace.comap
          (fun ω (i : Fin n) => φ (A *ᵥ (fun a => X ω (Sum.inl i, a)) + b)) inferInstance⟧ := by
  have mH : Measurable fun ω (u : Fin n × Fin m) => X ω (Sum.inl u.1, u.2) := by fun_prop
  have mZ : Measurable fun ω (u : Fin q × Fin p) =>
      (A *ᵥ fun a => X ω (Sum.inr u.1, a)) u.2 := by
    simp only [mulVec, dotProduct]; fun_prop
  let T : (Fin n × Fin m → ℝ) → (Fin n × Fin p → ℝ) :=
    fun v u => (A *ᵥ fun a => v (u.1, a)) u.2
  have mT : Measurable T := by simp only [T, mulVec, dotProduct]; fun_prop
  let Φ : ∀ c : ℕ, (Fin c × Fin p → ℝ) → Fin c → Fin r → ℝ :=
    fun c v l => φ (fun a => v (l, a) + b a)
  have mΦ : ∀ c, Measurable (Φ c) := fun c =>
    measurable_pi_iff.2 fun l => hφ.comp (by fun_prop)
  have iΦ : ∀ c, Function.Injective (Φ c) := by
    intro c v v' h
    ext ⟨l, a⟩
    have := congrFun (hinj (congrFun h l)) a
    simpa using this
  have h := (CompositeProps.thm1_iff (μ := μ) mH mT (mΦ n) MeasurableSet.univ
    (iΦ n).injOn (ae_of_all _ fun _ => Set.mem_univ _) mZ (mΦ q) MeasurableSet.univ
    (iΦ q).injOn (ae_of_all _ fun _ => Set.mem_univ _)).2
    (fun S hS => thm2b hXm hG hk hsep A S hS) E hE
  exact h

end Separable

end CompositeExt

#print axioms CompositeExt.thm2b
#print axioms CompositeExt.thm2b_posteriors
