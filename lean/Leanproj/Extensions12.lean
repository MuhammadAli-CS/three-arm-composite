/-
Main paper, Corollary (identical BO runs), at the level of regular conditional distributions:
countable candidate set, a shared measurable acquisition rule, and posteriors that are laws
on `ℝ^C`. Per design and per finite set of query points the two posteriors agree a.s.
(Theorem 1); one null set covers all of them, finite marginals determine the law on `ℝ^C`,
and induction gives identical runs.
-/
import Leanproj.Extensions5
import Mathlib.MeasureTheory.Constructions.Projective

set_option linter.unusedSectionVars false

open MeasureTheory Filter

namespace CompositeExt

section Runs

/-- A finite measure on `ℝ^C` is determined by its finite-dimensional marginals. -/
theorem ext_of_marginals {C : Type*} {ν₁ ν₂ : Measure (C → ℝ)} [IsFiniteMeasure ν₁]
    (h : ∀ J : Finset C, ν₁.map J.restrict = ν₂.map J.restrict) : ν₁ = ν₂ := by
  have h1 : IsProjectiveLimit ν₁ (fun J : Finset C => ν₁.map J.restrict) := fun J => rfl
  have h2 : IsProjectiveLimit ν₂ (fun J : Finset C => ν₁.map J.restrict) := fun J => (h J).symm
  exact h1.unique h2

/-- A BO run: from the initial design `x0`, step `t` appends `a(ξ, data(ξ), post(ξ), u)`. -/
def boRun {C D P U : Type*} (x0 : List C) (a : List C → D → P → U → C) (dat : List C → D)
    (post : List C → P) (u : U) : ℕ → List C
  | 0 => x0
  | t + 1 => boRun x0 a dat post u t ++
      [a (boRun x0 a dat post u t) (dat (boRun x0 a dat post u t))
        (post (boRun x0 a dat post u t)) u]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Countably many designs, posteriors equal a.s. for each ⇒ identical runs a.s. -/
theorem runs_eq_ae {C D P U : Type*} [Countable C] (x0 : List C)
    (a : List C → D → P → U → C) (dat : List C → Ω → D) (postH postF : List C → Ω → P)
    (u : Ω → U) (hpost : ∀ ξ, ∀ᵐ ω ∂μ, postH ξ ω = postF ξ ω) :
    ∀ᵐ ω ∂μ, ∀ t, boRun x0 a (fun ξ => dat ξ ω) (fun ξ => postH ξ ω) (u ω) t =
      boRun x0 a (fun ξ => dat ξ ω) (fun ξ => postF ξ ω) (u ω) t := by
  have hall : ∀ᵐ ω ∂μ, ∀ ξ, postH ξ ω = postF ξ ω := ae_all_iff.2 hpost
  filter_upwards [hall] with ω hω t
  induction t with
  | zero => rfl
  | succ t _ => simp only [boRun, hω]

/-- **Corollary (identical BO runs).** Candidates `C` countable; posteriors are (finite)
laws on `ℝ^C` for each design `ξ`. If for every design and every finite set `J` of query
points the two posterior marginals agree a.s. (Theorem 1 with `T = id`, or under (C)),
then a.s. the two runs evaluate the same points at every step. -/
theorem cor_runs {C D U : Type*} [Countable C] (x0 : List C)
    (a : List C → D → Measure (C → ℝ) → U → C) (dat : List C → Ω → D)
    (postH postF : List C → Ω → Measure (C → ℝ)) (hfin : ∀ ξ ω, IsFiniteMeasure (postH ξ ω))
    (u : Ω → U)
    (hmarg : ∀ ξ (J : Finset C),
      ∀ᵐ ω ∂μ, (postH ξ ω).map J.restrict = (postF ξ ω).map J.restrict) :
    ∀ᵐ ω ∂μ, ∀ t, boRun x0 a (fun ξ => dat ξ ω) (fun ξ => postH ξ ω) (u ω) t =
      boRun x0 a (fun ξ => dat ξ ω) (fun ξ => postF ξ ω) (u ω) t := by
  refine runs_eq_ae x0 a dat postH postF u fun ξ => ?_
  have h := ae_all_iff.2 (hmarg ξ)
  filter_upwards [h] with ω hω
  have := hfin ξ ω
  exact ext_of_marginals hω

end Runs

end CompositeExt

#print axioms CompositeExt.cor_runs
