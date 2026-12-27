# Lean status of note/vector/vector_theory.tex

`Leanproj/Vector1.lean` and `Leanproj/Vector2.lean`: no `sorry`, only the axioms `propext`,
`Classical.choice`, `Quot.sound`.

| Note | Lean | What is checked | What is assumed or left out |
|---|---|---|---|
| Theorem 1, forward | `vector_converse` (deterministic Steps 2-5: `vector_core`; Step 1: `fibre_of_factor`) | If Composite's conditional CDFs are a.e. functions of the scores, then g = phi(a.y), phi strictly monotone, a aligned with every W_i. Follows the printed proof | GP conditioning (formula (1)) and the positive density of H are inputs; coordinates chosen so that the residual is standard Gaussian. The first step "no help means the CDFs factor through F" is the hypothesis `hfact` |
| Theorem 1, backward | - | - | Short hand proof |
| Theorem 2, necessity | `fibre_of_factor` (q = 1) | Equal scores move the prediction by an essential period | As for Theorem 1. The set is per weight matrix. Sufficiency not checked |
| Corollary 2 (plateaus, hard gates) | `plateau` | g is a.e. constant if it has a plateau and h does not help | As for Theorem 1 |
| Corollary 1, Lemma 1 | - | - | Hand proofs |
| Theorems 3 and 4, Propositions 1-3 | - | - | Hand proofs, limits checked numerically |
| Theorem 5(a) | `information_minus_error` (Quantify.lean) | Yes | |
| Theorem 5(b) | `affine_of_additive`, `affine_rule` | If Composite's prediction is a.e. affine in the scores, g is a.e. affine. Follows Steps 2 and 3 | Continuity and integrability of the averaged g are hypotheses; the alignment of a and the converse are by hand |
| Theorem 5(c), Proposition 4 | - | - | Hand proofs, checked numerically |
