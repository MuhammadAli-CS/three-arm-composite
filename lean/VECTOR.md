# Lean status of note/vector/vector_theory.tex

`Leanproj/Vector1.lean` to `Leanproj/Vector10.lean`: no `sorry`, only the axioms `propext`,
`Classical.choice`, `Quot.sound`. `Vector9.lean` uses `Hermite1`-`Hermite3`.

Taken as given throughout: the GP conditioning formula (1), i.e. given the data `H`,
`h(x) = c + sum W_i H_i + residual` with a normal residual that does not depend on `H`.

| Note | Lean | What is checked | What is assumed or left out |
|---|---|---|---|
| Theorem 1, both directions | `vector_iff` (`vector_converse`, `factor_of_noHelp`, `noHelp_of_aligned`) | "The posterior given `H` equals the posterior given `F`" if and only if g = phi(a.y), phi strictly monotone, a aligned with every W_i | Coordinates chosen so that the residual is standard normal. The backward direction holds for any laws |
| Theorem 2, necessity | `fibre_of_factor` (q = 1) | Equal scores move the prediction by an essential period | The set is per weight matrix. Sufficiency not checked |
| Corollary 2 (plateaus, hard gates) | `plateau` | g is a.e. constant if it has a plateau and h does not help | Starts from conditional CDFs that are functions of the scores |
| Theorem 4 (gates near the data) | `gate_near_data_gaussian` (`flip_limit`, `condVar_two_draws`, `condVar_finite`, `gate_near_data`) | Any number of observations and measurements, any nondegenerate normal data: the limit of gain/distance, its positivity, and the 29% bound | The convergence of the prediction and of the residual, divided by the distance, is an input (it follows from the smoothness of the covariance). Lemma 2 is used in the form `flip_limit`, with one density and two perturbed copies |
| Theorem 5(a) | `information_minus_error` (Quantify.lean) | Yes | |
| Theorem 5(b) | `std_strict`, `std_converse`, `advantage_eq` | If some `alpha + sum beta_i F_i` is as good as Composite in squared error, then g is a.e. affine and a is aligned; conversely Composite's prediction then has this form | Only finite second moments. Not checked: that the advantage is bounded away from zero over all such predictors |
| Theorem 5(c) | `hermite_gap` | The exact advantage over the best `alpha + beta F_1`, from the Hermite coefficients | Standardized coordinates |
| Proposition 4 (EI) | `more_information_hurts` | There are kappa < 1 and s > 0 such that every EI run that sees h ends strictly worse in expectation than every EI run that sees the scores, and both kinds of run exist | The example is written in terms of two independent standard normals. The values 0.854 and 0.781 are numerical |
| Corollary 1, Lemma 1 | - | - | Hand proofs |
| Theorem 3, Propositions 1-3 | - | - | Hand proofs, limits checked numerically |
