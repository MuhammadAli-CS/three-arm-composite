# Follow-up: does ignoring correlation explain the propeller loss?

Chosen **after** seeing the main results, because Composite lost on propellers. Written and committed on 2026-12-28 before this follow-up was run. The original results stay in the tables unchanged.

**Hypothesis.** Composite loses on propellers because it models CT and CP with separate GPs, although their errors are strongly correlated.

**Model.** The intermediates share one kernel (Matern-5/2 plus noise) and have a covariance matrix B between them: Cov(h_i(x), h_j(x')) = B_ij k(x, x'). B and the kernel are fitted by maximum likelihood, alternating three times. B is shrunk toward the identity with the weight of k observations (k = number of intermediates), because early on there are fewer designs than entries in B.

This model changes two things: one kernel for all intermediates, and correlation. So a second model with the shared kernel and no correlation is run as well. The effect of correlation is *correlated minus shared*.

**Runs.** The same 50 trials as before: same starting designs, normals, budget and metric (nAUC), so all differences are paired with the stored runs. Problems: `propeller`, `propeller_peak`, and also `agnp` and `perovskite`, so the change is not tried only where Composite lost. Methods: Composite with each model, refitted and with fixed hyperparameters, and BlackBox-Induced with the correlated model.

**Decision rule**, on the fixed-hyperparameter runs, where the loss was largest:

- **Supported** if on both propeller problems (a) correlated minus shared is above zero by more than 2 standard errors, and (b) observing h under the correlated model (Composite minus BlackBox-Induced) is not below zero by more than 2 standard errors.
- **Ruled out as the main cause** if on `propeller` correlated minus shared is not above zero by more than 2 standard errors. If the shared kernel alone removes the loss, the cause is the separate kernels, not the missing correlation.
- **Partly supported** otherwise.

Separately, for practice: refitted correlated Composite minus the original BlackBox-GP, on all four problems. Leave-one-out errors of the predicted score are reported for all models.
