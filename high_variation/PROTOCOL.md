# Protocol (written before the grid ran)

**Question.** When the score changes quickly across designs, does seeing h help, and does it
matter whether the variation comes from h (short lengthscale) or from g (many ripples)?

**Problems.** 400 Sobol designs in the unit square, h ~ GP(0, 1), Matern-5/2, lengthscale L.
- Ripple: f = exp(-(h-1.5)^2/2) cos(w (h-1.5)), w = 0, 2, 4, 8. w = 0 is plain target matching.
  The best possible h is 1.5 for every w. Same h draws for every w.
- Pass/fail: f = Phi(h1) if h2 <= c, else 0; h1, h2 independent; 30% pass on average. Draws where
  fewer than 1% of designs pass are redrawn.

**Variation in h.** L = 0.05, 0.1, 0.2, 0.4, 0.8, 1.6, and the no-covariance control (independent h).

**Methods.** Composite and BlackBox-Induced share the true prior; BlackBox-GP is fitted to f; random.
Expected improvement, 5 shared random starts, 25 more evaluations, no noise. 100 draws per cell.

**Outcomes.** Regret r_t = (best in pool - best found) / (best in pool - pool mean).
Primary: r_t averaged over the 25 evaluations after the starts. Secondary: r at the end.
Contrasts, paired by draw: seeing h = Induced - Composite; knowing g = GP - Induced.
Prediction: mean over the pool of (Composite mean - Induced mean)^2 / Var f after 10 random points,
which in expectation equals the fall in squared error from seeing h.

**Expected from the theory.** No gain with no covariance; a rise and fall in L; with larger w the
peak moves to larger L, because high-order Hermite terms of g decay as rho^n.
**Must hold.** With no covariance, no method beats random beyond chance.
