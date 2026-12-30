# Protocol for the noise rerun (written before it ran)

**Question.** Does the gain from seeing h survive measurement noise?

**Where the noise enters.** On h, before g: the lab measures z = h + tau e, and the score recorded is
g(z). Composite sees z, BlackBox-Induced sees only g(z). So Induced's data are a function of
Composite's, both face the same noise, and their difference is still only the value of seeing h.
Separate noise on f would not be a fair test: Composite, seeing a clean h, would escape the noise.
For pass/fail both responses are noisy, and pass or fail is decided from the measured one.

**Goal.** Find the design with the best true score g(h). After each evaluation a method names the
evaluated design with the highest posterior mean of g(h) (random: highest recorded score). Regret is
that design's true regret, on the same scale as before. Improvement is measured from that highest
posterior mean, for all model-based methods, and designs may be measured again.

**Settings.** Target, ripple rate 8, pass/fail; L = 0.2 and 0.4; tau = 0.05, 0.1, 0.2, 0.4 (h has
sd 1; one ripple spans 0.79). Same functions and starts, 100 draws, noise shared between methods.
Composite and Induced learn the prior from the 63 candidates of the learned-prior rerun and are told
tau. BlackBox-GP fits its own noise level. tau = 0 is the earlier learned-prior run.

**Primary outcome.** Induced - Composite in average regret, Holm over the 24 settings. Reported
whichever way it comes out.
