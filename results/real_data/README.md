# Real-data results

Numbers: `tables.md`. Curves: `curves.png`. Why: `diagnostics.md`. Settings: `../../real_data/PROTOCOL.md`.

On the primary metric, Composite as a user would run it does not beat BlackBox-GP on any of the three primary problems.

- **Nanoparticles:** same nAUC (-0.000 ± 0.009). Composite finds the best of the 164 designs within 35 experiments in 94% of trials, against 72% (secondary metric). With good fixed hyperparameters, observing h helps slightly (+0.018 ± 0.003). Both beat random.
- **Solar cells:** no method clearly beats random search. The inputs predict efficiency poorly (leave-one-out error 0.78 to 0.83 of its standard deviation), so this problem can't separate the methods.
- **Propellers:** same nAUC with refitted models. With fixed hyperparameters, observing h hurts (-0.122 ± 0.015). For peak efficiency, Composite loses to BlackBox-GP in both versions (-0.042 ± 0.014 refitted). Errors in CT and CP are strongly correlated (0.89 and 0.92) and separate GPs ignore this. A follow-up tested whether that is the cause: it is not at one flight condition, and it is part of it for peak efficiency. See `../real_data_correlated/`.
- **Log control, shared kernel:** observing h gives +0.002 ± 0.001, close to the zero that theory predicts. The remainder is consistent with sampling error in BlackBox-Induced.
- **One replicate per design:** nanoparticles gain +0.008 ± 0.009. Solar cells gain +0.058 ± 0.022, but Composite is still no better than random.

Errors cover the starting designs only. Eight problems with several comparisons each were tested without a multiplicity correction.

# Pass/fail problems (added 2026-12-29)

Numbers: `gated.md`, `gated_curves.png`. Rule and dataset choice: `../../real_data/PROTOCOL_GATED.md`. This was a deliberate search for a case where Composite helps, made after the results above. Report it with them.

- **`agnw` (main): both claims in the protocol are met.** Seeing h adds +0.012 ± 0.002 nAUC, and refitted Composite beats BlackBox-GP by +0.024 ± 0.003 and random search by +0.020 ± 0.003. It finds the best of 95 designs in 96% of trials, against 47%. The nAUC gains look small because a failing design scores 0 and any passing design already scores at least 0.59 on this scale. Knowing g is worth more than seeing h (+0.021 against +0.012).
- **`concrete` (second): neither claim is met, and refitted Composite loses** to BlackBox-GP by -0.081 ± 0.020. Seeing h adds +0.014 ± 0.018. With good fixed hyperparameters Composite finds the best mix in 96% of trials, against 44% refitted, and refitting accounts for -0.063 ± 0.015 of the -0.081. Later tests did not establish a cause: `../real_data_concrete_why/README.md`.
- **Limits.** BlackBox-GP does no better than random on `agnw`, so one that models pass/fail separately was added afterwards (below). The pool is small, has no replicates and may contain copied rows. Turning the authors' two targets into this score was our step.

**Which rows compare what.** In `gated.md`, "seeing h" and "knowing g" use fixed hyperparameters, and "total, refitted" uses refitted ones, so they do not sum. The fixed total is +0.033 ± 0.003 on `agnw` and -0.020 ± 0.012 on `concrete`, which do equal the sums. `../real_data_passvalue/tables.md` gives both and the step between them. "Fixed" means fitted once on the whole pool, which no user could do.

**Baseline that models pass/fail separately (added after seeing the results above; `../../real_data/PROTOCOL_PASSVALUE.md`).** On `agnw`, Composite still wins by +0.018 ± 0.003, so the claim stands by the rule. But that baseline does not beat random either (+0.002 ± 0.004), so no score-only method that refits is strong there. On `concrete`, Composite loses to it by -0.079 ± 0.021.
