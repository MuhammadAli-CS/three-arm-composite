# Real-data results

Numbers: `tables.md`. Curves: `curves.png`. Why: `diagnostics.md`. Settings: `../../real_data/PROTOCOL.md`.

On the primary metric, Composite as a user would run it does not beat BlackBox-GP on any of the three primary problems.

- **Nanoparticles:** same nAUC (-0.000 ± 0.009). Composite finds the best of the 164 designs within 35 experiments in 94% of trials, against 72% (secondary metric). With good fixed hyperparameters, observing h helps slightly (+0.018 ± 0.003). Both beat random.
- **Solar cells:** no method clearly beats random search. The inputs predict efficiency poorly (leave-one-out error 0.78 to 0.83 of its standard deviation), so this problem can't separate the methods.
- **Propellers:** same nAUC with refitted models. With fixed hyperparameters, observing h hurts (-0.122 ± 0.015). For peak efficiency, Composite loses to BlackBox-GP in both versions (-0.042 ± 0.014 refitted). Errors in CT and CP are strongly correlated (0.89 and 0.92) and separate GPs ignore this. A follow-up tested whether that is the cause: it is not at one flight condition, and it is part of it for peak efficiency. See `../real_data_correlated/`.
- **Log control, shared kernel:** observing h gives +0.002 ± 0.001, close to the zero that theory predicts. The remainder is consistent with sampling error in BlackBox-Induced.
- **One replicate per design:** nanoparticles gain +0.008 ± 0.009. Solar cells gain +0.058 ± 0.022, but Composite is still no better than random.

Errors cover the starting designs only. Eight problems with several comparisons each were tested without a multiplicity correction.
