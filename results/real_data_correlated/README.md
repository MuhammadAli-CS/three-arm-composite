# Follow-up: does ignoring correlation explain the propeller loss?

Chosen after seeing the main results. The rule was committed before the run: `../../real_data/PROTOCOL_CORRELATED.md`. Numbers: `tables.md`.

**By the rule, no: missing correlation is ruled out as the main cause.**

- **`propeller`, fixed hyperparameters:** modeling the correlation changes Composite by -0.002 ± 0.011, and sharing the kernel by -0.000 ± 0.016. The gap to BlackBox-Induced shrinks from -0.122 to -0.021 only because BlackBox-Induced gets worse under the new model (0.906 to 0.803). Composite stays at 0.78. The cause of its poor result is still unknown.
- **`propeller_peak`:** correlation does help Composite, by +0.055 ± 0.017 with fixed hyperparameters. The leave-one-out error of the score falls from 0.69 to 0.24, the same as BlackBox-GP's. The refitted loss to BlackBox-GP shrinks from -0.042 ± 0.014 to -0.012 ± 0.012.
- **As a user would run it (refitted):** correlated Composite beats BlackBox-GP on `propeller` (+0.032 ± 0.010) and ties or nearly ties elsewhere (+0.012 ± 0.007 on `agnp`, -0.012 ± 0.012, +0.025 ± 0.019). The simpler shared kernel does better on `agnp` (+0.027 ± 0.006) and worse on `propeller_peak` (-0.047 ± 0.013). These models were tried after seeing the loss, with several comparisons and no correction, so treat the gains as leads and not as results.
