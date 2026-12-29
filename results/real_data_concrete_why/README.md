# Why Composite does badly on concrete: what the tests say

Numbers: `tables.md`. Tests and rules, fixed before running: `../../real_data/PROTOCOL_CONCRETE.md`. This is a follow-up chosen after seeing the loss; the results in `../real_data/gated.md` stay the main ones.

**No single cause is established, and bad luck with this one pool cannot be ruled out.**

| Explanation | Result on `concrete` | By the rule |
|---|---|---|
| Slow search for the first pass | Copying BlackBox-GP until the first pass recovers 0.053 ± 0.023 of the 0.081 | Not established (2.3 standard errors), not ruled out |
| Composite chases strong mixes that fail | Choosing by the chance of passing: +0.000 ± 0.018 refitted, -0.028 ± 0.013 fixed | Not supported |
| Poor refitting of one GP | Slump GP fixed: +0.050 ± 0.018. Strength GP fixed: -0.015 ± 0.018 | Not established for either; slump falls just short (2.8 standard errors) |
| The slump GP is the wrong model | On 60 made-up pools where the model is right, knowing g is still -0.037 ± 0.014 | Not needed to explain the fixed-settings loss |
| Bad luck with this pool | On those pools refitted Composite wins by +0.073 ± 0.017 on average, but about 9% would show a loss as large as the real one | Cannot be ruled out (limit was 5%) |

- Even when both make the same choices up to the first pass, Composite ends -0.028 ± 0.008 behind BlackBox-GP, so the first pass is not the whole loss.
- Slump is hard to predict here. With all other mixes known, the GP's chance of passing is no better than always saying 10% (Brier score 0.094 against 0.088).
- **The fix failed.** The lengthscale prior gives -0.035 ± 0.017 on `concrete` and changes nothing on `agnw`. None of the variants moves `agnw` by more than 0.002.
- **"Knowing g hurts" is not established**, on the real pool (2.3 standard errors) or the made-up ones (2.6). It also compares against a BlackBox-GP whose settings were fitted once to every score in the pool, which no user could do.
- The made-up pools come from GPs fitted to concrete, so the 9% depends on that fit. It is 5 of 60 pools by direct count.
