#!/usr/bin/env bash
# Null control for the channel split (Composite - Induced) on the binding grid.
# bind_I1_r20_never keeps the h_0 draws, initial designs, budget, RBF prior and
# latent-arm (MCMC) settings of the binding experiment, but the gate never
# fails, so Composite and BlackBox-Induced hold the same information about f and
# the true Composite - Induced gap is 0.  Also reruns the binding conditions'
# composite/latent arms with per-run diagnostics (design clustering, ESS
# acceptance) and a heavier sampler, to see whether the latent arm's error is
# the same across conditions.  Resumable: re-running skips finished pairs.
set -e
export OMP_NUM_THREADS=1
JOBS=${JOBS:-4}
B="python three_arm/run_constraints.py --draws 0 1 2 3 4 5 6 7 --budget 40 --kernel rbf --jobs $JOBS --skip-existing"
# 1. null, same sampler as the binding grid, 12 designs per draw
$B --maps bind_I1_r20_never --seeds 12 --arms composite latent --out results/null_control
# 2. binding conditions again, with diagnostics (should reproduce the stored traces)
$B --maps bind_I1_r20_out bind_I1_r20_slack bind_I1_r20_in bind_I1_r50_out bind_I1_r50_slack \
   --seeds 4 --arms composite latent --out results/constraints_bind_diag
# 3. heavier sampler on the binding conditions, then on the null
$B --maps bind_I1_r20_out bind_I1_r20_slack \
   --seeds 4 --arms latent_heavy --out results/constraints_bind_heavy
$B --maps bind_I1_r50_out bind_I1_r50_slack \
   --seeds 4 --arms latent_heavy --out results/constraints_bind_heavy
$B --maps bind_I1_r20_never --seeds 4 --arms latent_heavy --out results/null_control_heavy
# 4. fitted arms on the null (both model f = h_0 by an MLE GP: should agree)
$B --maps bind_I1_r20_never --seeds 4 --arms direct composite_mle_crn --out results/null_control_mle
