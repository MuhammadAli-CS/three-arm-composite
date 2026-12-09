#!/usr/bin/env bash
# Controlled binding experiment: same h_0 draw and pass rate, unconstrained
# optimum inside (in) or outside (out) the feasible set.  RBF draws so the
# known-prior arms (composite = Composite, latent = BlackBox-Induced) are exact.
# Resumable: re-running skips (problem, draw) pairs already saved.
set -e
OUT=${OUT:-results/constraints_bind}
JOBS=${JOBS:-4}
RHOS=${RHOS:-"20 5"}
for r in $RHOS; do
  python three_arm/run_constraints.py --maps bind_I1_r${r}_in bind_I1_r${r}_out \
    --draws 0 1 2 3 4 5 6 7 --seeds 4 --budget 40 --kernel rbf \
    --arms random direct composite_mle composite latent \
    --jobs $JOBS --skip-existing --out $OUT
done
