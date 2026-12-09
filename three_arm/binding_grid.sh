#!/usr/bin/env bash
# Controlled binding experiment: same h_0 draw and pass rate, with the unconstrained
# optimum outside the feasible set (out), inside but near the boundary (in), or
# inside with the most slack one constraint allows at this pass rate (slack).
# At 50% pass the slack draw can keep the whole top 1% feasible.
# RBF draws so the known-prior arms (composite = Composite, latent =
# BlackBox-Induced) are exact.  Resumable: re-running skips finished pairs.
set -e
OUT=${OUT:-results/constraints_bind}
JOBS=${JOBS:-4}
run() {  # run <maps...>
  python three_arm/run_constraints.py --maps "$@" \
    --draws 0 1 2 3 4 5 6 7 --seeds 4 --budget 40 --kernel rbf \
    --arms random direct composite_mle composite latent \
    --jobs $JOBS --skip-existing --out $OUT
}
run bind_I1_r20_in bind_I1_r20_out
run bind_I1_r20_slack
run bind_I1_r50_slack bind_I1_r50_out
