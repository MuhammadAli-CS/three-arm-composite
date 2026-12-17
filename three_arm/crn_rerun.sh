#!/usr/bin/env bash
# Rerun the fitted-Composite arm with common random numbers (composite_mle_crn)
# on every constraint grid the paper cites.  Each grid's other arms are reused
# from its original folder; the new arm goes to <folder>_crn.  Resumable.
set -e
JOBS=${JOBS:-4}
A="--arms composite_mle_crn --jobs $JOBS --skip-existing"
B="python three_arm/run_constraints.py"
# 1. controlled binding experiment (RBF, 4 designs, budget 40)
$B --maps bind_I1_r20_slack bind_I1_r20_in bind_I1_r20_out bind_I1_r50_slack bind_I1_r50_out \
   --draws 0 1 2 3 4 5 6 7 --seeds 4 --budget 40 --kernel rbf $A --out results/constraints_bind_crn
# 2. competing objective at 20% feasible (budget 40)
$B --maps obj_I1_r20_full_c0 obj_I1_r20_full_c0.5 obj_I1_r20_full_c0.8 obj_I3_r20_full_c0 obj_I3_r20_full_c0.5 obj_I3_r20_full_c0.8 \
   --draws 0 1 2 3 --seeds 5 --budget 40 $A --out results/constraints_obj20_crn
# 3. competing objective at 1% feasible (budget 60, as results/constraints_obj)
$B --maps obj_I1_r1_full_c0 obj_I1_r1_full_c0.5 obj_I1_r1_full_c0.8 obj_I3_r1_full_c0 obj_I3_r1_full_c0.5 obj_I3_r1_full_c0.8 \
   --draws 0 1 2 3 --seeds 5 --budget 60 $A --out results/constraints_obj_crn
# 4. hard-gate grid (as three_arm/constraints_grid.sh; budget 40 at 1%, 60 at 0.2%)
$B --maps feas_I1_r1_full feas_I2_r1_full feas_I2_r1_sub feas_I3_r1_full feas_I3_r1_sub \
   --draws 0 1 2 3 --seeds 5 --budget 40 $A --out results/constraints_crn
$B --maps feas_I1_r0.2_full feas_I2_r0.2_full feas_I2_r0.2_sub feas_I3_r0.2_full feas_I3_r0.2_sub \
   --draws 0 1 2 3 --seeds 5 --budget 60 $A --out results/constraints_crn
