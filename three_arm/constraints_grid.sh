#!/usr/bin/env bash
# Full multiple-constraint grid: 16 problems x 4 draws x 5 designs.
# Resumable: re-running skips (problem, draw) pairs already saved.
set -e
OUT=${OUT:-results/constraints}
JOBS=${JOBS:-4}
HARD1="feas_I1_r1_full feas_I2_r1_full feas_I2_r1_sub feas_I3_r1_full feas_I3_r1_sub"
HARD02="feas_I1_r0.2_full feas_I2_r0.2_full feas_I2_r0.2_sub feas_I3_r0.2_full feas_I3_r0.2_sub"
SOFT="soft_I1_r1_full_t0.1 soft_I1_r1_full_t0.3 soft_I1_r1_full_t1 soft_I3_r1_sub_t0.1 soft_I3_r1_sub_t0.3 soft_I3_r1_sub_t1"
python three_arm/run_constraints.py --maps $HARD1 $SOFT --draws 0 1 2 3 --seeds 5 --budget 40 --jobs $JOBS --skip-existing --out $OUT
python three_arm/run_constraints.py --maps $HARD02 --draws 0 1 2 3 --seeds 5 --budget 60 --jobs $JOBS --skip-existing --out $OUT
