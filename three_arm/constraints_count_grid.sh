#!/usr/bin/env bash
# Redesigned constraint-count and subset grids (2026-12-09).  Resumable: re-running
# skips (problem, draw) pairs already saved.  Known-prior arms need --kernel rbf.
#
# (a) number of constraints I x per-constraint pass rate p, every h_i on all of x.
#     Holding p fixed makes the problem rarer as I grows (joint rate ~ p^I); the
#     2-D grid lets the analysis separate I from the joint feasible fraction.
# (b) sub vs full with each constraint's difficulty matched: "sub" puts h_i on its
#     own block of b = d/I inputs, "rot" on a random b-dim subspace (same per-
#     constraint difficulty, overlapping and not axis-aligned), "full" on all of x.
#     All three use the same per-constraint pass rate p.
set -e
JOBS=${JOBS:-4}
COMMON="--draws 0 1 2 3 --seeds 5 --budget 60 --kernel rbf --jobs $JOBS --skip-existing"
GRID_A="feas_I1_p40_full feas_I1_p20_full feas_I1_p10_full
        feas_I2_p40_full feas_I2_p20_full feas_I2_p10_full
        feas_I3_p40_full feas_I3_p20_full feas_I3_p10_full
        feas_I4_p40_full feas_I4_p20_full"
GRID_B="feas_I2_p10_sub feas_I2_p10_rot feas_I2_p4.5_sub feas_I2_p4.5_rot feas_I2_p4.5_full
        feas_I3_p20_sub feas_I3_p20_rot feas_I3_p10_sub feas_I3_p10_rot"
case "${1:-all}" in
  a)   python three_arm/run_constraints.py --maps $GRID_A $COMMON --out results/constraints_count ;;
  b)   python three_arm/run_constraints.py --maps $GRID_B $COMMON --out results/constraints_subset ;;
  all) python three_arm/run_constraints.py --maps $GRID_A $COMMON --out results/constraints_count
       python three_arm/run_constraints.py --maps $GRID_B $COMMON --out results/constraints_subset ;;
esac

# (c) kernel check for (b): the earlier, mixed sub-vs-full grid used Matern draws.
#     Same matched cells with Matern draws and the arms that need no known prior.
#     (Rot draws with no feasible reference point are skipped; extra draws 4, 5 fill in.)
if [ "${1:-}" = "c" ]; then
  python three_arm/run_constraints.py --maps feas_I2_p10_sub feas_I2_p10_full feas_I2_p4.5_sub feas_I2_p4.5_full \
      feas_I3_p20_sub feas_I3_p20_full feas_I3_p10_sub feas_I3_p10_full \
      --arms random direct composite_mle --draws 0 1 2 3 --seeds 5 --budget 60 --kernel matern \
      --jobs $JOBS --skip-existing --out results/constraints_subset_matern
fi
