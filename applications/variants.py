"""Added benchmark variants, built on the original simulators without changing them.

    irrigation / water-cost      M2  harvest minus the cost of applied water, so the
                                     optimum sits on the dry-side moisture limit
                                     (the default hits the 4.2 kg/m^2 ceiling in 42%
                                     of designs and both methods saturate)
    warehouse_dispatch / staffing    throughput value minus labour cost.  Not used:
                                     throughput is arrival-limited, so no wage or delay
                                     limit made value and the delay check compete
                                     (Spearman stays >= 0); see diagnostics.py
    injection_molding / yield     M3 expected accepted parts per hour: each inspection
                                     passes with a logistic probability in its margin,
                                     g = rate * prod_i sigmoid(margin_i / s_i)
    barrier_coating / target      M1 inverse problem: hit a 20 um dry film with 0.03
                                     kg/kg residual water, g = -||(h - h*) / scale||^2

Every factory has the run_benchmark signature problem(variant, seed).
"""

import numpy as np
from scipy.special import expit

from single_objective_bo import Benchmark, physical_inputs
import benchmark_barrier_coating as coating
import benchmark_injection_molding as molding
import benchmark_irrigation as irrigation
import benchmark_warehouse_dispatch as warehouse


# ---------------------------------------------------------------- irrigation
WATER_PRICE = 0.012  # kg/m^2 of harvest-equivalent value per mm of applied water


def _irrigation_responses(x):
    dose, interval = physical_inputs(x, irrigation.BOUNDS)[:2]
    applied = dose * np.ceil(irrigation.DAYS / np.rint(interval))
    return np.column_stack((irrigation.responses(x), applied))


def _irrigation_score(h):
    harvest, smin, dmin, smax, dmax, runoff, applied = np.moveaxis(h, -1, 0)
    passes = (smin >= 0.21) & (dmin >= 0.216) & (smax <= 0.36) & (dmax <= 0.36) & (runoff <= 2)
    return np.where(passes, np.maximum(harvest - WATER_PRICE * applied, 1e-3), 0.0)


def irrigation_water_cost(variant, seed):
    base = irrigation.problem("default", seed)
    return Benchmark(
        "Greenhouse lettuce irrigation with water cost", "irrigation",
        base.input_names, (*base.response_names, "applied_water"),
        _irrigation_responses, _irrigation_score, "Released harvest less water cost (kg/m^2)",
        gated=True, input_bounds=base.input_bounds, input_units=base.input_units,
        response_units=(*base.response_units, "mm"), discrete_inputs=base.discrete_inputs,
    )


# ----------------------------------------------------------------- warehouse
ORDER_VALUE, PICKER_WAGE, PACKER_WAGE, DELAY_LIMIT = 6.0, 30.0, 28.0, 15.0


def _warehouse_responses(x):
    pickers, _, _, packers, _ = physical_inputs(x, warehouse.BOUNDS)
    labour = PICKER_WAGE * np.rint(pickers) + PACKER_WAGE * np.rint(packers)
    return np.column_stack((warehouse.responses(x), labour))


def _warehouse_score(h):
    delays = h[..., 1:-1]
    stress = np.partition(delays, warehouse.PERCENTILE_INDEX, axis=-1)[..., warehouse.PERCENTILE_INDEX]
    margin = ORDER_VALUE * h[..., 0] - h[..., -1]
    return np.where(stress <= DELAY_LIMIT, np.maximum(margin, 1e-3), 0.0)


def warehouse_staffing(variant, seed):
    base = warehouse.problem("default", seed)
    return Benchmark(
        "Warehouse dispatch with labour cost", "warehouse_dispatch",
        base.input_names, (*base.response_names, "labour_cost"),
        _warehouse_responses, _warehouse_score, "Order value less labour within delay limit (USD/h)",
        gated=True, input_bounds=base.input_bounds, input_units=base.input_units,
        response_units=(*base.response_units, "USD/h"), discrete_inputs=base.discrete_inputs,
    )


# ------------------------------------------------------------------- molding
def _molding_yield(h):
    rate, temp, fill, force, bow = np.moveaxis(h, -1, 0)
    p = (expit((95 - temp) / 3.0) * expit((fill - 0.99) / 0.004)
         * expit((440 - force) / 15.0) * expit((0.55 - bow) / 0.03))
    return rate * p


def molding_yield(variant, seed):
    base = molding.problem("default", seed)
    return Benchmark(
        "Injection molding, expected accepted parts", "injection_molding",
        base.input_names, base.response_names, base.responses, _molding_yield,
        "Expected accepted parts per hour", gated=False,
        input_bounds=base.input_bounds, input_units=base.input_units,
        response_units=base.response_units,
    )


# ------------------------------------------------------------------- coating
TARGET = {"dry_film_thickness": (20.0, 1.0), "residual_water": (0.03, 0.005)}


def _coating_target(h):
    _, thickness, _, residual = np.moveaxis(h, -1, 0)
    (t0, ts), (r0, rs) = TARGET.values()
    return -(((thickness - t0) / ts) ** 2 + ((residual - r0) / rs) ** 2)


def coating_target(variant, seed):
    base = coating.problem("default", seed)
    return Benchmark(
        "Slot-die coating, hit film and moisture targets", "barrier_coating",
        base.input_names, base.response_names, base.responses, _coating_target,
        "Negative squared distance to target", gated=False,
        input_bounds=base.input_bounds, input_units=base.input_units,
        response_units=base.response_units,
    )


# --------------------------------------------------- multi-branch cooling (M4)
# Ungated minimax: k chips share one fan through a damper per branch, and the
# score is the negative peak junction temperature, g(h) = -max_i T_i.  The
# 3-branch ungated electronics_cooling has a fixed third branch and one split,
# so one junction binds over most of the box; here every branch has its own
# damper, so the minimiser equalises temperatures and the binding junction
# switches often across the design space (aggregation, M4, as in the
# aggmax_k*_s* synthetic family).  d = k + 2: k dampers, duct gap, recirculation.
# Variant 'k3-dominant' triples chip 1's heat and halves the others, so chip 1
# binds almost everywhere: the benchmark analogue of a large lead s.
_CHIP_W = (62.0, 55.0, 48.0, 42.0, 36.0, 30.0)


def _cooling_k_responses(x, k, dominant=False):
    x = np.asarray(x)
    damper = 0.25 + 0.75 * (x[:, :k] + 1) / 2                   # opening in [0.25, 1]
    gap, recirc = physical_inputs(x[:, k:], ((0.010, 0.026), (0.02, 0.22)))
    power = np.asarray(_CHIP_W[:k]) * 4.5 / k                    # comparable total heat across k
    if dominant:                                                 # control: chip 1 binds almost everywhere
        power = power * np.r_[3.0, np.full(k - 1, 0.5)]
    air = 0.052 * 0.8 / (1 + 0.45 * (0.014 / gap - 1) ** 2)
    share = damper / damper.sum(1, keepdims=True)
    flow = ((1 - recirc) * air)[:, None] * share
    inlet = 25 + recirc * power.sum() / (1200 * air)
    resist = 0.48 * (0.017 * 3 / k / flow) ** 0.66
    return inlet[:, None] + power * (0.14 + resist)


def cooling_branches(variant, seed):
    k, dominant = int(variant[1:].split("-")[0]), variant.endswith("-dominant")
    return Benchmark(
        f"Electronics cooling, {k} dampered branches" + (", one dominant chip" if dominant else ""),
        "electronics_cooling",
        (*[f"damper_{i + 1}" for i in range(k)], "duct_gap", "recirculation"),
        tuple(f"branch_{i + 1}_junction" for i in range(k)),
        lambda x: _cooling_k_responses(x, k, dominant), lambda h: -h.max(axis=-1),
        "Negative peak temperature (deg C)",
        input_bounds=((-1, 1),) * k + ((0.010, 0.026), (0.02, 0.22)),
        input_units=("fraction",) * k + ("m", "fraction"), response_units=("deg C",) * k,
    )
