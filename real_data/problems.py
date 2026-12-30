"""Pools of tested designs from real experiments.  See PROTOCOL.md.

No raw data is stored in this repository.  Put the files under $REAL_DATA_DIR
(default ~/real_data); README.md says where each comes from.
"""

from __future__ import annotations

import glob
import os
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

import numpy as np
import pandas as pd

ROOT = Path(os.environ.get("REAL_DATA_DIR", Path.home() / "real_data"))
J_FIXED, J_PEAK = np.array([0.5]), np.array([0.3, 0.4, 0.5, 0.6, 0.7])


@dataclass
class Pool:
    name: str
    x: np.ndarray                    # (N, d), scaled to [-1, 1]
    reps: list                       # reps[i]: (r_i, k) replicate intermediates of design i
    score: Callable                  # g, on arrays (..., k)
    shared: bool = False             # one kernel for all intermediates
    noisy: bool = False              # observe one replicate instead of the average
    rule: object = None              # exact_induced row rule, for BlackBox-Induced with exact scores

    def __post_init__(self):
        self.h = np.array([r.mean(0) for r in self.reps])
        self.y = self.score(self.h)

    def draw(self, rng):
        """What this trial would observe at each design: (h, y)."""
        if not self.noisy:
            return self.h, self.y
        h = np.array([r[rng.integers(len(r))] for r in self.reps])
        return h, self.score(h)


def _scale(x):
    lo, hi = x.min(0), x.max(0)
    return 2 * (x - lo) / (hi - lo) - 1


# --------------------------------------------------------------- nanoparticles
def spectrum_score(s, target):
    """Published score: cosine similarity of min-max scaled spectra times an amplitude factor."""
    lo, top = s.min(-1, keepdims=True), s.max(-1)
    n = (s - lo) / np.maximum(top[..., None] - lo, 1e-9)
    t = (target - target.min()) / np.ptp(target)
    cos = n @ t / np.maximum(np.linalg.norm(n, axis=-1), 1e-9) / np.linalg.norm(t)
    return cos * np.where(top > 1.2, 0.0, np.clip(top / 0.7, 0.0, 1.0))


def agnp(noisy=False, components=5, step=5):
    book = pd.read_excel(ROOT / "agnp" / "experimental_data.xlsx", sheet_name=None)
    spectra = book["spectra"].iloc[:, 1:].to_numpy(float).T[:, ::step]
    wave = np.arange(380, 801)[::step]
    target = np.interp(wave, book["target"].iloc[:, 0], book["target"].iloc[:, 2])
    settings = book["input"].iloc[:, 3:8].to_numpy(float)
    x, group = np.unique(settings, axis=0, return_inverse=True)
    group = group.ravel()
    means = np.array([spectra[group == i].mean(0) for i in range(len(x))])
    mu = means.mean(0)
    basis = np.linalg.svd(means - mu, full_matrices=False)[2][:components]
    pcs = (spectra - mu) @ basis.T
    return Pool("agnp_noisy" if noisy else "agnp", _scale(x), [pcs[group == i] for i in range(len(x))],
                lambda h: spectrum_score(mu + h @ basis, target), noisy=noisy)


# ----------------------------------------------------------------- solar cells
X_PV = ["Temp [degC]", "speed [mm/s]", "sprayFL [uL/min]", "plamsaH [cm]", "gasFL [L/min]", "plasmaDC [%]"]
H_PV = ["Jsc [mA/cm2]", "Voc [V]", "FF [-]"]


def _devices():
    book = pd.ExcelFile(ROOT / "perovskite" / "ML Perov Data Stanford.xlsx")
    d = pd.concat([book.parse(s).rename(columns=str.strip) for s in book.sheet_names if s.endswith("device")])
    d = d[X_PV + H_PV].apply(pd.to_numeric, errors="coerce").dropna()
    x, group = np.unique(d[X_PV].to_numpy(float), axis=0, return_inverse=True)
    h = d[H_PV].to_numpy(float)
    return _scale(x), [h[group.ravel() == i] for i in range(len(x))]


def perovskite(noisy=False):
    x, reps = _devices()
    return Pool("perovskite_noisy" if noisy else "perovskite", x, reps, lambda h: h.prod(-1), noisy=noisy)


def perovskite_log(shared):
    x, reps = _devices()
    logs = [np.log(r.mean(0, keepdims=True)) for r in reps]      # same ranking of designs as `perovskite`
    return Pool("perovskite_log_shared" if shared else "perovskite_log", x, logs, lambda h: h.sum(-1), shared=shared)


# ------------------------------------------------------------------ propellers
def efficiency(h, J):
    k = len(J)
    return np.clip(J * h[..., :k] / np.maximum(h[..., k:], 0.005), -1.0, 1.0).max(-1)


def _table(path, names):
    d = pd.read_csv(path, sep=r"\s+", names=names, skiprows=1, usecols=range(len(names)), on_bad_lines="skip")
    return d.apply(pd.to_numeric, errors="coerce").dropna()


def propeller(J, name):
    geometry, runs = {}, {}
    for path in sorted(glob.glob(str(ROOT / "propeller" / "*.txt"))):
        m = re.match(r"([a-z0-9]+_[\d.]+x[\d.]+)_(?:.*_)?(geom|\d+)\.txt$", os.path.basename(path))
        if not m or "static" in path:
            continue
        if m[2] == "geom":
            g = _table(path, ["r", "c", "beta"])
            geometry[m[1]] = [np.interp(0.75, g.r, g.c), np.interp(0.75, g.r, g.beta)]
        else:
            runs.setdefault((m[1], round(int(m[2]) / 1000)), []).append(_table(path, ["J", "CT", "CP", "eta"]))
    x, reps = [], []
    for (prop, krpm), tables in sorted(runs.items()):
        sweep = pd.concat(tables).sort_values("J")
        if prop not in geometry or not len(sweep) or sweep.J.min() > J.min() or sweep.J.max() < J.max():
            continue
        # repeated or overlapping runs: average points in bins of width 0.02 in J, then interpolate
        sweep = sweep.groupby((sweep.J / 0.02).round()).mean()
        x.append([float(prop.split("_")[1].split("x")[0]), *geometry[prop], krpm])
        reps.append(np.concatenate([np.interp(J, sweep.J, sweep.CT), np.interp(J, sweep.J, sweep.CP)])[None])
    return Pool(name, _scale(np.array(x)), reps, lambda h: efficiency(h, J))


# ------------------------------------------------------- pass/fail (PROTOCOL_GATED.md)
class Gate:
    """Score h[0] if lo < h[1] < hi, otherwise 0."""

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __call__(self, h):
        return np.where((h[..., 1] > self.lo) & (h[..., 1] < self.hi), h[..., 0], 0.0)


def _gated(name, x, h, lo, hi):
    from exact_induced import Box
    return Pool(name, _scale(x), list(h[:, None]), Gate(lo, hi), rule=Box(2, {1: (lo, hi)}))


def agnw():
    """Transmittance (%), counted only if the sheet resistance is at most 10 ohm/sq."""
    d = pd.read_csv(ROOT / "agnw" / "my_data.csv", encoding="utf-8-sig")
    h = np.column_stack([d.transmittance, np.log(d.resistance)])
    return _gated("agnw", d[["power", "flow_rate", "PVP_conc"]].to_numpy(float), h, -np.inf, np.log(10) + 1e-9)


def concrete():
    """28-day strength (MPa), counted only if the slump is in class S3, 100 to 150 mm."""
    d = pd.read_csv(ROOT / "concrete" / "slump_test.data").to_numpy(float)
    return _gated("concrete", d[:, 1:8], d[:, [10, 8]], 10 - 1e-9, 15 + 1e-9)


PROBLEMS = {
    "agnp": agnp,
    "perovskite": perovskite,
    "propeller": lambda: propeller(J_FIXED, "propeller"),
    "propeller_peak": lambda: propeller(J_PEAK, "propeller_peak"),
    "perovskite_log_shared": lambda: perovskite_log(True),
    "perovskite_log": lambda: perovskite_log(False),
    "agnp_noisy": lambda: agnp(noisy=True),
    "perovskite_noisy": lambda: perovskite(noisy=True),
}
GATED = {"agnw": agnw, "concrete": concrete}
PRIMARY = ("agnp", "perovskite", "propeller")
