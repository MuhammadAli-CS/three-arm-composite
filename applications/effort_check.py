"""Does BlackBox-Induced change with three times the sampler effort?  Same trials, seeing h
(Composite - BlackBox-Induced, nAUC) and its share of the total gain: stored runs, exact runs
at both efforts, and the average of the two exact runs (less run-to-run noise).  Shares carry
95% bootstrap intervals over trials.

    python applications/effort_check.py   # writes ../results/applications_exact/effort_check.md
"""

import numpy as np
from scipy.integrate import trapezoid

from exact_bo import ROOT
from exact_split import BB, COMP, IND, NEW, OLD, pm, scans

HI = ROOT / "applications_exact_effort3"
md = ["| benchmark | n | total gain | seeing h, old | exact | exact, 3x effort | 3x minus standard | exact, both averaged |", "|---|---|---|---|---|---|---|---|"]
for name in sorted(p.name for p in HI.iterdir()):
    fs = sorted(f.name for f in (HI / name).glob("*.npz"))
    Y = {k: np.array([np.maximum.accumulate(np.load(d / name / f)[f"y__{q}"]) for f in fs])
         for k, d, q in (("bb", OLD, BB), ("c", OLD, COMP), ("old", OLD, IND), ("std", NEW, IND), ("hi", HI, IND))}
    L = scans[name]["median"]
    U = max(scans[name]["max"], *(v.max() for v in Y.values()))
    A = {k: trapezoid(np.clip((v - L) / (U - L), 0, 1), axis=1) / (v.shape[1] - 1) for k, v in Y.items()}
    A["avg"] = (A["std"] + A["hi"]) / 2
    tot, boot = A["c"] - A["bb"], np.random.default_rng(0).integers(0, len(fs), (4000, len(fs)))

    def cell(k):
        d = A["c"] - A[k]
        lo, hi = np.quantile(d[boot].mean(1) / tot[boot].mean(1), [0.025, 0.975])
        return "{:+.3f} ± {:.3f}, ".format(*pm(d)) + f"{100 * d.mean() / tot.mean():.0f}% ({100 * lo:.0f} to {100 * hi:.0f})"

    f3 = lambda d: "{:+.3f} ± {:.3f}".format(*pm(d))
    md.append(f"| {name} | {len(fs)} | {f3(tot)} | {cell('old')} | {cell('std')} | {cell('hi')} | {f3(A['std'] - A['hi'])} | {cell('avg')} |")
(NEW / "effort_check.md").write_text("\n".join(md) + "\n")
print("\n".join(md))
