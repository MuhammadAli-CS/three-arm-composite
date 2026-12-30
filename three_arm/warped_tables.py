"""Tables for BlackBox-Warped: results/warped/squares and results/warped/applications.

    python three_arm/warped_tables.py        # writes results/warped/tables.md and tables.json

Recovered share = (BlackBox-GP - Warped) / (BlackBox-GP - BlackBox-Induced), with a 95%
bootstrap interval over function draws (squares) or trials (simulators).
"""
import collections
import json
import statistics as st
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import trapezoid

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from three_arm.run_squares import INJECTIVE, OUT, SQUARES                  # noqa: E402
from three_arm.squares_tables import OUTCOMES, clustered, fmt, load        # noqa: E402

RES = ROOT / "results"
W = RES / "warped"
NAMES = {"warped_tanh": "tanh", "warped_power": "power", "warped_identity": "no warp (control)"}


def boot(num, den, n=4000):
    """Share of means with a bootstrap over the paired entries."""
    num, den = np.asarray(num), np.asarray(den)
    i = np.random.default_rng(0).integers(0, len(num), (n, len(num)))
    lo, hi = np.quantile(num[i].mean(1) / den[i].mean(1), [0.025, 0.975])
    return num.mean() / den.mean(), lo, hi


def squares(md, js):
    runs = load(OUT, range(16))
    for arm, r in load(W / "squares", range(16)).items():
        if arm in NAMES:
            runs[arm] = r
    for title, score in OUTCOMES.items():
        md += [f"\n## Squares: {title}\n", "| g | warp | draws, runs | BB-GP | Warped | Induced | Composite | warping gains | knowing g beyond the warp | recovered share |",
               "|---|---|---|---|---|---|---|---|---|---|"]
        for arm in NAMES:
            for label, maps in [(m, [m]) for m in SQUARES] + [("all squares", SQUARES)] + \
                    [(m, [m]) for m in INJECTIVE] + [("all injective", INJECTIVE)]:
                four = ("direct", arm, "induced_mle", "composite_mle_crn")
                keys = [k for k in runs[arm] if k[0] in maps and all(k in runs[a] for a in four)]
                if len({k[1] for k in keys}) < 2:
                    continue
                v = {k: [score(runs[a][k]) for a in four] for k in keys}
                up, left = ({k: x[i] - x[j] for k, x in v.items()} for i, j in ((0, 1), (1, 2)))
                by = collections.defaultdict(list)
                for k, x in v.items():
                    by[k[1]].append((x[0] - x[1], x[0] - x[2]))
                m = np.array([np.mean(b, 0) for b in by.values()])
                s = boot(m[:, 0], m[:, 1])
                md.append(f"| {label} | {NAMES[arm]} | {len(by)}, {len(keys)} | " + " | ".join(f"{st.mean(x[i] for x in v.values()):.2f}" for i in range(4))
                          + f" | {fmt(up)} | {fmt(left)} | {100 * s[0]:.0f}% ({100 * s[1]:.0f} to {100 * s[2]:.0f}) |")
                js[f"{title}/{label}/{arm}"] = dict(gain=clustered(up)[:3], left=clustered(left)[:3], share=s, n=len(keys))


def simulators(md, js):
    sys.path.insert(0, str(ROOT / "applications"))
    from exact_bo import GATES, UNGATED
    scans = json.loads((RES / "applications/scan_cache.json").read_text())
    BB, IND, CO = "y__BlackBox-GP (fixed)", "y__BlackBox-Induced", "y__Composite (fixed)"
    pm = lambda d: f"{d.mean():+.3f} ± {d.std(ddof=1) / len(d) ** 0.5:.3f}"
    md += ["\n## Simulators: nAUC, tanh warp, paired over trials\n",
           "| setting | n | BB-GP | Warped | Induced | Composite | warping gains | knowing g | knowing g beyond the warp | recovered share |",
           "|---|---|---|---|---|---|---|---|---|---|"]
    for name in GATES + UNGATED:
        fs = sorted((W / "applications" / name).glob("trial_*.npz"))
        if len(fs) < 2:
            continue
        Y = collections.defaultdict(list)
        for f in fs:
            o = np.load(RES / "applications_induced" / name / f.name)
            Y["bb"].append(o[BB]), Y["co"].append(o[CO]), Y["warp"].append(np.load(f)["y"])
            Y["ind"].append(np.load(RES / "applications_exact" / name / f.name)[IND])
            g = RES / "applications_exact_effort3" / name / f.name
            if g.exists():
                Y["ind3"].append(np.load(g)[IND])
            m = np.load(RES / "applications" / name / f.name)
            Y["top"].append([max(m["y__BlackBox-GP"].max(), m["y__Composite GP"].max())])
        Y = {k: np.array(v) for k, v in Y.items()}
        L, U = scans[name]["median"], max(scans[name]["max"], *(v.max() for v in Y.values()))
        A = {k: trapezoid(np.clip((np.maximum.accumulate(v, 1) - L) / (U - L), 0, 1), axis=1) / (v.shape[1] - 1)
             for k, v in Y.items() if k != "top"}
        if "ind3" in A:
            A["ind"] = (A["ind"] + A["ind3"]) / 2
        up, kn, left = A["warp"] - A["bb"], A["ind"] - A["bb"], A["ind"] - A["warp"]
        s = boot(up, kn)
        clear = kn.mean() > 2 * kn.std(ddof=1) / len(kn) ** 0.5
        share = f"{100 * s[0]:.0f}% ({100 * s[1]:.0f} to {100 * s[2]:.0f})" if clear else "–"
        md.append(f"| {name} | {len(fs)} | " + " | ".join(f"{A[k].mean():.3f}" for k in ("bb", "warp", "ind", "co"))
                  + f" | {pm(up)} | {pm(kn)} | {pm(left)} | {share} |")
        js[f"sim/{name}"] = {k: list(map(float, v)) for k, v in A.items()}


def main():
    md, js = [], {}
    squares(md, js)
    simulators(md, js)
    W.mkdir(exist_ok=True)
    (W / "tables.md").write_text("\n".join(md).lstrip() + "\n")
    (W / "tables.json").write_text(json.dumps(js, indent=1))
    print("\n".join(md))


if __name__ == "__main__":
    main()
