"""Binding experiment (S9): seeing h (Composite - BlackBox-Induced, nAUC), with the stored
BlackBox-Induced (noise 1e-2 on y) and with exact observations.  Paired over (draw, design);
errors treat the 8 function draws, not the 32 runs, as the independent units.

    python three_arm/exact_bind_tables.py
"""
import json
from pathlib import Path

import numpy as np

R = Path(__file__).resolve().parent.parent / "results"


def load(folder, name, arm, M, cut=4):
    out = {}
    for d in range(8):
        p = R / folder / f"{name}@d{d}.json"
        if p.exists():
            b = json.loads(p.read_text())
            if arm in b["results"]:
                out[d] = np.array([1 - np.mean([(v - b["f_min"]) / (M[d] - b["f_min"]) for v in r["best"][1:]])
                                   for r in b["results"][arm][:cut]])
    return out


def se(d):
    d = np.array(d)
    m = d.mean(1)
    return f"{m.mean():+.3f} ± {m.std(ddof=1) / np.sqrt(len(m)):.3f}", m


def main():
    import sys
    sys.path.insert(0, str(R.parent))
    from three_arm.constraints import make_constraint_problem
    M = {d: make_constraint_problem("obj_I1_r1_full_c0", draw_seed=d, kernel="rbf").M for d in range(8)}
    keep = {}
    print("| condition | draws | knowing g | seeing h, old | seeing h, exact | seeing h, exact, 3x effort | exact - old BlackBox-Induced |\n|---|---|---|---|---|---|---|")
    for name in ("bind_I1_r20_out", "bind_I1_r20_in", "bind_I1_r20_slack", "bind_I1_r50_out", "bind_I1_r50_slack", "bind_I1_r20_never"):
        null = name.endswith("never")
        new = load("constraints_bind_exact_null" if null else "constraints_bind_exact", name, "latent_exact", M)
        src = "null_control" if null else "constraints_bind"
        C, O, B = (load(src, name, a, M) for a in ("composite", "latent", "direct"))
        ds = sorted(new)
        if len(ds) < 2:
            continue
        a, keep[name, "old"] = se([C[d] - O[d] for d in ds])
        b, keep[name, "new"] = se([C[d] - new[d] for d in ds])
        H = load("constraints_bind_exact_heavy", name, "latent_exact_heavy", M)
        h = "–"
        if len(H) == len(ds):
            h, keep[name, "3x"] = se([C[d] - H[d] for d in ds])
            keep[name, "avg"] = se([C[d] - (H[d] + new[d]) / 2 for d in ds])[1]
        g = se([new[d] - B[d] for d in ds])[0] if B else "–"
        print(f"| {name} | {len(ds)} | {g} | {a} | {b} | {h} | {se([new[d] - O[d] for d in ds])[0]} |")
    for r in ("r20", "r50"):
        for w in ("old", "new", "3x", "avg"):
            k = [(f"bind_I1_{r}_{m}", w) for m in ("out", "slack")]
            if all(q in keep and len(keep[q]) == 8 for q in k):
                d = keep[k[0]] - keep[k[1]]
                t = d.mean() / (d.std(ddof=1) / np.sqrt(8))
                from scipy.stats import t as T
                print(f"{r}: seeing h, binding minus slack, {w}: {d.mean():+.3f} ± {d.std(ddof=1) / np.sqrt(8):.3f} (p = {2 * T.sf(abs(t), 7):.3f})")


if __name__ == "__main__":
    main()
