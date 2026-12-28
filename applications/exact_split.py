"""Old against corrected split of Composite's gain: knowing g, then seeing h.

Same score as split_tables.py (nAUC, L = scan median, U = best score seen in any run), now
with BlackBox-Induced from results/applications_exact (exact y) next to the stored one
(noise of 1% of the score's spread).  All differences are paired over trials.

    python applications/exact_split.py   # writes ../results/applications_exact/{split.md,split.json}
"""
import json
import sys

import numpy as np
from scipy.integrate import trapezoid

from exact_bo import GATES, ROOT, UNGATED

MAIN, OLD, NEW = ROOT / "applications", ROOT / "applications_induced", ROOT / "applications_exact"
BB, IND, COMP = "BlackBox-GP (fixed)", "BlackBox-Induced", "Composite (fixed)"
scans = json.loads((MAIN / "scan_cache.json").read_text())


def pm(d):
    return float(d.mean()), float(d.std(ddof=1) / np.sqrt(len(d)))


def row(name, folder=NEW):
    files = sorted((folder / name).glob("trial_*.npz"))
    if len(files) < 2:
        return None
    Y, worst = {k: [] for k in ("bb", "old", "new", "comp")}, 0.0
    top = scans[name]["max"]
    for f in files:
        a, o = np.load(f), np.load(OLD / name / f.name)
        m = np.load(MAIN / name / f.name)
        for k, v in dict(bb=o[f"y__{BB}"], old=o[f"y__{IND}"], new=a[f"y__{IND}"], comp=o[f"y__{COMP}"]).items():
            Y[k].append(v)
        if f"y__{BB}" in a:
            worst = max(worst, *(np.abs(a[f"y__{q}"] - o[f"y__{q}"]).max() / (np.abs(o[f"y__{q}"]).max() + 1e-12) for q in (BB, COMP)))
        top = max(top, m["y__BlackBox-GP"].max(), m["y__Composite GP"].max())
    Y = {k: np.array(v) for k, v in Y.items()}
    L = scans[name]["median"]
    U = max(top, *(v.max() for v in Y.values()))
    A = {k: trapezoid(np.clip((np.maximum.accumulate(v, 1) - L) / (U - L), 0, 1), axis=1) / (v.shape[1] - 1) for k, v in Y.items()}
    E = {k: np.clip((v.max(1) - L) / (U - L), 0, 1) for k, v in Y.items()}
    r = {"name": name, "n": len(files), "pair_error": float(worst), "nauc": {k: float(v.mean()) for k, v in A.items()},
         "knowing_g": pm(A["new"] - A["bb"]), "seeing_h": pm(A["comp"] - A["new"]), "total": pm(A["comp"] - A["bb"]),
         "seeing_h_old": pm(A["comp"] - A["old"]), "change": pm(A["old"] - A["new"]),
         "seeing_h_final": pm(E["comp"] - E["new"])}
    t = r["total"]
    if t[0] > 2 * t[1]:
        r["share_old"], r["share"] = r["seeing_h_old"][0] / t[0], r["seeing_h"][0] / t[0]
        g = np.random.default_rng(0)
        i = g.integers(0, len(files), (4000, len(files)))
        q = (A["comp"] - A["new"])[i].mean(1) / (A["comp"] - A["bb"])[i].mean(1)
        r["share_ci"] = [float(v) for v in np.quantile(q, [0.025, 0.975])]
    return r


def main():
    folder = ROOT / sys.argv[1] if len(sys.argv) > 1 else NEW
    rows = [r for n in GATES + UNGATED if (r := row(n, folder))]
    f = lambda d: f"{d[0]:+.3f} ± {d[1]:.3f}"
    md = ["| benchmark | n | total gain | knowing g | seeing h | seeing h, old | share from seeing h (95%) | old share | seeing h, final score |",
          "|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        s = f"{100 * r['share']:.0f}% ({100 * r['share_ci'][0]:.0f} to {100 * r['share_ci'][1]:.0f})" if "share" in r else "–"
        o = f"{100 * r['share_old']:.0f}%" if "share" in r else "–"
        md.append(f"| {r['name']} | {r['n']} | {f(r['total'])} | {f(r['knowing_g'])} | {f(r['seeing_h'])} | {f(r['seeing_h_old'])} "
                  f"| {s} | {o} | {f(r['seeing_h_final'])} |")
    (folder / "split.json").write_text(json.dumps(rows, indent=1))
    (folder / "split.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))
    print("largest relative difference of the rerun BlackBox-GP and Composite from the stored runs:", max(r["pair_error"] for r in rows))


if __name__ == "__main__":
    main()
