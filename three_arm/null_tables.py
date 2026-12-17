"""Summarise the null control for the channel split (three_arm/null_control.sh).

On bind_I1_r20_never the gate never fails, so Composite and BlackBox-Induced
(``latent``) know the same things about f = h_0 and the true Composite -
Induced gap is 0.  Whatever gap is measured there is error in the latent arm's
MCMC (plus seed noise).  This script reports

  1. the null gap, overall and per h_0 draw, and how it moves with design
     clustering (nearest-neighbour distance of the evaluated points) and with
     the sampler's ESS acceptance;
  2. the binding conditions rerun with the same diagnostics: whether the rerun
     reproduces the stored traces, how clustered each condition's latent
     designs are, and the out - slack contrast of Composite - Induced before
     and after subtracting the null bias predicted from clustering;
  3. the same with the heavier sampler (latent_heavy).

Metric: nAUC as in bind_tables.py; differences are paired over (draw, design),
positive favours the first-named arm.

    python three_arm/null_tables.py            # text
    python three_arm/null_tables.py --json results/null_control_summary.json
"""
import json
import math
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_arm.run import paired  # noqa: E402

R = Path("results")


def load(folder):
    """{(map, draw): blob} for every JSON in folder."""
    folder = R / folder
    return {(b["map"], b["draw"]): b for b in
            (json.loads(p.read_text()) for p in sorted(folder.glob("*@d*.json")))} if folder.exists() else {}


_M = {}


def big_m(draw):
    if draw not in _M:
        from three_arm.constraints import make_constraint_problem
        _M[draw] = make_constraint_problem("obj_I1_r1_full_c0", draw_seed=draw, kernel="rbf").M
    return _M[draw]


def nauc(run, f_min, M):
    gaps = [(v - f_min) / (M - f_min) for v in run["best"][1:]]
    return 1 - sum(gaps) / len(gaps)


def per_run(blobs, arm):
    """{(map, draw, seed): (nauc, run)}"""
    out = {}
    for (m, d), b in blobs.items():
        if arm not in b["results"]:
            continue
        M = b.get("M") or big_m(d)
        for s, r in enumerate(b["results"][arm]):
            out[(m, d, s)] = (nauc(r, b["f_min"], M), r)
    return out


def ols(x, y):
    """slope, intercept, slope se, Pearson r."""
    n = len(x)
    mx, my = sum(x) / n, sum(y) / n
    sxx = sum((a - mx) ** 2 for a in x)
    sxy = sum((a - mx) * (b - my) for a, b in zip(x, y))
    syy = sum((b - my) ** 2 for b in y)
    b = sxy / sxx
    a = my - b * mx
    res = sum((yy - a - b * xx) ** 2 for xx, yy in zip(x, y))
    se = math.sqrt(res / (n - 2) / sxx) if n > 2 else float("nan")
    return b, a, se, sxy / math.sqrt(sxx * syy)


def fmt(m, se):
    return f"{m:+.3f}+/-{se:.3f}"


def gap_rows(comp, lat):
    keys = sorted(set(comp) & set(lat))
    return keys, [comp[k][0] - lat[k][0] for k in keys]


summary = {}
lines = []
P = lines.append

# ---------------------------------------------------------------- 1. null
null = load("null_control")
for (m, d), b in load("null_control_heavy").items():
    null.setdefault((m, d), b)
    for a, v in b["results"].items():
        null[(m, d)]["results"].setdefault(a, v)
for (m, d), b in load("null_control_mle").items():
    if (m, d) in null:
        for a, v in b["results"].items():
            null[(m, d)]["results"].setdefault(a, v)
comp, lat = per_run(null, "composite"), per_run(null, "latent")
keys, gaps = gap_rows(comp, lat)
if keys:
    m, se = paired(gaps, [0.0] * len(gaps))
    wins = sum(g > 0 for g in gaps)
    P(f"1. NULL (gate never fails; truth 0), {len(keys)} runs")
    P(f"   Comp - Induced  = {fmt(m, se)}  (Composite ahead in {wins}/{len(keys)})")
    summary["null"] = {"n": len(keys), "mean": m, "se": se, "wins": wins}
    for arm_u, arm_v, label in (("latent_heavy", "latent", "Induced(heavy) - Induced"),
                                ("composite", "latent_heavy", "Comp - Induced(heavy)"),
                                ("composite_mle_crn", "direct", "Comp(CRN) - BB-GP (both MLE)"),
                                ("latent", "direct", "Induced - BB-GP (prior channel)")):
        U, V = per_run(null, arm_u), per_run(null, arm_v)
        k2, g2 = gap_rows(U, V)
        if k2:
            m2, se2 = paired(g2, [0.0] * len(g2))
            P(f"   {label:30s} = {fmt(m2, se2)}  over {len(k2)} runs")
            summary["null"][f"{arm_u}-{arm_v}"] = {"n": len(k2), "mean": m2, "se": se2}
    # final gap in decades (log10 of the normalised final gap, floored at 1e-4),
    # the unit of the README's +0.41 on identity
    def dec(run, k):
        b = null[(k[0], k[1])]
        M = b.get("M") or big_m(k[1])
        return math.log10(max((run["best"][-1] - b["f_min"]) / (M - b["f_min"]), 1e-4))
    gd = [dec(lat[k][1], k) - dec(comp[k][1], k) for k in keys]
    md, sed = paired(gd, [0.0] * len(gd))
    P(f"   final gap, decades (Induced - Comp, >0 favours Comp) = {fmt(md, sed)}")
    summary["null"]["decades"] = {"mean": md, "se": sed}
    P("   per h_0 draw (Comp - Induced, mean over designs):")
    per_draw = {}
    for k, g in zip(keys, gaps):
        per_draw.setdefault(k[1], []).append(g)
    for d, gs in sorted(per_draw.items()):
        md, sed = paired(gs, [0.0] * len(gs))
        P(f"     draw {d}: {fmt(md, sed)}  (n={len(gs)})")
    summary["null"]["per_draw"] = {d: sum(v) / len(v) for d, v in per_draw.items()}
    # clustering of the latent arm's own design, and sampler acceptance
    covs = {}
    for name, get in (("nn_mean", lambda r: r["design"]["nn_mean"]),
                      ("nn_min", lambda r: r["design"]["nn_min"]),
                      ("ess_accept", lambda r: r.get("ess_accept")),
                      ("u_lost", lambda r: r.get("u_lost"))):
        x = [get(lat[k][1]) for k in keys]
        if any(v is None for v in x) or max(x) - min(x) < 1e-12:
            continue                      # missing, or constant (no information)
        b_, a_, se_, r_ = ols(x, gaps)
        covs[name] = {"slope": b_, "intercept": a_, "slope_se": se_, "r": r_,
                      "range": [min(x), max(x)], "mean": sum(x) / len(x)}
        P(f"   gap vs latent-design {name:10s}: slope {b_:+.3f}+/-{se_:.3f}, r={r_:+.2f}, "
          f"{name} range {min(x):.3f}..{max(x):.3f}")
    summary["null"]["covariates"] = covs

# ------------------------------------------------- 2. binding conditions
diag = load("constraints_bind_diag")
stored = load("constraints_bind")
heavy = load("constraints_bind_heavy")
if diag:
    P("")
    P("2. BINDING CONDITIONS rerun with diagnostics")
    same = total = 0
    for k, b in diag.items():
        for a in ("composite", "latent"):
            if k in stored and a in stored[k]["results"] and a in b["results"]:
                for r1, r2 in zip(b["results"][a], stored[k]["results"][a]):
                    total += 1
                    same += int(all(abs(u - v) < 1e-9 for u, v in zip(r1["best"], r2["best"])))
    P(f"   traces identical to the stored grid: {same}/{total}")
    summary["reproduced"] = [same, total]
    c2, l2, h2 = per_run(diag, "composite"), per_run(diag, "latent"), per_run(heavy, "latent_heavy")
    slope = summary.get("null", {}).get("covariates", {}).get("nn_mean")
    cond = {}
    for k in sorted(set(c2) & set(l2)):
        cond.setdefault(k[0], []).append(k)
    P(f"   {'condition':20s} {'n':>3s} {'Comp-Ind':>15s} {'Comp-Ind(heavy)':>16s} {'nn_mean':>8s} "
      f"{'ess_acc':>8s} {'null bias pred':>15s} {'Ind(heavy)-Ind':>15s}")
    rows = {}
    for mname, ks in cond.items():
        g = [c2[k][0] - l2[k][0] for k in ks]
        mm, se = paired(g, [0.0] * len(g))
        nn = [l2[k][1]["design"]["nn_mean"] for k in ks]
        acc = [l2[k][1].get("ess_accept", float("nan")) for k in ks]
        kh = [k for k in ks if k in h2]
        gh = [c2[k][0] - h2[k][0] for k in kh]
        mh, seh = paired(gh, [0.0] * len(gh)) if len(gh) > 1 else (float("nan"), float("nan"))
        hd = [h2[k][0] - l2[k][0] for k in kh]
        mhd, sehd = paired(hd, [0.0] * len(hd)) if len(hd) > 1 else (float("nan"), float("nan"))
        pred = [slope["intercept"] + slope["slope"] * x for x in nn] if slope else [float("nan")] * len(nn)
        rows[mname] = {"keys": ks, "gap": dict(zip(ks, g)), "pred": dict(zip(ks, pred)),
                       "heavy": dict(zip(kh, gh)), "mean": mm, "se": se, "heavy_mean": mh, "heavy_se": seh,
                       "heavy_minus_default": mhd, "heavy_minus_default_se": sehd,
                       "nn_mean": sum(nn) / len(nn), "ess_accept": sum(acc) / len(acc),
                       "pred_bias": sum(pred) / len(pred)}
        P(f"   {mname:20s} {len(ks):3d} {fmt(mm, se):>15s} {fmt(mh, seh):>16s} {sum(nn) / len(nn):8.3f} "
          f"{sum(acc) / len(acc):8.3f} {sum(pred) / len(pred):+15.3f} {fmt(mhd, sehd):>15s}")
    P("   paired contrasts (out - slack), over (draw, design):")
    contrasts = {}
    for rho in ("20", "50"):
        o, s = rows.get(f"bind_I1_r{rho}_out"), rows.get(f"bind_I1_r{rho}_slack")
        if not (o and s):
            continue
        common = [(k[1], k[2]) for k in o["keys"] if (f"bind_I1_r{rho}_slack", k[1], k[2]) in s["gap"]]
        ko = lambda c: (f"bind_I1_r{rho}_out", *c)
        ks_ = lambda c: (f"bind_I1_r{rho}_slack", *c)
        raw = paired([o["gap"][ko(c)] for c in common], [s["gap"][ks_(c)] for c in common])
        cor = paired([o["gap"][ko(c)] - o["pred"][ko(c)] for c in common],
                     [s["gap"][ks_(c)] - s["pred"][ks_(c)] for c in common])
        ch = [c for c in common if ko(c) in o["heavy"] and ks_(c) in s["heavy"]]
        hv = paired([o["heavy"][ko(c)] for c in ch], [s["heavy"][ks_(c)] for c in ch]) if len(ch) > 1 \
            else (float("nan"), float("nan"))
        contrasts[rho] = {"raw": raw, "clustering_corrected": cor, "heavy": hv, "n": len(common), "n_heavy": len(ch)}
        P(f"     rho={rho}%: raw {fmt(*raw)}, minus clustering-predicted null bias {fmt(*cor)}, "
          f"heavy sampler {fmt(*hv)} (n={len(common)}/{len(ch)})")
    summary["conditions"] = {k: {kk: vv for kk, vv in v.items() if kk not in ("keys", "gap", "pred", "heavy")}
                             for k, v in rows.items()}
    summary["contrasts"] = contrasts

print("\n".join(lines))
if "--json" in sys.argv:
    Path(sys.argv[sys.argv.index("--json") + 1]).write_text(json.dumps(summary, indent=1, default=str))
