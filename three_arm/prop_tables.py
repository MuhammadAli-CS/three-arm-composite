"""Tables and figure for note/prop_general.tex, from results/prop_general/.

    python three_arm/prop_tables.py
writes note/prop_exact_table.tex, note/prop_bo_table.tex and
figures/prop_bo_curves.pdf.  Run prop_exact.py and prop_bo.py --collect first.
"""
from __future__ import annotations

import json
import re
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

RES = Path("results/prop_general")
NOTE, FIG = Path("note"), Path("figures")


def sci(x):
    if x == 0 or abs(x) < 1e-300:
        return "$0$"
    e = int(np.floor(np.log10(abs(x))))
    if -3 <= e <= 2:
        return f"${x:.3f}$" if e < 0 else f"${x:.2f}$"
    return f"${x / 10 ** e:.1f}\\times10^{{{e}}}$"


def load(name):
    rows = json.loads((RES / f"exact_{name}.json").read_text())
    for r in rows:
        r["case"] = re.sub(r"\b([mp])=(\d+)", r"$\1=\2$", r["case"])
    return rows


def exact_table():
    L = [r"\begin{table}[htbp]\centering\small",
         r"\caption{Exact posterior comparison, Composite vs BlackBox-Induced. "
         r"Rows marked \checkmark\ satisfy the stated condition, so the theory predicts exactly zero.}",
         r"\label{tab:exact}",
         r"\resizebox{\linewidth}{!}{%",
         r"\begin{tabular}{lllrr}", r"\toprule",
         r"Check & Case & Holds? & KL (joint) & KS \\", r"\midrule"]
    for r in load("sep"):
        L.append(f"Cor.~\\ref{{cor:sep}} & {r['case']}, $g=\\varphi(\\mathbf a^\\top\\mathbf y)$ & \\checkmark & {sci(r['kl_joint'])} & {sci(r['ks'])} \\\\")
    for r in load("meanfn"):
        L.append(f"Cor.~\\ref{{cor:sep}} & {r['case']} & \\checkmark & {sci(r['kl_joint'])} & {sci(r['ks'])} \\\\")
    for r in load("multiobj"):
        L.append(f"Cor.~\\ref{{cor:sep}} & {r['case']} & \\checkmark & {sci(r['kl_joint'])} & {sci(r['ks'])} \\\\")
    al = load("aligned")
    L.append(f"Cor.~\\ref{{cor:aligned}} & LMC, lengthscales $0.3/1.0$, $A\\mathbf b_2=0$ & \\checkmark & {sci(al[0]['kl_joint'])} & {sci(al[0]['ks'])} \\\\")
    L.append(f"Thm.~\\ref{{thm:gauss}} & same LMC, $A=\\mathbf e_1$ & $\\times$ & {sci(al[1]['kl_joint'])} & {sci(al[1]['ks'])} \\\\")
    L.append(r"\midrule")
    for r in load("nonsep"):
        ok = r"\checkmark" if r["ratio"] == 1 else r"$\times$"
        L.append(f"Thm.~\\ref{{thm:gauss}} & {r['case']} outputs, lengthscale ratio $r={r['ratio']:g}$, $g=y_1+y_2$ & {ok} & {sci(r['kl_joint'])} & {sci(r['ks'])} \\\\")
    L.append(r"\midrule")
    for r in load("noise"):
        ok = r"\checkmark" if "B" in r["case"] else r"$\times$"
        cov = r"\sigma^2B" if "B" in r["case"] else r"\sigma^2I"
        L.append(f"Cor.~\\ref{{cor:noise}} & noisy $\\tilde H$, $\\Sigma_\\varepsilon={cov}$, $\\sigma={r['s']:g}$ & {ok} & {sci(r['kl_joint'])} & {sci(r['ks'])} \\\\")
    L.append(r"\midrule")
    for r in load("fold"):
        L.append(f"Thm.~\\ref{{thm:suff}} & $\\varphi=(z-0.5)^2$ after $\\mathbf a^\\top\\mathbf y$, $n={r['n']}$ & $\\times$ & --- & {sci(r['ks'])} \\\\")
    for r in load("symmetry"):
        ok = r"\checkmark" if (r["n"] == 1 and "0.0" in r["case"]) else r"$\times$"
        mean = "0" if "0.0" in r["case"] else "0.5"
        L.append(f"Prop.~\\ref{{prop:sym}} & $\\varphi=|z|$, prior mean ${mean}$, $n={r['n']}$ & {ok} & --- & {sci(r['ks'])} \\\\")
    L += [r"\bottomrule", r"\end{tabular}}", r"\end{table}", ""]
    # noisy logistic
    L += [r"\begin{table}[htbp]\centering\small",
          r"\caption{$I=1$ soft constraint with 1\% relative noise on $h$ and on $y$ "
          r"(Proposition~\ref{prop:noisy}). Variance ratio: predictive variance of $h$ "
          r"at test points under BlackBox-Induced (ESS, 2 chains $\times$ 1500) over "
          r"Composite (exact), so 1 means no information lost. Fisher ratio: median over "
          r"training points of $\varphi'(h_i)^2\sigma_h^2/\sigma_y^2$, the information "
          r"$y_i$ carries about $h_i$ relative to $\tilde h_i$. 20 designs, $n=10$, $d=2$.}",
          r"\label{tab:noisy}",
          r"\begin{tabular}{rrr}", r"\toprule",
          r"$\tau$ & variance ratio & Fisher ratio (median) \\", r"\midrule"]
    for r in load("logistic"):
        L.append(f"${r['tau']:g}$ & ${r['var_ratio']:.2f}\\pm{r['var_ratio_se']:.2f}$ & {sci(r['fisher_ratio_median'])} \\\\")
    L += [r"\bottomrule", r"\end{tabular}", r"\end{table}"]
    (NOTE / "prop_exact_table.tex").write_text("\n".join(L) + "\n")


LABEL = {"holds:identity": r"$\varphi=\mathrm{id}$ (affine)", "holds:exp": r"$\varphi=\exp$",
         "holds:soft0.3": r"$\varphi=$ soft constraint, $\tau=0.3$",
         "nonsep:r1": r"$r=1$ (separable)", "nonsep:r2": r"$r=2$", "nonsep:r4": r"$r=4$",
         "noisy:tau3": r"$\tau=3$", "noisy:tau1": r"$\tau=1$", "noisy:tau0.3": r"$\tau=0.3$",
         "noisy:tau0.1": r"$\tau=0.1$"}
GROUP = {"holds": "Condition holds: separable, $g=\\varphi(y_1+y_2)$",
         "nonsep": "Independent intermediates, lengthscales $\\ell, r\\ell$; $g=y_1+y_2$",
         "noisy": "$I=1$ soft constraint, 1\\% noise on $h$ and $y$"}


def bo_table(rows):
    L = [r"\begin{table}[htbp]\centering\small",
         r"\caption{BO with three arms: mean final $\log_{10}$ regret, and paired differences $\pm$ SE over seeds.}",
         r"\label{tab:bo}",
         r"\resizebox{\linewidth}{!}{%",
         r"\begin{tabular}{lrrrrrr}", r"\toprule",
         r"Condition & Direct & Induced & Composite & observe $h$ & prior & same path \\", r"\midrule"]
    last = None
    for r in rows:
        g = r["cond"].split(":")[0]
        if g != last:
            if last is not None:
                L.append(r"\midrule")
            L.append(f"\\multicolumn{{7}}{{l}}{{\\emph{{{GROUP[g]}}}}} \\\\")
            last = g
        same = "---" if g == "noisy" else f"{r['identical_traj']}/{r['seeds']}"
        L.append(f"\\quad {LABEL[r['cond']]} & ${r['direct']:.2f}$ & ${r['induced']:.2f}$ & ${r['composite']:.2f}$ & "
                 f"${r['observe_h']:+.2f}\\pm{r['observe_h_se']:.2f}$ & ${r['prior']:+.2f}\\pm{r['prior_se']:.2f}$ & {same} \\\\")
    L += [r"\bottomrule", r"\end{tabular}}", r"\end{table}"]
    (NOTE / "prop_bo_table.tex").write_text("\n".join(L) + "\n")


def bo_figure(rows):
    groups = ["holds", "nonsep", "noisy"]
    ncol = max(sum(r["cond"].startswith(g) for r in rows) for g in groups)
    fig, axes = plt.subplots(3, ncol, figsize=(3.2 * ncol, 8.4), squeeze=False)
    colors = {"direct": "#7f7f7f", "induced": "#e6862c", "composite": "#2b6cb0"}
    names = {"direct": "BlackBox-GP", "induced": "BlackBox-Induced", "composite": "Composite"}
    for gi, g in enumerate(groups):
        rs = [r for r in rows if r["cond"].startswith(g)]
        for ci in range(ncol):
            ax = axes[gi, ci]
            if ci >= len(rs):
                ax.axis("off")
                continue
            r = rs[ci]
            for arm in ["direct", "induced", "composite"]:
                C = np.array(r["curves"][arm])
                t = np.arange(C.shape[1])
                ax.plot(t, np.median(C, 0), color=colors[arm], lw=2 if arm != "induced" else 1.4,
                        ls="-" if arm != "induced" else "--", label=names[arm])
                ax.fill_between(t, *np.percentile(C, [25, 75], 0), color=colors[arm], alpha=0.15)
            ax.set_title(LABEL[r["cond"]], fontsize=10)
            ax.grid(alpha=0.3)
            if ci == 0:
                ax.set_ylabel(r"$\log_{10}$ regret")
            if gi == 2:
                ax.set_xlabel("iteration")
    axes[0, 0].legend(fontsize=8, loc="lower left")
    fig.tight_layout()
    FIG.mkdir(exist_ok=True)
    fig.savefig(FIG / "prop_bo_curves.pdf")
    fig.savefig(FIG / "prop_bo_curves.png", dpi=130)


def main():
    exact_table()
    summ = RES / "bo" / "summary.json"
    if summ.exists():
        rows = json.loads(summ.read_text())
        bo_table(rows)
        bo_figure(rows)


if __name__ == "__main__":
    main()
