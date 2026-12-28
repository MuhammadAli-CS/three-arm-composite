"""Hypervolume figures of the paper, cropped from figures/hv_curves.pdf.

    python three_arm/paper_hv_fig.py

The raw multiobjective traces are not in the repository, so the panels are
cut from the stored figure instead of being redrawn. Needs pdftoppm.
"""
import subprocess
import tempfile
from pathlib import Path

import matplotlib
from PIL import Image

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper/figs"
# left, top, right, bottom of each panel (axes and tick labels) at 300 dpi
PANELS = [("$g_1=z$", (674, 260, 1176, 694)), ("$g_1=z^3$", (76, 824, 578, 1258)),
          ("$g_1=z^2$", (1866, 824, 2368, 1258)), ("$g_1=(z-1/2)^2$", (2462, 824, 2964, 1258))]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["pdftoppm", "-r", "300", "-png", "-singlefile", str(ROOT / "figures/hv_curves.pdf"),
                        f"{tmp}/hv"], check=True)
        page = Image.open(f"{tmp}/hv.png").convert("RGB")
    page.crop((0, 142, page.width, page.height - 135)).save(OUT / "hv_curves.png")

    plt.rcParams.update({"font.size": 7, "pdf.fonttype": 42, "font.family": "DejaVu Sans"})
    fig, axes = plt.subplots(1, 4, figsize=(6.75, 1.5))
    for ax, (title, box) in zip(axes, PANELS):
        ax.imshow(page.crop(box), interpolation="none")
        ax.set_title(title, fontsize=7, pad=2)
        ax.axis("off")
    fig.text(0.004, 0.52, "relative hypervolume", rotation=90, va="center")
    fig.text(0.5, 0.115, "evaluations after the initial design", ha="center")
    fig.legend([plt.Line2D([], [], color=c, lw=1.4) for c in ("#777777", "#2b6cb0")], ["BlackBox-GP", "Composite"],
               loc="lower center", ncol=2, frameon=False, bbox_to_anchor=(0.5, -0.06))
    fig.subplots_adjust(left=0.025, right=0.998, top=0.92, bottom=0.17, wspace=0.03)
    fig.savefig(OUT / "hv_panels.pdf", dpi=300)


if __name__ == "__main__":
    main()
