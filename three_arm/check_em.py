"""Is BlackBox-Induced held back by its optimizer?  Replays stored induced_mle
designs and starts the expectation-maximization at the true h as well, which the
arm never sees.  If that start ends at a better objective, the arm's own starts
missed the best hyperparameters.

    python three_arm/check_em.py --draws 0-3 --seeds 1
"""
from __future__ import annotations

import argparse
import json
import sys
import warnings
from pathlib import Path

import torch

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from three_arm.arms import DTYPE                                    # noqa: E402
from three_arm.fiber_arms import InducedArm, branches               # noqa: E402
from three_arm.run_squares import OUT, SQUARES, path_of, span       # noqa: E402
from three_arm.test_functions import make_problem                   # noqa: E402


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--maps", nargs="+", default=SQUARES)
    ap.add_argument("--draws", type=span, default=span("0-3"))
    ap.add_argument("--seeds", type=int, default=1)
    ap.add_argument("--ns", type=int, nargs="+", default=[8, 12, 20, 30, 44])
    a = ap.parse_args()
    torch.set_num_threads(1)
    torch.set_default_dtype(DTYPE)
    warnings.filterwarnings("ignore")
    worse = total = 0
    for m in a.maps:
        for d in a.draws:
            for s in range(a.seeds):
                f = path_of(OUT, m, d, s, "induced_mle")
                if not f.exists():
                    continue
                p = make_problem(m, draw_seed=d, kernel="matern")
                X = torch.tensor(json.loads(f.read_text())["X"], dtype=DTYPE)
                gaps, one = [], torch.ones(1, dtype=DTYPE)
                arm = InducedArm(p, fitted=True, seed=1)
                for n in a.ns:
                    y, opts = p.f(X[:n]), branches(p, p.f(X[:n]))
                    arm.fit(X[:n], None, y)
                    own = arm._e_step(X[:n], opts, arm.p)[2]
                    truth = arm._em(X[:n], opts, p.h(X[:n]).T, one)[0]
                    gaps.append(truth - own)
                worse += sum(g > 0.5 for g in gaps)
                total += len(gaps)
                print(f"{m:13s} d{d} s{s}  log objective, true start minus own:", " ".join(f"{g:+6.2f}" for g in gaps), flush=True)
    print(f"own starts worse by more than 0.5 in {worse} of {total}")


if __name__ == "__main__":
    main()
