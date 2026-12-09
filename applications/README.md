# Gated-objective applications (copied from tau315/composite-mobo, branch add-rcm-penicillin-benchmarks)

The ten simulators, `single_objective_bo.py` and `writeup/physical_benchmarks.latex` are copies of the
author's files at commit 5da3eea. New here:

- `extended_bo.py`: 30 paired trials, plus PassValue (GP classifier x value GP), cEI and random search.
  Resumable: one `.npz` per (configuration, trial) in `results/applications/`.
- `variants.py`: molding expected yield (M3), coating film target (M1), irrigation with water cost.
- `tables.py`: normalised AUC, first pass, hit rate, `gain_figure.pdf`, LaTeX tables.
- `diagnostics.py`: Spearman correlation between performance and passing, and inputs used per response.
- `writeup/physical_benchmarks.latex`: edited draft (new title, comparison paragraph, baselines, results).

    pip install -r requirements.txt
    python extended_bo.py run --trials 30 --jobs 4
    python tables.py && python diagnostics.py > ../results/applications/diagnostics.txt
    pdflatex writeup/physical_benchmarks.latex
