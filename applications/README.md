# Gated-objective applications (copied from tau315/composite-mobo, branch add-rcm-penicillin-benchmarks)

The ten simulators, `single_objective_bo.py` and `writeup/physical_benchmarks.latex` are copies of the
author's files at commit 5da3eea. New here:

- `extended_bo.py`: 30 paired trials, plus PassValue (GP classifier x value GP), cEI and random search.
  Resumable: one `.npz` per (configuration, trial) in `results/applications/`.
- `variants.py`: molding expected yield (M3), coating film target (M1), irrigation with water cost.
- `tables.py`: normalised AUC, first pass, hit rate, `gain_figure.pdf`, LaTeX tables.
- `diagnostics.py`: Spearman correlation between performance and passing, and inputs used per response.
- `induced_bo.py`: prior vs information split. BlackBox-GP, BlackBox-Induced (GPs on h conditioned on y only,
  elliptical slice + conditional importance-resampling sweeps) and Composite, all with hyperparameters fixed
  per trial on an offline 256-point scan. Same designs, pools and normals as `extended_bo.py`. Resumable, one
  `.npz` per (configuration, trial) in `results/applications_induced/`; `--minutes` stops between trials.
- `split_tables.py`: prior channel (Induced − BB), information channel (Composite − Induced), totals.
- `writeup/physical_benchmarks.latex`: edited draft (new title, comparison paragraph, baselines, results).

    pip install -r requirements.txt
    python extended_bo.py run --trials 30 --jobs 4
    python tables.py && python diagnostics.py > ../results/applications/diagnostics.txt
    python induced_bo.py run --trials 30 --jobs 4 --minutes 30   # repeat until done
    python split_tables.py
    pdflatex writeup/physical_benchmarks.latex
