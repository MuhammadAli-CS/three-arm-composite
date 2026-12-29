# Pool-based BO on real experiments

`PROTOCOL.md` was committed before any optimization was run. Results: `../results/real_data/tables.md` and `curves.png`.

No raw data is in this repository, because two of the sources state no licence. Put the files here (or set `REAL_DATA_DIR`):

| Folder | Files | Source | Licence |
|---|---|---|---|
| `~/real_data/agnp/` | `experimental_data.xlsx` | github.com/acceleratedmaterials/AgBONN, `BO/` | none stated |
| `~/real_data/perovskite/` | `ML Perov Data Stanford.xlsx` | github.com/PV-Lab/SL-PerovskiteOpt, `Active Perovskite Optimization/ML Perov Data/` | MIT |
| `~/real_data/propeller/` | all non-static `.txt` files of volume 1, including `_geom.txt` | m-selig.ae.illinois.edu/props/propDB.html | none found |
| `~/real_data/agnw/` | `my_data.csv` | zenodo.org/records/19206263 | CC BY 4.0 |
| `~/real_data/concrete/` | `slump_test.data` | archive.ics.uci.edu/dataset/182 | CC BY 4.0 |

```bash
pip install -r ../applications/requirements.txt pandas openpyxl
export OMP_NUM_THREADS=1
python pool_bo.py check
python pool_bo.py run --jobs 4      # about an hour on 4 cores; resumes where it stopped
python summary.py

# pass/fail problems, PROTOCOL_GATED.md
python check_gated.py
python pool_bo.py run --only agnw concrete --trials 100 --jobs 4
python summary_gated.py
python passvalue.py run && python passvalue.py table      # PROTOCOL_PASSVALUE.md
python concrete_why.py run && python concrete_why.py sim && python concrete_why.py table   # PROTOCOL_CONCRETE.md, about 45 minutes
```
