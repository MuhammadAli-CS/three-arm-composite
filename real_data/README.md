# Pool-based BO on real experiments

`PROTOCOL.md` was committed before any optimization was run. Results: `../results/real_data/tables.md` and `curves.png`.

No raw data is in this repository, because two of the three sources state no licence. Put the files here (or set `REAL_DATA_DIR`):

| Folder | Files | Source | Licence |
|---|---|---|---|
| `~/real_data/agnp/` | `experimental_data.xlsx` | github.com/acceleratedmaterials/AgBONN, `BO/` | none stated |
| `~/real_data/perovskite/` | `ML Perov Data Stanford.xlsx` | github.com/PV-Lab/SL-PerovskiteOpt, `Active Perovskite Optimization/ML Perov Data/` | MIT |
| `~/real_data/propeller/` | all non-static `.txt` files of volume 1, including `_geom.txt` | m-selig.ae.illinois.edu/props/propDB.html | none found |

```bash
pip install -r ../applications/requirements.txt pandas openpyxl
export OMP_NUM_THREADS=1
python pool_bo.py check
python pool_bo.py run --jobs 4      # about an hour on 4 cores; resumes where it stopped
python summary.py
```
