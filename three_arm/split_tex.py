"""Run constraint_tex.py and split its output into note/constraints_tables_*.tex."""
import subprocess, sys
from pathlib import Path
out = subprocess.check_output([sys.executable, "three_arm/constraint_tex.py"], text=True)
names = {"hard": "hard", "knowing": "induced", "(constraints_obj)": "obj", "(constraints_obj20)": "obj20"}
for block in out.split("% Table: ")[1:]:
    head = block.splitlines()[0]
    key = next(v for k, v in names.items() if k in head)
    Path(f"note/constraints_tables_{key}.tex").write_text("\n".join(block.splitlines()[1:]).strip() + "\n")
    print("wrote", key)
