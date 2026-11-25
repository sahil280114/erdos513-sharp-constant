#!/usr/bin/env python3
"""Compile exact coupled-matrix slab certificates sequentially.

Large kernel reductions are intentionally serialized to bound peak memory.
No compiler result is used as an axiom; every slab contains decide +kernel.
"""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LOGS = ROOT / "notes" / "plateau_matrix_build_logs"
LOGS.mkdir(parents=True, exist_ok=True)

for j in range(10):
    name = f"Erdos513.Certificates.PlateauMatrixSlab{j:02d}"
    print(f"Checking {name}", flush=True)
    with (LOGS / f"slab{j:02d}.log").open("w") as log:
        result = subprocess.run(
            [sys.executable, "run_lake.py", "build", name],
            cwd=ROOT / "lean", stdout=log, stderr=subprocess.STDOUT,
        )
    if result.returncode:
        raise SystemExit(f"Failed {name}; inspect {LOGS / f'slab{j:02d}.log'}")
    print(f"Passed slab {j:02d}", flush=True)

print("All ten slabs passed the pinned Lean kernel build.", flush=True)
