#!/usr/bin/env python3
"""Build A3 moment records serially, then leaf checks in bounded batches."""
from pathlib import Path
import json
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[2]
MODULES=json.loads((ROOT/'data/arithmetic_a3/build_modules.json').read_text())
LOGS=ROOT/'notes/arithmetic_a3_build_logs'
LOGS.mkdir(parents=True,exist_ok=True)
moments=[m for m in MODULES if 'Moments' in m]
leaves=[m for m in MODULES if 'Leaves' in m]
groups=[[moments[-1]]]+[leaves[i:i+4] for i in range(0,len(leaves),4)]+[['ArithmeticA3Data']]
for i,group in enumerate(groups):
    print('Checking '+', '.join(group),flush=True)
    with (LOGS/f'group{i:02d}.log').open('w') as log:
        p=subprocess.run([sys.executable,'run_lake.py','build']+
            ['Erdos513.Certificates.'+m for m in group],cwd=ROOT/'lean',stdout=log,stderr=subprocess.STDOUT)
    if p.returncode:raise SystemExit(f'Failed group {i}; inspect {LOGS/f"group{i:02d}.log"}')
    print('Passed group '+str(i),flush=True)
print('All exact A3 moment, leaf, and cover checks passed.',flush=True)
