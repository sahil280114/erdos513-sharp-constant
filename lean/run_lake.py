#!/usr/bin/env python3
"""Run the project's isolated pinned Lean toolchain without changing user settings."""
from pathlib import Path
import os
import shutil
import shlex
import subprocess
import sys

sys.stdout.reconfigure(line_buffering=True, write_through=True)
sys.stderr.reconfigure(line_buffering=True, write_through=True)
project = Path(__file__).resolve().parent
toolbin = project / "toolchain" / "lean-4.34.0-linux" / "bin"
task_env = os.environ.copy()
if (toolbin / "lake").is_file():
    task_env["PATH"] = str(toolbin) + os.pathsep + task_env.get("PATH", "")
    lake = str(toolbin / "lake")
else:
    lake = shutil.which("lake")
    if lake is None:
        raise SystemExit("Install Lean via elan, then rerun; see README.md.")
task_env["MATHLIB_CACHE_DIR"] = str(project / ".cache" / "mathlib")
task_env["PYTHONUNBUFFERED"] = "1"
command = [lake, *sys.argv[1:]]
print(f"[run_lake] cwd={project}", file=sys.stderr, flush=True)
print(f"[run_lake] {shlex.join(command)}", file=sys.stderr, flush=True)
result = subprocess.call(command, cwd=project, env=task_env)
print(f"[run_lake] exit={result}", file=sys.stderr, flush=True)
raise SystemExit(result)
