#!/usr/bin/env python3
"""Run the project's isolated pinned Lean toolchain without changing user settings."""
from pathlib import Path
import os
import shutil
import subprocess
import sys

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
raise SystemExit(subprocess.call([lake, *sys.argv[1:]],
                                 cwd=project, env=task_env))
