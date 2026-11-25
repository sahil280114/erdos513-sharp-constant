#!/usr/bin/env python3
"""Build a local Lean import closure with bounded, dependency-safe concurrency.

Lake still performs every real build and dependency check. This driver only
limits simultaneous local compiler processes, including large certificates.
It neither supplies proof assumptions nor changes the Lean kernel settings.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import logging
import os
import re
import subprocess
import sys
import time

from verify_project import lean_code

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def dependencies(root):
    graph = {}
    pending = [root]
    while pending:
        module = pending.pop()
        if module in graph:
            continue
        source = LEAN / (module.replace(".", "/") + ".lean")
        if not source.is_file():
            raise RuntimeError(f"Missing local module: {source}")
        imports = set(re.findall(
            r"^\s*(?:public\s+)?import\s+(Erdos513(?:\.[A-Za-z0-9_]+)*)\s*$",
            lean_code(source.read_text()), re.MULTILINE))
        graph[module] = imports
        pending.extend(imports)
    return graph


def build(module, logs):
    logfile = logs / (module + ".log")
    start = time.monotonic()
    logging.info("START %s; log=%s", module, logfile)
    env = os.environ.copy()
    env["PYTHONUNBUFFERED"] = "1"
    with logfile.open("w", buffering=1) as output:
        result = subprocess.run(
            [sys.executable, "-u", str(LEAN / "run_lake.py"), "build", module],
            cwd=LEAN, env=env, stdout=output, stderr=subprocess.STDOUT)
    elapsed = time.monotonic() - start
    if result.returncode:
        logging.error("FAIL %s (%.1fs):\n%s", module, elapsed,
                      logfile.read_text()[-12000:])
        raise RuntimeError(f"Build failed: {module}; see {logfile}")
    logging.info("PASS %s (%.1fs)", module, elapsed)


def main():
    sys.stdout.reconfigure(line_buffering=True, write_through=True)
    sys.stderr.reconfigure(line_buffering=True, write_through=True)
    logging.basicConfig(level=logging.DEBUG, stream=sys.stdout,
                        format="%(asctime)s %(levelname)s %(message)s")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default="Erdos513")
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=2)
    parser.add_argument("--logs", type=Path,
                        default=ROOT / "notes/continuation_build_logs/bounded")
    args = parser.parse_args()
    args.logs.mkdir(parents=True, exist_ok=True)
    graph = dependencies(args.root)
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    logging.info("Prebuilding %d local modules with %d workers", len(graph), args.workers)
    completed = 0
    rebuilt = set()
    ready = []
    active = {}
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        while sorter.is_active():
            ready.extend(sorter.get_ready())
            ready.sort(reverse=True)
            while ready and len(active) < args.workers:
                module = ready.pop()
                artifact = LEAN / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
                source = LEAN / (module.replace(".", "/") + ".lean")
                needs_refresh = (not artifact.is_file() or
                                 source.stat().st_mtime_ns > artifact.stat().st_mtime_ns or
                                 any((LEAN / ".lake/build/lib/lean" /
                                      (dep.replace(".", "/") + ".olean")).stat().st_mtime_ns >
                                     artifact.stat().st_mtime_ns for dep in graph[module]) or
                                 bool(graph[module] & rebuilt))
                if not needs_refresh:
                    # This is only a prebuild optimization. The final root build
                    # delegates freshness and transitive dependency checks to Lake.
                    logging.debug("EXISTING %s; deferred to final Lake validation", module)
                    sorter.done(module)
                    completed += 1
                    continue
                active[pool.submit(build, module, args.logs)] = module
            if not active:
                if sorter.is_active():
                    continue
                break
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                module = active.pop(future)
                future.result()
                rebuilt.add(module)
                sorter.done(module)
                completed += 1
                logging.info("Progress: %d/%d local modules", completed, len(graph))
    logging.info("Validating all source and dependency traces through Lake")
    build(args.root, args.logs)
    logging.info("PASS: complete import closure for %s", args.root)


if __name__ == "__main__":
    main()
