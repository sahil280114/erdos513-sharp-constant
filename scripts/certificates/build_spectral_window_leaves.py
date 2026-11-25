#!/usr/bin/env python3
"""Build the kernel-checked spectral window leaf modules with bounded concurrency.

This is only a build driver. It does not supply proof assumptions or bypass
Lean's kernel. Two workers keep memory usage predictable in small workspaces.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import argparse
import json
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]


def build_leaf(index):
    module = f'Erdos513.Certificates.SpectralWindowLeaf{index:02}'
    logfile = ROOT / f'logs/spectral_window_leaf{index:02}_build.log'
    start = time.monotonic()
    with logfile.open('w') as log:
        result = subprocess.run(
            [sys.executable, str(ROOT / 'lean/run_lake.py'), 'build', module],
            stdout=log, stderr=subprocess.STDOUT, timeout=240)
    return {'leaf': index, 'exit_code': result.returncode,
            'seconds': time.monotonic() - start,
            'log': str(logfile.relative_to(ROOT))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=2)
    args = parser.parse_args()
    if not 1 <= args.workers <= 4:
        parser.error('workers must be between 1 and 4')
    start = time.monotonic()
    results = []
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures = [pool.submit(build_leaf, i) for i in range(11)]
        for future in as_completed(futures):
            result = future.result()
            results.append(result)
            print(f'Leaf {result["leaf"]:02}: exit {result["exit_code"]}, '
                  f'{result["seconds"]:.1f}s', flush=True)
    report = {'status': 'PASS' if all(r['exit_code'] == 0 for r in results) else 'FAIL',
              'seconds': time.monotonic() - start, 'workers': args.workers,
              'results': sorted(results, key=lambda r: r['leaf'])}
    (ROOT / 'logs/spectral_window_leaf_builds.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f'{report["status"]}: {len(results)} leaf modules, {report["seconds"]:.1f}s', flush=True)
    return 0 if report['status'] == 'PASS' else 1


if __name__ == '__main__':
    raise SystemExit(main())
