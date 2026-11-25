#!/usr/bin/env python3
"""Convenience runner for the independent Erdős 513 audit checks.

Run without -O: assertions are part of the exact verifiers.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parent
CHECKS = {
    'section3': 'certificates/verify_section3.py',
    'theta_covers': 'certificates/verify_section4_covers.py',
    'theta_derivatives': 'certificates/verify_section4_derivatives.py',
    'plateau_small': 'analytic_reduction/check_small_certificates.py',
    'plateau_matrices': None,
    'sd_geometry': 'arithmetic_gaps/verify_sd_geometry_prunes.py',
    's_peaks': 'analytic_reduction/check_s_peaks_exact.py',
    'd_equal_gaps': 'certificates/verify_d_rows.py',
    'a_windows': 'arithmetic_gaps/verify_a_exact.py',
    'k_pairs': 'verify_k.py',
    'section12': 'verify_section12.py',
}
DIAGNOSTICS = {
    'numerical_minimizer': 'certificates/numerical_minimizer.py',
    'fourier_diagnostic': 'arithmetic_gaps/check_fourier_identities.py',
}


def integrity():
    manifest = json.loads((BASE/'source_manifest.json').read_text())
    for item in manifest['files']:
        path = BASE/'source'/item['path']
        data = path.read_bytes()
        if len(data) != item['bytes'] or hashlib.sha256(data).hexdigest() != item['sha256']:
            raise RuntimeError(f'Source integrity mismatch: {item["path"]}')
    return len(manifest['files'])


def run(name, script, logdir):
    start = time.monotonic()
    env = os.environ.copy()
    env.pop('PYTHONOPTIMIZE', None)
    if name == 'plateau_matrices':
        src = BASE/'analytic_reduction/check_plateau_matrices.cpp'
        exe = BASE/'analytic_reduction/check_plateau_matrices'
        subprocess.run(['g++', '-std=c++17', '-O3', str(src), '-o', str(exe)], check=True)
        with (BASE/'analytic_reduction/plateau_matrix_results.json').open('w') as out, (logdir/f'{name}.log').open('w') as err:
            subprocess.run([str(exe)], cwd=BASE, stdout=out, stderr=err, env=env, check=True)
    else:
        if name == 'k_pairs':
            # Reconstruct moments from the original table on each full replay.
            (BASE/'k_coefficients_exact.json').unlink(missing_ok=True)
        with (logdir/f'{name}.log').open('w') as out:
            subprocess.run([sys.executable, str(BASE/script)], cwd=BASE, stdout=out,
                           stderr=subprocess.STDOUT, env=env, check=True)
    return {'check': name, 'exit_code': 0, 'seconds': time.monotonic()-start}


def main():
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled; do not use Python -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--list', action='store_true')
    parser.add_argument('--only', choices=['integrity', *CHECKS, *DIAGNOSTICS])
    parser.add_argument('--diagnostics', action='store_true')
    args = parser.parse_args()
    if args.list:
        print('\n'.join(['integrity', *CHECKS, *DIAGNOSTICS]))
        return
    count = integrity()
    print(f'PASS source integrity: {count} files', flush=True)
    if args.only == 'integrity':
        return
    selected = dict(CHECKS)
    if args.diagnostics:
        selected.update(DIAGNOSTICS)
    if args.only:
        selected = {args.only: {**CHECKS, **DIAGNOSTICS}[args.only]}
    logdir = BASE/'replay_logs'
    logdir.mkdir(exist_ok=True)
    results = []
    for name, script in selected.items():
        print(f'Running {name}...', flush=True)
        result = run(name, script, logdir)
        results.append(result)
        print(f'PASS {name} ({result["seconds"]:.2f}s)', flush=True)
        (logdir/'runner_results.json').write_text(json.dumps(results, indent=2)+'\n')
    print('All selected checks completed successfully.', flush=True)


if __name__ == '__main__':
    main()
