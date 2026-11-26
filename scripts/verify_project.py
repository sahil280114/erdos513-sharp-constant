#!/usr/bin/env python3
"""Reproduce the Lean build, kernel-axiom audit and source-integrity checks.

The aggregate project proves Erdos513.sharpMaximumTermTheorem. The audit checks
the imported declarations and records whether that theorem proves the exact
Target.SharpMaximumTermTheorem proposition, with only the allowed axioms.
"""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
LOGS = ROOT / 'logs'


def lean_code(text):
    """Remove Lean comments and strings, retaining newlines for diagnostics."""
    out = []
    i = depth = 0
    quoted = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif quoted:
            if text[i] == '\\':
                i += 2
            elif text[i] == '"':
                quoted = False
                out.append(' ')
                i += 1
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            i += 2
        elif text.startswith('--', i):
            stop = text.find('\n', i)
            i = len(text) if stop == -1 else stop
        elif text[i] == '"':
            quoted = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def import_closure():
    paths, todo = set(), [LEAN / 'Erdos513.lean']
    while todo:
        path = todo.pop()
        if path in paths:
            continue
        if not path.is_file():
            raise RuntimeError(f'Missing project module: {path}')
        paths.add(path)
        for line in lean_code(path.read_text()).splitlines():
            match = re.match(r'\s*(?:public\s+)?import\s+(Erdos513(?:\.[A-Za-z0-9_]+)*)\s*$', line)
            if match:
                todo.append(LEAN / (match.group(1).replace('.', '/') + '.lean'))
    return sorted(paths)


def source_integrity():
    manifest = json.loads((ROOT/'references/original/source_manifest.json').read_text())
    for base in [ROOT/'references/original/source', ROOT/'audit/source']:
        for item in manifest['files']:
            data = (base/item['path']).read_bytes()
            if len(data) != item['bytes'] or hashlib.sha256(data).hexdigest() != item['sha256']:
                raise RuntimeError(f'Original source changed: {base/item["path"]}')
    return len(manifest['files'])


def run(name, args):
    logfile = LOGS/f'{name}.log'
    print(f'START {name}: {args}; log={logfile}', flush=True)
    with logfile.open('w') as output:
        result = subprocess.run([sys.executable, '-u', str(LEAN/'run_lake.py'), *args],
                                cwd=LEAN, text=True, stdout=output,
                                stderr=subprocess.STDOUT)
    if result.returncode:
        print(logfile.read_text()[-16000:])
        raise RuntimeError(f'{name} failed; see {logfile}')
    print(f'PASS {name}', flush=True)
    return logfile


def main():
    sys.stdout.reconfigure(line_buffering=True, write_through=True)
    sys.stderr.reconfigure(line_buffering=True, write_through=True)
    os.environ['PYTHONUNBUFFERED'] = '1'
    LOGS.mkdir(exist_ok=True)
    paths = import_closure()
    print(f'Checking source integrity and proof tokens in {len(paths)} local modules.', flush=True)
    initial_hashes = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    for path in paths:
        code = lean_code(path.read_text())
        bad = re.search(r'\b(sorry|admit|axiom|native_decide)\b', code)
        if bad:
            line = code[:bad.start()].count('\n') + 1
            raise RuntimeError(f'Unacceptable proof token {bad.group()} in {path}:{line}')
        if re.search(r'set_option\s+debug\.skipKernelTC\s+true', code):
            raise RuntimeError(f'Kernel-check bypass in {path}')
    count = source_integrity()
    versionlog = run('lean_version', ['env', 'lean', '--version'])
    version = next((line for line in versionlog.read_text().splitlines()
                    if line.startswith('Lean (version ')), '')
    if 'version 4.34.0' not in version:
        raise RuntimeError(f'Unexpected Lean version: {version}')
    manifest = json.loads((LEAN/'lake-manifest.json').read_text())
    mathlib = next(x for x in manifest['packages'] if x['name'] == 'mathlib')
    expected = '5ed2965256430c3649e86755f9576b54eca72435'
    if mathlib['rev'] != expected:
        raise RuntimeError('Mathlib revision mismatch')
    dependency_revisions = {}
    for package in manifest['packages']:
        if package['type'] != 'git':
            raise RuntimeError(f'Unexpected dependency type: {package["name"]}')
        checkout = LEAN / manifest['packagesDir'] / package['name']
        revision = subprocess.check_output(
            ['git', '-C', str(checkout), 'rev-parse', 'HEAD'], text=True).strip()
        if revision != package['rev']:
            raise RuntimeError(f'Actual dependency checkout differs from lock: {package["name"]}')
        dirty = subprocess.check_output(
            ['git', '-C', str(checkout), 'status', '--porcelain', '--untracked-files=no'],
            text=True).strip()
        if dirty:
            raise RuntimeError(f'Tracked dependency sources modified: {package["name"]}')
        dependency_revisions[package['name']] = revision
        print(f'PASS dependency {package["name"]}: {revision}', flush=True)
    run('lean_build', ['build'])
    axlog = run('project_axioms', ['env', 'lean', 'Erdos513/AxiomAudit.lean'])
    match = re.search(r'PASS: audited (\d+) imported project theorem declarations\.', axlog.read_text())
    if not match:
        raise RuntimeError('Axiom audit did not report a successful complete project scan')
    sharp_proved = ('PASS: full sharp target proved by Erdos513.sharpMaximumTermTheorem'
                    in axlog.read_text())
    if paths != import_closure() or any(
        hashlib.sha256(p.read_bytes()).hexdigest() != initial_hashes[p] for p in paths
    ):
        raise RuntimeError('Imported sources changed during verification; rebuild the stable snapshot')
    report = {
        'timestamp_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'lean_version': version,
        'mathlib_commit': expected,
        'verified_dependency_checkouts': dependency_revisions,
        'original_source_files_checked_in_each_copy': count,
        'imported_local_modules': len(paths),
        'imported_project_theorem_declarations_audited': int(match.group(1)),
        'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'component_build_passed': True,
        'full_sharp_target_proved': sharp_proved,
        'prize_submission_sent': False,
        'modules': [{'path': str(p.relative_to(ROOT)),
                     'sha256': initial_hashes[p]}
                    for p in paths]
    }
    (ROOT/'notes/build_verification.json').write_text(json.dumps(report, indent=2)+'\n')
    print(f'Verified {len(paths)} local modules and {match.group(1)} theorem declarations.')
    if sharp_proved:
        print('The full sharp target is proved: Erdos513.sharpMaximumTermTheorem.')
    else:
        print('The full sharp target remains unproved; this is not a submission-ready build.')


if __name__ == '__main__':
    main()
