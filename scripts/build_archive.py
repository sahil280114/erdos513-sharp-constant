#!/usr/bin/env python3
"""Package the verified import closure, sources, correction and audit.

Unimported Lean work is retained under a clearly marked work-in-progress
directory, outside the verified Lean project. Caches and executables are excluded.
Run verify_project.py first. This archive is explicitly a partial-formalization
checkpoint until the full target has actually been proved.
"""
from pathlib import Path
import hashlib
import json
import re
import zipfile
from verify_project import ROOT, LEAN, import_closure, lean_code


def main():
    report = json.loads((ROOT/'notes/build_verification.json').read_text())
    closure = import_closure()
    expected = {x['path']:x['sha256'] for x in report['modules']}
    for p in closure:
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected.get(str(p.relative_to(ROOT))):
            raise RuntimeError(f'Verified source changed or is not verified: {p}')
    selected = set(closure)
    selected.add(LEAN/'Erdos513/AxiomAudit.lean')
    for p in (LEAN/'Erdos513').rglob('*Axiom*.lean'):
        imports = re.findall(r'^\s*import\s+(Erdos513(?:\.[A-Za-z0-9_]+)*)\s*$',
                             lean_code(p.read_text()), re.MULTILINE)
        if all(LEAN/(name.replace('.', '/')+'.lean') in selected for name in imports):
            selected.add(p)
    for name in ['lakefile.toml','lake-manifest.json','lean-toolchain','run_lake.py']:
        selected.add(LEAN/name)
    for name in ['README.md','ATTRIBUTION.md','LICENSE']:
        selected.add(ROOT/name)
    unimported = sorted(p for p in (LEAN/'Erdos513').rglob('*.lean') if p not in selected)
    wip_files = []
    for p in unimported:
        dest = ROOT/'work_in_progress'/'lean'/p.relative_to(LEAN)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(p.read_bytes())
        selected.add(dest)
        wip_files.append(str(dest.relative_to(ROOT)))
    wip_readme = ROOT/'work_in_progress'/'README.md'
    wip_readme.parent.mkdir(exist_ok=True)
    wip_readme.write_text(
        '# Unimported development sources\n\n'
        'These files preserve work outside the verified aggregate import closure. '
        'They are not included in the component-build or whole-project axiom-audit '
        'claims in `notes/build_verification.json`. Some may have passed individual '
        'builds; others may be unfinished. Consult their module notes and logs. '
        'Their inclusion preserves work and does not assert a proof of the full target.\n\n'
        + ('\n'.join('- `'+name+'`' for name in wip_files) if wip_files else
           'There are no unimported Lean sources in this snapshot.')+'\n')
    selected.add(wip_readme)
    for directory in ['LICENSES','references','correction','audit','notes','submission','scripts','data','logs']:
        for p in (ROOT/directory).rglob('*'):
            if not p.is_file() or p.is_symlink():continue
            rel=p.relative_to(ROOT)
            if '__pycache__' in rel.parts or p.suffix in ['.pyc','.so','.o','.olean','.ilean']:continue
            if p.name in ['check_plateau_matrices','package_manifest.json']:continue
            selected.add(p)
    files=[]
    snapshots={}
    for p in sorted(selected):
        data=p.read_bytes()
        snapshots[p]=data
        files.append({'path':str(p.relative_to(ROOT)),'bytes':len(data),
                      'sha256':hashlib.sha256(data).hexdigest()})
    manifest={'state':'incomplete_formalization_checkpoint','external_submission_sent':False,
              'verification_timestamp_utc':report['timestamp_utc'],
              'unimported_development_sources':wip_files,'files':files}
    mpath=ROOT/'package_manifest.json'
    mpath.write_text(json.dumps(manifest,indent=2)+'\n')
    selected.add(mpath)
    snapshots[mpath]=mpath.read_bytes()
    target=ROOT.parent/'erdos513_original_correction_lean_checkpoint.zip'
    with zipfile.ZipFile(target,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
        for p in sorted(selected):
            archive.writestr(str(Path('erdos513_original_correction_lean')/p.relative_to(ROOT)),
                             snapshots[p])
    with zipfile.ZipFile(target) as archive:
        if archive.testzip() is not None:raise RuntimeError('Archive integrity check failed')
    data=target.read_bytes()
    print(json.dumps({'path':str(target),'bytes':len(data),'files':len(selected),
                      'sha256':hashlib.sha256(data).hexdigest()},indent=2))


if __name__=='__main__':main()
