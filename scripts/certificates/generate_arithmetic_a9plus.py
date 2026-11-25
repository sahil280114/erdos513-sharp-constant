#!/usr/bin/env python3
"""Propose A9--A11 proof data. Only a successful Lean build certifies it."""
from pathlib import Path
from fractions import Fraction as Q
import argparse
import hashlib
import importlib.util
import json
import logging
import os
import sys

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location(
    'a9plus_prototype', Path(__file__).with_name('prototype_arithmetic_a9plus.py'))
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
a, b = p.a, p.b
OUT = ROOT / 'lean/Erdos513/Certificates'


def main():
    sys.stdout.reconfigure(line_buffering=True, write_through=True)
    sys.stderr.reconfigure(line_buffering=True, write_through=True)
    os.environ['PYTHONUNBUFFERED'] = '1'
    logging.basicConfig(level=logging.DEBUG, stream=sys.stdout,
                        format='%(asctime)s %(levelname)s %(message)s')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', choices=['A9', 'A10', 'A11'], default='A9')
    args = parser.parse_args()
    stage = args.stage
    source = ROOT / 'references/original/source/anc/A-arithmetic-windows.json'
    parts = json.loads(source.read_text())[stage]
    modules, metadata, part_modules = [], [], []
    for partno, part in enumerate(parts):
        stem = f'Arithmetic{stage}Part{partno}'
        namespace = f'Erdos513.Certificates.{stem}Data'
        root = tuple(map(Q, part['root']))
        config = p.settings(stage, root)
        K = config[-1]
        window = f'ArithmeticWindowParameters.{stage.lower()}'
        geometry = f'ArithmeticWindowParameters.{stage.lower()}_geometry'
        if stage == 'A11':
            window = '('+window+' '+a.qstr(config[0])+')'
            geometry += ' '+a.qstr(config[0])+' (by decide +kernel) (by decide +kernel)'
        rows, moments, masses, leaves = part['weights'], [], [], []
        logging.info('%s part %d: proposing %d row tables', stage, partno, len(rows))
        for rr in rows:
            moments.append({(g, n): b.moment(rr, g, n)
                            for g in range(2*K) for n in range(-9, 10)})
            total = sum(r[1] for r in rr)
            masses.append([Q(sum(r[1] for r in rr if r[0] == g), total)
                           for g in range(2*K)])
        for i, record in enumerate(part['covers']):
            box = ((root[0], root[1], Q(record[0]), Q(record[1]))
                   if len(record) == 3 else tuple(map(Q, record[:4])))
            row = record[-1]
            refined = p.refine(config, moments[row], masses[row], box)
            for subbox, witnesses, lower, depth in refined:
                leaves.append(dict(box=subbox, rows=row, roots=witnesses,
                                   lower=lower, depth=depth))
            logging.debug('%s part %d rectangle %d/%d: %d leaves, cumulative=%d',
                          stage, partno, i+1, len(part['covers']), len(refined), len(leaves))
        tree = a.cover_tree(root, list(range(len(leaves))), [l['box'] for l in leaves])

        def header(imports):
            return '\n'.join('import '+module for module in imports) + f'''

/- Original {stage} rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace {namespace}
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

'''

        name = stem+'Moments'
        text = header(['Erdos513.Certificates.ArithmeticWindowCertificate',
                       'Erdos513.Certificates.ArithmeticWindowParameters'])
        text += f'def window : Erdos513.ArithmeticWindow.Window := {window}\n\n'
        text += f'theorem window_geometry : Erdos513.ArithmeticWindow.Geometry window := {geometry}\n\n'
        for i, rr in enumerate(rows):
            text += f'def momentData{i:04d} : MomentData {a.E} window.groups where\n'
            text += '  rows := ['+','.join(b.rowstr(r) for r in rr)+']\n'
            text += '  intervals := ['+','.join(a.cstr(moments[i][g, n])
                        for g in range(2*K) for n in range(-9, 10))+']\n'
            text += '  masses := ['+','.join(a.qstr(q) for q in masses[i])+']\n'
            text += '  valid := by unfold ArithmeticGroupedMoments.Valid; decide +kernel\n'
            text += '  exact_moments := by decide +kernel\n'
            text += '  exact_masses := by decide +kernel\n\n'
        text += f'end {namespace}\n'
        (OUT/(name+'.lean')).write_text(text)
        modules.append(name)
        moment_module = name
        logging.info('Wrote %s', name)
        leaf_modules = []
        for batch, start in enumerate(range(0, len(leaves), 32)):
            name = stem+f'Leaves{batch:02d}'
            text = header(['Erdos513.Certificates.'+moment_module])
            for i in range(start, min(start+32, len(leaves))):
                leaf = leaves[i]
                text += f'def leaf{i:04d} : Leaf {a.E} window where\n'
                text += '  rectangle := '+a.rectstr(leaf['box'])+'\n'
                text += f'  data := momentData{leaf["rows"]:04d}\n'
                text += '  roots := !['+','.join(map(str, leaf['roots']))+']\n'
                text += '  phase_lower := by decide +kernel\n'
                text += '  phase_upper := by decide +kernel\n'
                text += '  accepted := by decide +kernel\n\n'
            text += f'end {namespace}\n'
            (OUT/(name+'.lean')).write_text(text)
            modules.append(name)
            leaf_modules.append(name)
            logging.info('Wrote %s', name)
        text = header(['Erdos513.Certificates.'+name for name in leaf_modules])
        text += 'open IntervalKernel.Annotated\n\n'
        text += f'def leafTable : Table (Leaf {a.E} window) :=\n'+b.table(
            [f'leaf{i:04d}' for i in range(len(leaves))])+'\n\n'
        text += f'def leaves (i : Fin {len(leaves)}) : Leaf {a.E} window := leafTable.get leaf0000 i.val\n\n'
        text += f'def rectangles (i : Fin {len(leaves)}) : ArithmeticA1Checker.Rectangle := (leaves i).rectangle\n\n'
        text += 'def root : ArithmeticA1Checker.Rectangle := '+a.rectstr(root)+'\n\n'
        text += f'def cover : ArithmeticRectangleCover.Tree {len(leaves)} :=\n'+a.emit_tree(tree)+'\n\n'
        text += 'theorem cover_checked : cover.check rectangles root=true := by decide +kernel\n\n'
        text += f'end {namespace}\n'
        name = stem+'Data'
        (OUT/(name+'.lean')).write_text(text)
        modules.append(name)
        part_modules.append(name)
        metadata.append(dict(part=partno, row_tables=len(rows), source_leaves=len(part['covers']),
                             leaves=len(leaves), maximum_refinement_depth=max(l['depth'] for l in leaves),
                             minimum_margin_lower=str(Q(min(l['lower'] for l in leaves), a.S))))
        logging.info('Wrote complete part: %s', json.dumps(metadata[-1]))

    text = f'/- Complete original {stage} exclusion, with actual row semantics. -/\n'
    text += '\n'.join('import Erdos513.Certificates.'+name for name in part_modules)+'\n\n'
    text += f'namespace Erdos513.Certificates.Arithmetic{stage}\n\n'
    for j, name in enumerate(part_modules):
        text += f'''section
open {name}

theorem exists_rows_lower_gt_{j} (x t : ℝ) (h : root.Contains x t) :
    ∃ rows : List ArithmeticRows.Row, Erdos513.ArithmeticWindow.Valid window rows ∧
      Erdos513.ArithmeticWindow.cap<Erdos513.ArithmeticWindow.rowLower window rows x t := by
  obtain ⟨i,hi⟩ := cover.check_sound rectangles root cover_checked x t h
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows {a.E} window,
    (leaves i).lower_gt {a.E} window window_geometry x t hi⟩

end

'''
    text += f'end Erdos513.Certificates.Arithmetic{stage}\n'
    name = 'Arithmetic'+stage
    (OUT/(name+'.lean')).write_text(text)
    modules.append(name)
    data = ROOT/('data/arithmetic_'+stage.lower())
    data.mkdir(parents=True, exist_ok=True)
    manifest = dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                    scale_exponent=a.E, parts=metadata,
                    status='proposed witnesses; Lean build required')
    (data/'manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    (data/'build_modules.json').write_text(json.dumps(modules, indent=2)+'\n')
    logging.info('DONE %s: %d modules', stage, len(modules))


if __name__ == '__main__':
    main()
