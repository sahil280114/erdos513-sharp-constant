#!/usr/bin/env python3
"""Propose exact A6--A8 certificates; every emitted assertion needs Lean checking."""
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
    'a678_prototype', Path(__file__).with_name('prototype_arithmetic_a678.py'))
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
    parser.add_argument('--stage', choices=['A6', 'A7', 'A8'], default='A6')
    args = parser.parse_args()
    stage = args.stage
    namespace = f'Erdos513.Certificates.Arithmetic{stage}Data'
    source = ROOT / 'references/original/source/anc/A-arithmetic-windows.json'
    parts = json.loads(source.read_text())[stage]
    rows, moments, masses, leaves, roots, covers = [], [], [], [], [], []
    source_count = 0
    for partno, part in enumerate(parts):
        offset = len(rows)
        logging.info('%s part %d: %d row tables and %d source rectangles',
                     stage, partno, len(part['weights']), len(part['covers']))
        for rr in part['weights']:
            rows.append(rr)
            moments.append({(g, n): b.moment(rr, g, n)
                            for g in range(4) for n in range(-9, 10)})
            total = sum(r[1] for r in rr)
            masses.append([Q(sum(r[1] for r in rr if r[0] == g), total)
                           for g in range(4)])
            logging.debug('Computed exact proposed intervals for row table %d', len(rows)-1)
        root = tuple(map(Q, part['root']))
        ids = []
        for record in part['covers']:
            if stage == 'A7':
                box = (root[0], root[1], Q(record[0]), Q(record[1]))
                row = offset + record[2]
            else:
                box = tuple(map(Q, record[:4]))
                row = offset + record[4]
            source_count += 1
            refined = p.refine(moments[row], masses[row][3], box)
            for subbox, witnesses, lower, depth in refined:
                ids.append(len(leaves))
                leaves.append(dict(box=subbox, rows=row, roots=witnesses,
                                   lower=lower, depth=depth))
            logging.debug('Source rectangle %d -> %d checked proposals (%d total)',
                          source_count, len(refined), len(leaves))
        roots.append(root)
        covers.append(a.cover_tree(root, ids, [leaf['box'] for leaf in leaves]))

    def header(imports):
        return '\n'.join('import '+module for module in imports) + f'''

/- Original {stage} rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace {namespace}
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

'''

    modules, moment_modules = [], []
    for batch, start in enumerate(range(0, len(rows), 8)):
        name = f'Arithmetic{stage}Moments{batch:02d}'
        imports = ['Erdos513.Certificates.ArithmeticA6Certificate'] if batch == 0 else [
            'Erdos513.Certificates.'+moment_modules[-1]]
        text = header(imports)
        for i in range(start, min(start+8, len(rows))):
            text += f'def momentData{i:04d} : MomentData {a.E} 4 where\n'
            text += '  rows := ['+','.join(b.rowstr(r) for r in rows[i])+']\n'
            text += '  intervals := ['+','.join(a.cstr(moments[i][g, n])
                        for g in range(4) for n in range(-9, 10))+']\n'
            text += '  masses := ['+','.join(a.qstr(q) for q in masses[i])+']\n'
            text += '  valid := by unfold ArithmeticGroupedMoments.Valid; decide +kernel\n'
            text += '  exact_moments := by decide +kernel\n'
            text += '  exact_masses := by decide +kernel\n\n'
        text += f'end {namespace}\n'
        (OUT/(name+'.lean')).write_text(text)
        moment_modules.append(name)
        modules.append(name)
        logging.info('Wrote %s', name)

    leaf_modules = []
    for batch, start in enumerate(range(0, len(leaves), 64)):
        name = f'Arithmetic{stage}Leaves{batch:02d}'
        indices = range(start, min(start+64, len(leaves)))
        relevant = sorted({leaves[i]['rows']//8 for i in indices})
        text = header(['Erdos513.Certificates.'+moment_modules[k] for k in relevant])
        for i in indices:
            leaf = leaves[i]
            text += f'def leaf{i:04d} : Leaf {a.E} where\n'
            text += '  rectangle := '+a.rectstr(leaf['box'])+'\n'
            text += f'  data := momentData{leaf["rows"]:04d}\n'
            text += '  roots := !['+','.join(map(str, leaf['roots']))+']\n'
            text += '  phase_lower := by decide +kernel\n'
            text += '  phase_upper := by decide +kernel\n'
            text += '  accepted := by decide +kernel\n\n'
        text += f'end {namespace}\n'
        (OUT/(name+'.lean')).write_text(text)
        leaf_modules.append(name)
        modules.append(name)
        logging.info('Wrote %s', name)

    text = header(['Erdos513.Certificates.'+name for name in leaf_modules])
    text += 'open IntervalKernel.Annotated\n\n'
    text += f'def leafTable : Table (Leaf {a.E}) :=\n'+b.table(
        [f'leaf{i:04d}' for i in range(len(leaves))])+'\n\n'
    text += f'def leaves (i : Fin {len(leaves)}) : Leaf {a.E} := leafTable.get leaf0000 i.val\n\n'
    text += f'def rectangles (i : Fin {len(leaves)}) : ArithmeticA1Checker.Rectangle := (leaves i).rectangle\n\n'
    for j, (root, tree) in enumerate(zip(roots, covers)):
        text += f'def root{j} : ArithmeticA1Checker.Rectangle := '+a.rectstr(root)+'\n\n'
        text += f'def cover{j} : ArithmeticRectangleCover.Tree {len(leaves)} :=\n'+a.emit_tree(tree)+'\n\n'
        text += f'theorem cover{j}_checked : cover{j}.check rectangles root{j}=true := by decide +kernel\n\n'
    text += f'end {namespace}\n'
    name = f'Arithmetic{stage}Data'
    (OUT/(name+'.lean')).write_text(text)
    modules.append(name)
    logging.info('Wrote complete %s cover proposal', stage)

    text = f'''/- Complete original {stage} exclusion, with actual row semantics. -/
import Erdos513.Certificates.Arithmetic{stage}Data

namespace Erdos513.Certificates.Arithmetic{stage}
open Arithmetic{stage}Data

'''
    for j in range(len(roots)):
        text += f'''theorem exists_rows_lower_gt_{j} (x t : ℝ) (h : root{j}.Contains x t) :
    ∃ rows : List ArithmeticRows.Row, Erdos513.ArithmeticA6.Valid rows ∧
      Erdos513.ArithmeticA6.cap<Erdos513.ArithmeticA6.rowLower rows x t := by
  obtain ⟨i,hi⟩ := cover{j}.check_sound rectangles root{j} cover{j}_checked x t h
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows {a.E},(leaves i).lower_gt {a.E} x t hi⟩

'''
    text += f'end Erdos513.Certificates.Arithmetic{stage}\n'
    name = f'Arithmetic{stage}'
    (OUT/(name+'.lean')).write_text(text)
    modules.append(name)
    data = ROOT / ('data/arithmetic_'+stage.lower())
    data.mkdir(parents=True, exist_ok=True)
    meta = dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                scale_exponent=a.E, row_tables=len(rows), source_leaves=source_count,
                leaves=len(leaves), maximum_refinement_depth=max(l['depth'] for l in leaves),
                minimum_margin_lower=str(Q(min(l['lower'] for l in leaves), a.S)),
                status='proposed witnesses; Lean build required')
    (data/'manifest.json').write_text(json.dumps(meta, indent=2)+'\n')
    (data/'build_modules.json').write_text(json.dumps(modules, indent=2)+'\n')
    logging.info('DONE %s', json.dumps(meta))


if __name__ == '__main__':
    main()
