#!/usr/bin/env python3
"""Generate proposed Table K Lean data in bounded compilation batches."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib
import importlib.util
import json
import logging

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('k_prototype', Path(__file__).with_name('prototype_arithmetic_k.py'))
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
a, b = p.a, p.b
OUT = ROOT/'lean/Erdos513/Certificates'
NS = 'Erdos513.Certificates.ArithmeticKData'


def header(imports):
    return '\n'.join('import Erdos513.Certificates.'+m for m in imports)+f'''

/- Original K rows and cover: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. AI-assisted witness generation.
All proof fields are checked in the Lean kernel. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace {NS}
open ArithmeticKCertificate ArithmeticGroupedMoments ArithmeticKCoefficients
open ArithmeticKBounds ArithmeticRows EndpointInterval RationalBoxCover

'''


def boxstr(box):
    return '⟨!['+','.join(a.qstr(x[0]) for x in box)+'],!['+','.join(a.qstr(x[1]) for x in box)+']⟩'


def sidefun(sides, formatter, default):
    lists = ['['+','.join(formatter(x) for x in side)+']' for side in sides]
    return f'fun s n => if s then {lists[1]}.getD n ({default}) else {lists[0]}.getD n ({default})'


def boxesstr(c):
    text = '{\n    base := '+a.cstr(c[0])+',\n    x := '+a.cstr(c[1])+',\n    y := '+a.cstr(c[2])
    for j, key in enumerate(('A', 'B', 'D', 'E')):
        ss = [[a.CZ]+[term[j] for term in side] for side in c[3]]
        text += ',\n    '+key+' := '+sidefun(ss, a.cstr, 'ComplexBox.ofInt 80 0')
    return text+' }'


def rootsstr(roots):
    fields = []
    for j, key in enumerate(('middle', 'far', 'whole')):
        ss = [[0]+[term[j] for term in side] for side in roots]
        fields.append(key+' := '+sidefun(ss, str, '0'))
    return '{\n    '+',\n    '.join(fields)+' }'


def cornerstr(roots):
    def rec(bits, depth):
        if depth == 4:
            idx = p.CORNERS.index(tuple(bits))
            rr = roots[idx]
            return '(if side then !['+','.join(str(rr[2*n+1]) for n in range(7))+'] else !['+','.join(str(rr[2*n]) for n in range(7))+'])'
        return '(if v '+str(depth)+' then '+rec(bits+[True], depth+1)+' else '+rec(bits+[False], depth+1)+')'
    return 'fun v side => '+rec([], 0)


def treestr(t):
    if isinstance(t, int):
        return f'(.leaf ⟨{t},by decide +kernel⟩)'
    axis, cut, left, right = t
    return f'(.split {axis} {a.qstr(cut)}\n {treestr(left)}\n {treestr(right)})'


def main():
    p.log_setup()
    source = ROOT/'references/original/source/anc/K-adjacent-pairs.json'
    raw = json.loads(source.read_text())
    modules, coeffs, row_modules = [], [], []
    for start in range(0, len(raw['weights']), 4):
        name = f'ArithmeticKRows{start//4:03d}'
        text = header(['ArithmeticKCertificate'])
        for ri in range(start, min(start+4, len(raw['weights']))):
            rows = raw['weights'][ri]
            mm = {(g, n): b.moment(rows, g, n) for g in range(9) for n in range(-9, 10)}
            total = sum(r[1] for r in rows)
            masses = [Q(sum(r[1] for r in rows if r[0] == g), total) for g in range(9)]
            coeff = p.coefficients(mm, masses)
            coeffs.append(coeff)
            row_modules.append(name)
            text += f'def momentData{ri:04d} : MomentData {a.E} 9 where\n'
            text += '  rows := ['+','.join(b.rowstr(r) for r in rows)+']\n'
            text += '  intervals := ['+','.join(a.cstr(mm[g, n]) for g in range(9) for n in range(-9, 10))+']\n'
            text += '  masses := ['+','.join(a.qstr(q) for q in masses)+']\n'
            text += '  valid := by unfold ArithmeticGroupedMoments.Valid; decide +kernel\n'
            text += '  exact_moments := by decide +kernel\n'
            text += '  exact_masses := by decide +kernel\n\n'
            text += f'def rowData{ri:04d} : RowData {a.E} where\n'
            text += f'  moments := momentData{ri:04d}\n'
            text += '  boxes := '+boxesstr(coeff)+'\n'
            text += '  exact_coefficients := by decide +kernel\n\n'
            logging.debug('Prepared original K row %d', ri)
        text += f'end {NS}\n'
        (OUT/(name+'.lean')).write_text(text)
        modules.append(name)
        logging.info('Wrote %s', name)
    tree, leaves = p.collect(raw['tree'])
    minimum = None
    leaf_modules = []
    counts = {'order': 0, 'disk': 0, 'comparison': 0}
    for start in range(0, len(leaves), 4):
        name = f'ArithmeticKLeaves{start//4:03d}'
        batch = leaves[start:start+4]
        imports = sorted(set(row_modules[entry-4] for entry, _ in batch if entry >= 4))
        text = header(imports or ['ArithmeticKCertificate'])
        for i in range(start, min(start+4, len(leaves))):
            entry, box = leaves[i]
            if entry < 4:
                case = 'order' if entry == -2 else 'disk'
                counts[case] += 1
                text += f'def leaf{i:04d} : CoverLeaf {a.E} :=\n  .{case} {boxstr(box)} (by decide +kernel)\n\n'
            else:
                roots, corners, margin, error = p.evaluate(coeffs[entry-4], box)
                if margin < 0:
                    raise RuntimeError(f'Cannot propose K leaf {i}: {margin}')
                minimum = margin if minimum is None else min(minimum, margin)
                counts['comparison'] += 1
                text += f'def comparison{i:04d} : Leaf {a.E} where\n'
                text += '  box := '+boxstr(box)+'\n'
                text += f'  data := rowData{entry-4:04d}\n'
                text += '  bounds := '+rootsstr(roots)+'\n'
                text += '  corners := '+cornerstr(corners)+'\n'
                text += '  accepted := by decide +kernel\n\n'
                text += f'def leaf{i:04d} : CoverLeaf {a.E} := .comparison comparison{i:04d}\n\n'
                logging.debug('Proposed comparison leaf %d: surplus=%s', i, float(Q(margin, a.S)))
        text += f'end {NS}\n'
        (OUT/(name+'.lean')).write_text(text)
        leaf_modules.append(name)
        modules.append(name)
        logging.info('Wrote %s', name)
    text = header(leaf_modules)
    text += 'open IntervalKernel.Annotated\n\n'
    text += f'def leafTable : Table (CoverLeaf {a.E}) :=\n'+b.table([f'leaf{i:04d}' for i in range(len(leaves))])+'\n\n'
    text += f'def leaves (i : Fin {len(leaves)}) : CoverLeaf {a.E} := leafTable.get leaf0000 i.val\n\n'
    text += f'def boxes (i : Fin {len(leaves)}) : Box 4 := (leaves i).box\n\n'
    text += 'def root : Box 4 := '+boxstr(((p.M,p.R),(p.TL,p.TH),(p.M,p.R),(p.TL,p.TH)))+'\n\n'
    text += f'def cover : Tree 4 {len(leaves)} :=\n'+treestr(tree)+'\n\n'
    text += 'theorem cover_checked : cover.check boxes root=true := by decide +kernel\n\n'
    text += '''theorem alternative (v : Fin 4 → ℝ) (hv : root.Contains v) (ho : v 0≤v 2) :
    (‖(v 0:ℂ)*chi (v 1)^2-LocalizationGeometry.center‖≤(1/40:ℝ) ∧
      ‖(v 2:ℂ)*chi (v 3)^2-LocalizationGeometry.center‖≤(1/40:ℝ)) ∨
    ∃ rows : List Row,ArithmeticPair.Valid rows ∧
      ArithmeticPair.cap<ArithmeticPair.rowLower rows (v 0) (v 1) (v 2) (v 3) := by
  obtain ⟨i,hi⟩ := cover.check_sound boxes root cover_checked v hv
  exact (leaves i).alternative v hi ho

'''
    text += f'end {NS}\n'
    (OUT/'ArithmeticKData.lean').write_text(text)
    modules.append('ArithmeticKData')
    directory = ROOT/'data/arithmetic_k'
    directory.mkdir(parents=True, exist_ok=True)
    manifest = dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                    row_tables=len(coeffs), leaves=len(leaves), counts=counts,
                    scale_exponent=a.E, minimum_proposed_surplus=str(Q(minimum, a.S)),
                    status='proposed witnesses; Lean build required')
    (directory/'manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    (directory/'build_modules.json').write_text(json.dumps(modules, indent=2)+'\n')
    logging.info('DONE proposed K data: %s', json.dumps(manifest))


if __name__ == '__main__':
    main()
