#!/usr/bin/env python3
"""Emit untrusted Lean data and kernel-reduction certificates for the graph.

The input graph and proposed enclosures are generated independently by
generate_spectral_dag.py.  This emitter creates no axioms: every acceptance
claim is a theorem whose proof reduces the sound Lean checker in the kernel.
"""
from pathlib import Path
from fractions import Fraction
import json

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'lean/Erdos513/Certificates'
GRAPH = json.loads((ROOT / 'data/spectral/graph.json').read_text())
COVER = json.loads((ROOT / 'data/spectral/cover.json').read_text())
NS = 'Erdos513.Certificates.Spectral'


def integer(n):
    return str(n) if n >= 0 else f'({n})'


def enclosure(v):
    return f'⟨{integer(v[0])}, {v[1]}⟩'


def rat(s):
    x = Fraction(s)
    if x.denominator == 1:
        return integer(x.numerator)
    return f'({integer(x.numerator)} / {x.denominator})'


def header(imports):
    return '\n'.join('import ' + i for i in imports) + f'''

/-! Generated from the exact spectral graph and proposed interval witnesses.
Generator: scripts/certificates/emit_spectral_lean.py.  The generator is not
trusted; all finite acceptance claims below are checked by the Lean kernel.
The graph's connection with the manuscript's spectral formulas and analytic
tail quantities is a separate formalization obligation. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace {NS}
open Erdos513.Certificates.IntervalKernel

'''


def balanced_table(items, indent='  '):
    if len(items) == 1:
        return indent + f'(.leaf ({items[0]}))'
    cut = len(items) // 2
    return (indent + f'(.branch {cut}\n' +
            balanced_table(items[:cut], indent+'  ') + '\n' +
            balanced_table(items[cut:], indent+'  ') + ')')


def emit_data():
    lines = [header(['Erdos513.Certificates.IntervalAnnotatedDAG'])]
    nodes = []
    for j, node in enumerate(GRAPH['nodes']):
        args = node['args'] + ([node['witness']] if 'witness' in node else [])
        nodes.append('(some (.' + node['op'] + ' ' + ' '.join(integer(a) for a in args) + '))')
    lines += ['def graphTable : Annotated.Table (Option Instr) :=', balanced_table(nodes),
              '\ndef graph : Annotated.Graph := ⟨2050, graphTable.get none⟩\n',
              'theorem graph_size : graph.size = 2050 := by decide\n']
    lines += ['def outputs : List ℕ := [' + ', '.join(map(str, GRAPH['outputs'])) + ']\n']
    leaves = COVER['leaves']
    common = leaves[0]['inputs']
    for leaf in leaves:
        assert len(leaf['inputs']) == 32
        assert all(leaf['inputs'][j] == common[j] for j in range(32) if j not in (2, 3))
    assert all(v == common[4] for v in common[4:])
    lines += [f'def qBox : RE := {enclosure(common[0])}',
              f'def tBox : RE := {enclosure(common[1])}',
              f'def noiseBox : RE := {enclosure(common[4])}\n',
              'def makeInputs (x y : RE) (i : ℕ) : RE :=',
              '  if i = 0 then qBox else if i = 1 then tBox else',
              '  if i = 2 then x else if i = 3 then y else',
              '  if i < 32 then noiseBox else RE.ofInt 60 0\n']
    for name, ind in [('xBoxes', 2), ('yBoxes', 3)]:
        lines += [f'def {name} : Array RE := #[',
                  ',\n'.join('  ' + enclosure(leaf['inputs'][ind]) for leaf in leaves),
                  ']\n']
    for name, axis in [('xRanges', 'x'), ('yRanges', 'y')]:
        lines += [f'def {name} : Array (ℚ × ℚ) := #[',
                  ',\n'.join(f'  ({rat(leaf[axis][0])}, {rat(leaf[axis][1])})' for leaf in leaves),
                  ']\n']
    lines += ['def allWitnesses : Array (Array RE) := #[',
              ',\n'.join('  #[' + ', '.join(enclosure(v) for v in leaf['witnesses']) + ']'
                          for leaf in leaves), ']\n',
              'def inputs (k : Fin 42) : ℕ → RE :=',
              '  makeInputs (intervalRead 60 xBoxes k.val) (intervalRead 60 yBoxes k.val)\n',
              'def witnesses (k : Fin 42) : ℕ → RE :=',
              '  intervalRead 60 ((allWitnesses[k.val]?).getD #[])\n',
              f'end {NS}\n']
    (OUT / 'SpectralData.lean').write_text('\n'.join(lines))


def emit_checks():
    for old in OUT.glob('SpectralChecks[0-9].lean'):
        old.unlink()
    for j, leaf in enumerate(COVER['leaves']):
        lines = [header(['Erdos513.Certificates.SpectralData'])]
        assert len(leaf['values']) == 2050
        lines += [f'def valueTable{j:02} : Annotated.Table RE :=',
                  balanced_table([enclosure(v) for v in leaf['values']]),
                  f'\ndef values{j:02} : ℕ → RE := valueTable{j:02}.get (RE.ofInt 60 0)\n']
        for block in range(17):
            start, count = block * 128, min(128, 2050 - block * 128)
            lines += [f'theorem leaf_{j:02}_block_{block:02} :',
                      f'    Annotated.checkRange 60 (inputs ⟨{j}, by decide⟩)',
                      f'      (witnesses ⟨{j}, by decide⟩) graph values{j:02} {start} {count} = true := by',
                      '  decide +kernel\n']
        lines += [f'theorem leaf_{j:02}_checked (i : ℕ) (hi : i < graph.size) :',
                  f'    Annotated.checkNode 60 (inputs ⟨{j}, by decide⟩)',
                  f'      (witnesses ⟨{j}, by decide⟩) graph values{j:02} i = true := by',
                  '  rw [graph_size] at hi']
        for block in range(17):
            start, count = block * 128, min(128, 2050 - block * 128)
            if block < 16:
                lines += [f'  by_cases h{block} : i < {start + count}',
                          f'  · exact Annotated.checkRange_sound 60 _ _ graph values{j:02}',
                          f'      {start} {count} leaf_{j:02}_block_{block:02} i (by omega) (by omega)']
            else:
                lines += [f'  exact Annotated.checkRange_sound 60 _ _ graph values{j:02}',
                          f'    {start} {count} leaf_{j:02}_block_{block:02} i (by omega) (by omega)']
        lines += [f'\ntheorem leaf_{j:02}_outputs_positive :',
                  f'    outputs.all (fun i => decide (i < graph.size ∧',
                  f'      0 < (values{j:02} i).lower)) = true := by',
                  '  decide +kernel\n']
        lines += [f'end {NS}\n']
        (OUT / f'SpectralLeaf{j:02}.lean').write_text('\n'.join(lines))


def emit_cover():
    lines = [header(['Erdos513.Certificates.SpectralData',
                     'Erdos513.Certificates.IntervalBox'])]
    lines += ['''def xRange (k : Fin 42) : ℚ × ℚ := (xRanges[k.val]?).getD (0, 0)
def yRange (k : Fin 42) : ℚ × ℚ := (yRanges[k.val]?).getD (0, 0)

def WithinLeaf (k : Fin 42) (X y : ℝ) : Prop :=
  ((xRange k).1 : ℝ) ≤ X ∧ X ≤ ((xRange k).2 : ℝ) ∧
  ((yRange k).1 : ℝ) ≤ y ∧ y ≤ ((yRange k).2 : ℝ)

structure Domain (env : ℕ → ℝ) : Prop where
  qlo : 28010 / 100000 ≤ env 0
  qhi : env 0 ≤ 28040 / 100000
  tlo : 43450 / 100000 ≤ env 1
  thi : env 1 ≤ 43472 / 100000
  xlo : -1 ≤ env 2
  xhi : env 2 ≤ 1
  ylo : 633 / 1000 ≤ env 3
  yhi : env 3 ≤ 643 / 1000
  tails : ∀ i, 4 ≤ i → i < 32 → -(1 / 10^12 : ℝ) ≤ env i ∧ env i ≤ 1 / 10^12
  zero : ∀ i, 32 ≤ i → env i = 0

theorem q_range_checked : qBox.ratRangeCheck 60 (28010 / 100000) (28040 / 100000) = true := by
  decide +kernel

theorem t_range_checked : tBox.ratRangeCheck 60 (43450 / 100000) (43472 / 100000) = true := by
  decide +kernel

theorem noise_range_checked : noiseBox.ratRangeCheck 60 (-(1 / 10^12)) (1 / 10^12) = true := by
  decide +kernel

theorem leaf_ranges_checked : ∀ k : Fin 42,
    (intervalRead 60 xBoxes k.val).ratRangeCheck 60 (xRange k).1 (xRange k).2 = true ∧
    (intervalRead 60 yBoxes k.val).ratRangeCheck 60 (yRange k).1 (yRange k).2 = true := by
  decide +kernel

theorem leaf_input_enclosures (env : ℕ → ℝ) (hd : Domain env) (k : Fin 42)
    (hk : WithinLeaf k (env 2) (env 3)) : ∀ i, (inputs k i).Encl 60 (env i) := by
  intro i
  by_cases h0 : i = 0
  · subst i
    simpa [inputs, makeInputs] using
      RE.ratRangeCheck_sound 60 qBox _ _ q_range_checked (env 0)
        (by norm_num; linarith [hd.qlo]) (by norm_num; linarith [hd.qhi])
  by_cases h1 : i = 1
  · subst i
    simpa [inputs, makeInputs] using
      RE.ratRangeCheck_sound 60 tBox _ _ t_range_checked (env 1)
        (by norm_num; linarith [hd.tlo]) (by norm_num; linarith [hd.thi])
  by_cases h2 : i = 2
  · subst i
    simpa [inputs, makeInputs] using RE.ratRangeCheck_sound 60 _ _ _
      (leaf_ranges_checked k).1 (env 2) hk.1 hk.2.1
  by_cases h3 : i = 3
  · subst i
    simpa [inputs, makeInputs] using RE.ratRangeCheck_sound 60 _ _ _
      (leaf_ranges_checked k).2 (env 3) hk.2.2.1 hk.2.2.2
  by_cases hi : i < 32
  · have hh := hd.tails i (by omega) hi
    simpa [inputs, makeInputs, h0, h1, h2, h3, hi] using
      RE.ratRangeCheck_sound 60 noiseBox _ _ noise_range_checked (env i)
        (by norm_num; linarith [hh.1]) (by norm_num; linarith [hh.2])
  · have hz := hd.zero i (by omega)
    simpa [inputs, makeInputs, h0, h1, h2, h3, hi, hz] using RE.ofInt_encl 60 0

theorem cover (X y : ℝ) (hx : -1 ≤ X ∧ X ≤ 1)
    (hy : (633 / 1000 : ℝ) ≤ y ∧ y ≤ 643 / 1000) :
    ∃ k : Fin 42, WithinLeaf k X y := by''']

    leaves = {leaf['path']: j for j, leaf in enumerate(COVER['leaves'])}

    def visit(path, xb, yb, indent, depth):
        if path in leaves:
            j = leaves[path]
            lines.append(indent + f'refine ⟨⟨{j}, by decide⟩, ?_⟩')
            lines.append(indent + 'norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]')
            lines.append(indent + 'exact ⟨by linarith [hx.1], by linarith [hx.2],')
            lines.append(indent + '  by linarith [hy.1], by linarith [hy.2]⟩')
            return
        children = [p[len(path):len(path)+2] for p in leaves if p.startswith(path)]
        axis = children[0][0]
        assert all(c[0] == axis for c in children)
        interval = xb if axis == 'X' else yb
        midpoint = sum(interval) / 2
        variable = 'X' if axis == 'X' else 'y'
        lines.append(indent + f'by_cases h{depth} : {variable} ≤ ({rat(midpoint)} : ℝ)')
        for side in (0, 1):
            lines.append(indent + '·')
            new = (interval[0], midpoint) if side == 0 else (midpoint, interval[1])
            visit(path + axis + str(side), new if axis == 'X' else xb,
                  new if axis == 'Y' else yb, indent + '  ', depth+1)

    visit('', (Fraction(-1), Fraction(1)), (Fraction(633,1000), Fraction(643,1000)), '  ', 0)
    lines += [f'\nend {NS}\n']
    (OUT / 'SpectralCover.lean').write_text('\n'.join(lines))


def emit_aggregate():
    imports = ['Erdos513.Certificates.SpectralCover']
    imports += [f'Erdos513.Certificates.SpectralLeaf{j:02}' for j in range(42)]
    lines = [header(imports), 'def certifiedValues (k : Fin 42) : ℕ → RE :=',
             '  match k.val with']
    for j in range(41):
        lines.append(f'  | {j} => values{j:02}')
    lines += ['  | _ => values41\n',
              'theorem all_nodes_checked (k : Fin 42) (i : ℕ) (hi : i < graph.size) :',
              '    Annotated.checkNode 60 (inputs k) (witnesses k) graph (certifiedValues k) i = true := by',
              '  fin_cases k']
    for j in range(42):
        lines.append(f'  · exact leaf_{j:02}_checked i hi')
    lines += ['\ntheorem all_outputs_checked (k : Fin 42) :',
              '    outputs.all (fun i => decide (i < graph.size ∧',
              '      0 < (certifiedValues k i).lower)) = true := by',
              '  fin_cases k']
    for j in range(42):
        lines.append(f'  · exact leaf_{j:02}_outputs_positive')
    lines += ['''
theorem positive_in_leaf (env : ℕ → ℝ) (hd : Domain env) (k : Fin 42)
    (hk : WithinLeaf k (env 2) (env 3)) (i : ℕ) (hi : i ∈ outputs) :
    0 < Annotated.value graph env i := by
  have hp := List.all_eq_true.mp (all_outputs_checked k) i hi
  have hp' : i < graph.size ∧ 0 < (certifiedValues k i).lower := by
    simpa only [decide_eq_true_eq] using hp
  exact Annotated.positive_of_check 60 (inputs k) (witnesses k) graph
    (certifiedValues k) env (leaf_input_enclosures env hd k hk)
    (all_nodes_checked k) i hp'.1 hp'.2

/-- Every listed finite spectral test is strictly positive on the full real
parameter rectangle, allowing each of the 28 independent tail coordinates
any value in its stated interval. This is the exact graph-level result. -/
theorem positive_on_domain (env : ℕ → ℝ) (hd : Domain env) (i : ℕ)
    (hi : i ∈ outputs) : 0 < Annotated.value graph env i := by
  obtain ⟨k, hk⟩ := cover (env 2) (env 3) ⟨hd.xlo, hd.xhi⟩ ⟨hd.ylo, hd.yhi⟩
  exact positive_in_leaf env hd k hk i hi
''']
    conjunction = ' ∧\n    '.join(f'0 < Annotated.value graph env {i}' for i in GRAPH['outputs'])
    lines += ['theorem six_finite_tests_positive (env : ℕ → ℝ) (hd : Domain env) :',
              '    ' + conjunction + ' := by',
              '  refine ⟨' + ', '.join('?_ ' for _ in GRAPH['outputs']) + '⟩ <;>',
              '    apply positive_on_domain env hd <;> decide\n',
              f'end {NS}\n']
    (OUT / 'Spectral.lean').write_text('\n'.join(lines))


def main():
    assert GRAPH['scale_exponent'] == COVER['scale_exponent'] == 60
    assert len(GRAPH['nodes']) == 2050
    assert len(GRAPH['input_names']) == 32 and GRAPH['witness_count'] == 13
    assert len(GRAPH['outputs']) == 6
    assert COVER['leaf_count'] == len(COVER['leaves']) == 42
    emit_data()
    emit_checks()
    emit_cover()
    emit_aggregate()
    print(f'Emitted {len(GRAPH["nodes"])} instructions and 42 kernel-check claims.')


if __name__ == '__main__':
    main()
