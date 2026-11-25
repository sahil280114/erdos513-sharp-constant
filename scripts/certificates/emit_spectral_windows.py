#!/usr/bin/env python3
"""Emit kernel-checkable data for the two angular-window certificates."""
from pathlib import Path
from fractions import Fraction as F
import importlib.util
import json

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'lean/Erdos513/Certificates'
spec=importlib.util.spec_from_file_location('window_base_emit',ROOT/'scripts/certificates/emit_spectral_lean.py')
base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base)
G=json.loads((ROOT/'data/spectral_windows/graph.json').read_text())
C=json.loads((ROOT/'data/spectral_windows/cover.json').read_text())
N=len(C['leaves']); M=len(G['nodes']); NS='Erdos513.Certificates.SpectralWindows'


def header(imports):
    return '\n'.join('import '+x for x in imports)+f'''

/-! Generated angular-window certificate data. The generator is untrusted;
all finite arithmetic and coverage claims are checked in Lean's kernel.
Source formulas: Section12 of Howe--Huffman--Kohlmeyer--Kruer. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace {NS}
open Erdos513.Certificates.IntervalKernel

'''


def emit_data():
    L=[header(['Erdos513.Certificates.SpectralData'])]
    nodes=[]
    for n in G['nodes'][2050:]:
        args=n['args']+([n['witness']]if 'witness'in n else[])
        nodes.append('(some (.'+n['op']+' '+' '.join(base.integer(a)for a in args)+'))')
    L+=['def extensionTable : Annotated.Table (Option Instr) :=',base.balanced_table(nodes),
        f'\ndef graph : Annotated.Graph := ⟨{M}, fun i => if i < 2050 then Spectral.graph.node i',
        '  else extensionTable.get none (i-2050)⟩\n',
        f'theorem graph_size : graph.size = {M} := by decide\n',
        'def outputs : List ℕ := ['+', '.join(map(str,G['outputs']))+']\n',
        'inductive Window | zero | interior deriving DecidableEq, Repr\n',
        'def windowRange : Window → ℚ × ℚ',
        '  | .zero => (391/400,1)', '  | .interior => (563/1000,713/1000)\n',
        'def curvatureBound : Window → ℚ | .zero => 6 | .interior => 14\n',
        'def leafKinds : Array Window := #['+', '.join('.zero'if x['kind']==0 else'.interior'for x in C['leaves'])+']\n',
        'def yRanges : Array (ℚ × ℚ) := #[',
        ',\n'.join('  ('+base.rat(x['y'][0])+', '+base.rat(x['y'][1])+')'for x in C['leaves']),']\n',
        'def normBounds : Array (ℚ × ℚ) := #[',
        ',\n'.join('  ('+base.rat(x['upper_norms'][0])+', '+base.rat(x['upper_norms'][1])+')'for x in C['leaves']),']\n',
        'def allInputs : Array (Array RE) := #[',
        ',\n'.join('  #['+', '.join(base.enclosure(v)for v in x['inputs'])+']'for x in C['leaves']),']\n',
        'def allWitnesses : Array (Array RE) := #[',
        ',\n'.join('  #['+', '.join(base.enclosure(v)for v in x['witnesses'])+']'for x in C['leaves']),']\n',
        f'def leafKind (k : Fin {N}) : Window := (leafKinds[k.val]?).getD .zero',
        f'def yRange (k : Fin {N}) : ℚ × ℚ := (yRanges[k.val]?).getD (0,0)',
        f'def upperNorms (k : Fin {N}) : ℚ × ℚ := (normBounds[k.val]?).getD (0,0)\n',
        f'def inputs (k : Fin {N}) (i : ℕ) : RE :=',
        '  if i < 37 then intervalRead 60 ((allInputs[k.val]?).getD #[]) i else RE.ofInt 60 0\n',
        f'def witnesses (k : Fin {N}) : ℕ → RE :=',
        '  intervalRead 60 ((allWitnesses[k.val]?).getD #[])\n',
        f'def inputRange (k : Fin {N}) (i : ℕ) : ℚ × ℚ :=',
        '  if i = 0 then (28010/100000,28040/100000) else',
        '  if i = 1 then (43450/100000,43472/100000) else',
        '  if i = 2 then (1,1) else if i = 3 then yRange k else',
        '  if i < 34 then (-(1/10^12),1/10^12) else',
        '  if i = 34 then ((upperNorms k).1,(upperNorms k).1) else',
        '  if i = 35 then ((upperNorms k).2,(upperNorms k).2) else',
        '  if i = 36 then (curvatureBound (leafKind k),curvatureBound (leafKind k)) else (0,0)\n',
        f'noncomputable def augment (env : ℕ → ℝ) (k : Fin {N}) (i : ℕ) : ℝ :=',
        '  if i = 34 then (upperNorms k).1 else if i = 35 then (upperNorms k).2 else',
        '  if i = 36 then curvatureBound (leafKind k) else env i\n',f'end {NS}']
    (OUT/'SpectralWindowData.lean').write_text('\n'.join(L)+'\n')


def emit_checks():
    blocks=(M+127)//128
    for j,leaf in enumerate(C['leaves']):
        L=[header(['Erdos513.Certificates.SpectralWindowData']),
           f'def valueTable{j:02} : Annotated.Table RE :=',
           base.balanced_table([base.enclosure(x)for x in leaf['values']]),
           f'\ndef values{j:02} : ℕ → RE := valueTable{j:02}.get (RE.ofInt 60 0)\n']
        for b in range(blocks):
            start,count=128*b,min(128,M-128*b)
            L +=[f'theorem leaf_{j:02}_block_{b:02} :',
                 f'    Annotated.checkRange 60 (inputs ⟨{j},by decide⟩)',
                 f'      (witnesses ⟨{j},by decide⟩) graph values{j:02} {start} {count} = true := by',
                 '  decide +kernel\n']
        L +=[f'theorem leaf_{j:02}_checked (i : ℕ) (hi : i < graph.size) :',
             f'    Annotated.checkNode 60 (inputs ⟨{j},by decide⟩)',
             f'      (witnesses ⟨{j},by decide⟩) graph values{j:02} i = true := by',
             '  rw [graph_size] at hi']
        for b in range(blocks):
            start,count=128*b,min(128,M-128*b)
            if b<blocks-1:
                L +=[f'  by_cases h{b} : i < {start+count}',
                     f'  · exact Annotated.checkRange_sound 60 _ _ graph values{j:02}',
                     f'      {start} {count} leaf_{j:02}_block_{b:02} i (by omega) (by omega)']
            else:
                L +=[f'  exact Annotated.checkRange_sound 60 _ _ graph values{j:02}',
                     f'    {start} {count} leaf_{j:02}_block_{b:02} i (by omega) (by omega)']
        L +=[f'\ntheorem leaf_{j:02}_outputs_positive :',
             f'    outputs.all (fun i => decide (i < graph.size ∧ 0 < (values{j:02} i).lower)) = true := by',
             '  decide +kernel\n',f'end {NS}']
        (OUT/f'SpectralWindowLeaf{j:02}.lean').write_text('\n'.join(L)+'\n')


def emit_cover():
    L=[header(['Erdos513.Certificates.SpectralWindowData','Erdos513.Certificates.IntervalBox']),
       f'def WithinLeaf (k : Fin {N}) (y : ℝ) : Prop :=',
       '  ((yRange k).1:ℝ) ≤ y ∧ y ≤ ((yRange k).2:ℝ)\n',
       f'theorem input_ranges_checked : ∀ k : Fin {N}, ∀ i : Fin 37,',
       '    (inputs k i).ratRangeCheck 60 (inputRange k i).1 (inputRange k i).2 = true := by',
       '  decide +kernel\n',
       'theorem cover (kind : Window) (y : ℝ)',
       '    (hy : ((windowRange kind).1:ℝ) ≤ y ∧ y ≤ ((windowRange kind).2:ℝ)) :',
       f'    ∃ k : Fin {N}, leafKind k = kind ∧ WithinLeaf k y := by',
       '  cases kind with']
    for kind,constructor in [(0,'zero'),(1,'interior')]:
        L +=[f'  | {constructor} =>','      norm_num [windowRange] at hy']
        leaves={x['path']:j for j,x in enumerate(C['leaves'])if x['kind']==kind}
        def visit(path,lo,hi,indent,depth):
            if path in leaves:
                j=leaves[path]
                L.extend([indent+f'refine ⟨⟨{j},by decide⟩,by decide,?_⟩',
                          indent+'norm_num [WithinLeaf,yRange,yRanges]',
                          indent+'exact ⟨by linarith [hy.1],by linarith [hy.2]⟩'])
                return
            mid=(lo+hi)/2
            L.append(indent+f'by_cases h{depth} : y ≤ ({base.rat(mid)}:ℝ)')
            for side in [0,1]:
                L.append(indent+'·')
                visit(path+str(side),lo if side==0 else mid,mid if side==0 else hi,indent+'  ',depth+1)
        visit('',F(C['windows'][kind][0]),F(C['windows'][kind][1]),'      ',0)
    L +=['',f'end {NS}']
    (OUT/'SpectralWindowCover.lean').write_text('\n'.join(L)+'\n')


def main():
    emit_data();emit_checks();emit_cover()
    print(f'Emitted {N} leaves with {M} instructions and37 input range checks each.')


if __name__=='__main__':main()
