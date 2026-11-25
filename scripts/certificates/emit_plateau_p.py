#!/usr/bin/env python3
"""Emit a complete covered-domain contradiction for the radial Schur test P."""
from pathlib import Path
from tempfile import TemporaryDirectory
import importlib.util
import json

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'lean/Erdos513/Certificates'


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    return m


base=load('plateau_p_base',ROOT/'scripts/certificates/emit_spectral_lean.py')
angular=load('plateau_p_angular',ROOT/'scripts/certificates/emit_theta_angular.py')
G=json.loads((ROOT/'data/plateau_p/graph.json').read_text())
C=json.loads((ROOT/'data/plateau_p/cover.json').read_text())
N=len(C['leaves']);M=len(G['nodes']);NS='Erdos513.Certificates.PlateauP'


def header(imports):
    return '\n'.join('import '+x for x in imports)+f'''

/-! Exact covered-domain certificate for Section 6's radial Schur test P.
The generated data are untrusted; all finite acceptance claims are checked
by the kernel, and the complete rectangular cover is proved explicitly. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace {NS}
open Erdos513.Certificates.IntervalKernel

'''


def emit_data():
    L=[header(['Erdos513.Certificates.IntervalAnnotatedDAG','Erdos513.PlateauPFormulas'])]
    nodes=[]
    for node in G['nodes']:
        args=node['args']+([node['witness']]if'witness'in node else[])
        nodes.append('(some (.'+node['op']+' '+' '.join(base.integer(a)for a in args)+'))')
    L+=['def graphTable : Annotated.Table (Option Instr) :=',base.balanced_table(nodes),
        f'\ndef graph : Annotated.Graph := ⟨{M},graphTable.get none⟩',
        f'theorem graph_size : graph.size = {M} := by decide\n',
        'def testNodes : Array ℕ := #['+', '.join(map(str,G['outputs']))+']\n',
        'def outputFor (kind : Fin 5) : List ℕ :=',
        '  if kind = 4 then ['+', '.join(map(str,G['outputs'][4:]))+'] else [(testNodes[kind.val]?).getD 0]\n',
        'def rejectKinds : Array (Fin 5) := #['+', '.join('⟨'+str(x['kind'])+',by decide⟩'for x in C['leaves'])+']',
        f'def rejectKind (k : Fin {N}) : Fin 5 := (rejectKinds[k.val]?).getD 0',
        f'def outputs (k : Fin {N}) : List ℕ := outputFor (rejectKind k)\n',
        'def allRanges : Array ((ℚ × ℚ) × (ℚ × ℚ)) := #[',
        ',\n'.join('  (('+base.rat(x['ranges'][0][0])+','+base.rat(x['ranges'][0][1])+'),('+base.rat(x['ranges'][1][0])+','+base.rat(x['ranges'][1][1])+'))'for x in C['leaves']),']\n',
        f'def range (k : Fin {N}) : (ℚ × ℚ) × (ℚ × ℚ) := (allRanges[k.val]?).getD ((0,0),(0,0))\n',
        'def allInputs : Array (Array RE) := #[',
        ',\n'.join('  #['+', '.join(base.enclosure(v)for v in x['inputs'])+']'for x in C['leaves']),']\n',
        'def allWitnesses : Array RE := #['+', '.join(base.enclosure(v)for v in C['leaves'][0]['witnesses'])+']\n',
        f'def inputs (k : Fin {N}) (i : ℕ) : RE :=',
        '  if i < 2 then intervalRead 60 ((allInputs[k.val]?).getD #[]) i else RE.ofInt 60 0',
        'def witnesses : ℕ → RE := intervalRead 60 allWitnesses\n',
        'def allValues : Array (Annotated.Table RE) := #[']
    assert all(x['witnesses']==C['leaves'][0]['witnesses']for x in C['leaves'])
    L += [',\n'.join(base.balanced_table([base.enclosure(v)for v in x['values']])for x in C['leaves']),']\n',
          f'def values (k : Fin {N}) : ℕ → RE :=',
          '  ((allValues[k.val]?).getD (.leaf (RE.ofInt 60 0))).get (RE.ofInt 60 0)\n',
          f'def inputRange (k : Fin {N}) (i : Fin 2) : ℚ × ℚ := if i = 0 then (range k).1 else (range k).2\n',
          'noncomputable def environment (c u : ℝ) (i : ℕ) : ℝ := if i = 0 then c else if i = 1 then u else 0\n',
          f'def WithinLeaf (k : Fin {N}) (c u : ℝ) : Prop :=',
          '  (((range k).1.1:ℝ) ≤ c ∧ c ≤ ((range k).1.2:ℝ)) ∧',
          '    (((range k).2.1:ℝ) ≤ u ∧ u ≤ ((range k).2.2:ℝ))\n',f'end {NS}']
    (OUT/'PlateauPData.lean').write_text('\n'.join(L)+'\n')


def emit_checks():
    L=[header(['Erdos513.Certificates.PlateauPData','Erdos513.Certificates.IntervalBox']),f'''
theorem input_ranges_checked : ∀ k : Fin {N}, ∀ i : Fin 2,
    (inputs k i).ratRangeCheck 60 (inputRange k i).1 (inputRange k i).2 = true := by
  decide +kernel

theorem all_ranges_checked : ∀ k : Fin {N},
    Annotated.checkRange 60 (inputs k) witnesses graph (values k) 0 {M} = true := by
  decide +kernel

theorem all_outputs_checked : ∀ k : Fin {N},
    (outputs k).all (fun i => decide (i < graph.size ∧ 0 < (values k i).lower)) = true := by
  decide +kernel

theorem all_nodes_checked (k : Fin {N}) (i : ℕ) (hi : i < graph.size) :
    Annotated.checkNode 60 (inputs k) witnesses graph (values k) i = true := by
  exact Annotated.checkRange_sound 60 _ _ graph (values k) 0 {M}
    (all_ranges_checked k) i (by omega) (by simpa [graph_size] using hi)

theorem leaf_input_enclosures (k : Fin {N}) (c u : ℝ) (h : WithinLeaf k c u) :
    ∀ i, (inputs k i).Encl 60 (environment c u i) := by
  intro i
  by_cases hi : i < 2
  · have hr : ((inputRange k ⟨i,hi⟩).1:ℝ) ≤ environment c u i ∧
        environment c u i ≤ ((inputRange k ⟨i,hi⟩).2:ℝ) := by
      interval_cases i
      · simpa [inputRange,environment] using h.1
      · simpa [inputRange,environment] using h.2
    exact RE.ratRangeCheck_sound 60 _ _ _ (input_ranges_checked k ⟨i,hi⟩) _ hr.1 hr.2
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simpa [inputs,hi,environment,h0,h1] using RE.ofInt_encl 60 0

theorem positive_in_leaf (k : Fin {N}) (c u : ℝ) (h : WithinLeaf k c u)
    (i : ℕ) (hi : i ∈ outputs k) : 0 < Annotated.value graph (environment c u) i := by
  have hp := List.all_eq_true.mp (all_outputs_checked k) i hi
  have hp' : i < graph.size ∧ 0 < (values k i).lower := by
    simpa only [decide_eq_true_eq] using hp
  exact Annotated.positive_of_check 60 (inputs k) witnesses graph (values k)
    (environment c u) (leaf_input_enclosures k c u h) (all_nodes_checked k) i hp'.1 hp'.2

end {NS}
''']
    (OUT/'PlateauPChecks.lean').write_text('\n'.join(L))
    with TemporaryDirectory() as tmp:
        angular.G,angular.NS,angular.OUT,angular.header=G,NS,Path(tmp),header
        angular.emit_nodes()
        (OUT/'PlateauPNodes.lean').write_text((Path(tmp)/'ThetaAngularNodes.lean').read_text().replace('ThetaAngularData','PlateauPData'))


def emit_cover():
    L=[header(['Erdos513.Certificates.PlateauPData']),
       'theorem cover (c u : ℝ) (hc : c ∈ Set.Icc (-1:ℝ) 0) (hu : u ∈ Set.Icc (-1:ℝ) 1) :',
       f'    ∃ k : Fin {N}, WithinLeaf k c u := by']
    def visit(node,indent,depth):
        if'leaf'in node:
            j=node['leaf']
            L.extend([indent+f'refine ⟨⟨{j},by decide⟩,?_⟩',
                      indent+'norm_num [WithinLeaf,range,allRanges]',
                      indent+'constructor <;> constructor <;> linarith [hc.1,hc.2,hu.1,hu.2]'])
            return
        variable=['c','u'][node['axis']]
        L.append(indent+f'by_cases h{depth} : {variable} ≤ ({base.rat(node["mid"])}:ℝ)')
        for side in ['left','right']:
            L.append(indent+'·')
            visit(node[side],indent+'  ',depth+1)
    visit(C['tree'],'  ',0)
    L += ['',f'end {NS}']
    (OUT/'PlateauPCover.lean').write_text('\n'.join(L)+'\n')


def emit_identity():
    L=[header(['Erdos513.Certificates.PlateauPNodes']),
       'open Erdos513.PlateauP\nset_option linter.unusedSimpArgs false\n']
    rhs=['(xi c)^2-1','c2 c-u-allowance c','u-c2 c-allowance c','-remainder c u',
         'linearTest u','(linearTest u)^2-cutoff^3*remainder c u/(1-cutoff)']
    def deps(index):
        todo=[index];seen=set()
        while todo:
            i=todo.pop()
            if i in seen:continue
            seen.add(i);node=G['nodes'][i]
            if node['op']in['neg','inv','pow']:todo.append(node['args'][0])
            elif node['op']in['add','mul']:todo.extend(node['args'])
        return [f'graph_node_{i}'for i in sorted(seen,reverse=True)]
    for j,i in enumerate(G['outputs']):
        L += [f'theorem test_identity_{j} (c u : ℝ) :',
              f'    Annotated.value graph (environment c u) {i} = {rhs[j]} := by',
              '  simp only ['+', '.join(deps(i))+']',
              '  norm_num [environment,xi,c2,allowance,remainder,linearTest,cutoff,r0,s0,schurL,a0,cap]',
              '  <;> ring\n']
    L += [f'end {NS}']
    (OUT/'PlateauPIdentity.lean').write_text('\n'.join(L)+'\n')


def emit_final():
    L=[header(['Erdos513.Certificates.PlateauPChecks','Erdos513.Certificates.PlateauPCover','Erdos513.Certificates.PlateauPIdentity']),
       'open Erdos513.PlateauP\n',
       f'theorem impossible_in_leaf (k : Fin {N}) (c u : ℝ) (hc : WithinLeaf k c u)',
       '    (h : Necessary c u) : False := by',
       '  generalize hk : rejectKind k = kind', '  fin_cases kind']
    for kind in range(5):
        i=G['outputs'][kind]
        L += [f'  · have hp := positive_in_leaf k c u hc {i} (by simp [outputs,outputFor,hk,testNodes])',
              f'    rw [test_identity_{kind}] at hp']
        if kind==0:L += ['    linarith [h.xi_sq]']
        elif kind==1:L += ['    linarith [(abs_le.mp h.schur).1]']
        elif kind==2:L += ['    linarith [(abs_le.mp h.schur).2]']
        elif kind==3:L += ['    linarith [h.energy]']
        else:
            L += [f'    have hq := positive_in_leaf k c u hc {G["outputs"][5]} (by simp [outputs,outputFor,hk,testNodes])',
                  '    rw [test_identity_5] at hq', '    rcases h.transport with ht | ht <;> linarith']
    L += ['','/-- The full numerical necessary conditions in the radial test are inconsistent.',
          'The proof covers every point of the complete original coefficient rectangle. -/',
          'theorem necessary_impossible (c u : ℝ) (hc : c ∈ Set.Icc (-1:ℝ) 0)',
          '    (hu : u ∈ Set.Icc (-1:ℝ) 1) (h : Necessary c u) : False := by',
          '  obtain ⟨k,hk⟩ := cover c u hc hu', '  exact impossible_in_leaf k c u hk h\n',
          'theorem explicit_inequalities_impossible (c u : ℝ)',
          '    (hc : c ∈ Set.Icc (-1:ℝ) 0) (hu : u ∈ Set.Icc (-1:ℝ) 1)',
          '    (hxi : (xi c)^2 ≤ 1) (hschur : |u-c2 c| ≤ allowance c)',
          '    (henergy : 0 ≤ remainder c u)',
          '    (htransport : linearTest u ≤ 0 ∨ (linearTest u)^2 ≤ cutoff^3*remainder c u/(1-cutoff)) :',
          '    False := necessary_impossible c u hc hu ⟨hxi,hschur,henergy,htransport⟩\n',
          'theorem square_root_inequalities_impossible (c u : ℝ)',
          '    (hc : c ∈ Set.Icc (-1:ℝ) 0) (hu : u ∈ Set.Icc (-1:ℝ) 1)',
          '    (hxi : (xi c)^2 ≤ 1) (hschur : |u-c2 c| ≤ allowance c)',
          '    (henergy : 0 ≤ remainder c u)',
          '    (htransport : linearTest u ≤ Real.sqrt (cutoff^3*remainder c u/(1-cutoff))) :',
          '    False := necessary_impossible c u hc hu',
          '      ⟨hxi,hschur,henergy,transport_of_sqrt henergy htransport⟩\n',f'end {NS}']
    (OUT/'PlateauP.lean').write_text('\n'.join(L)+'\n')


def main():
    emit_data();emit_checks();emit_cover();emit_identity();emit_final()
    print(f'Emitted complete P cover: {N} leaves, {M} graph nodes.')


if __name__=='__main__':main()
