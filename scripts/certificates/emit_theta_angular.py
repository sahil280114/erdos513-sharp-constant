#!/usr/bin/env python3
"""Emit ordinary Lean proofs checking the seven Section 4 angular covers."""
from pathlib import Path
from fractions import Fraction as F
from tempfile import TemporaryDirectory
import importlib.util
import json

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'lean/Erdos513/Certificates'


def load(name, path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


base=load('angular_base_emitter',ROOT/'scripts/certificates/emit_spectral_lean.py')
window=load('angular_window_emitter',ROOT/'scripts/certificates/emit_spectral_windows.py')
G=json.loads((ROOT/'data/theta_angular/graph.json').read_text())
C=json.loads((ROOT/'data/theta_angular/cover.json').read_text())
N=len(C['leaves']); M=len(G['nodes']); NS='Erdos513.Certificates.ThetaAngular'


def header(imports):
    return '\n'.join('import '+i for i in imports)+f'''

/-! Section 4 angular-sign certificate. These proposed integer enclosures and
graph equations are checked by Lean's kernel; the generator is untrusted.
Original formulas: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace {NS}
open Erdos513.Certificates.IntervalKernel

'''


def emit_data():
    L=[header(['Erdos513.Certificates.IntervalAnnotatedDAG'])]
    nodes=[]
    for n in G['nodes']:
        args=n['args']+([n['witness']] if 'witness'in n else [])
        nodes.append('(some (.'+n['op']+' '+' '.join(base.integer(a) for a in args)+'))')
    L+=['def graphTable : Annotated.Table (Option Instr) :=',base.balanced_table(nodes),
        f'\ndef graph : Annotated.Graph := ⟨{M},graphTable.get none⟩\n',
        f'theorem graph_size : graph.size = {M} := by decide\n',
        'def outputs : List ℕ := ['+', '.join(map(str,G['outputs']))+']\n',
        'def regionRanges : Array (ℚ × ℚ) := #[',
        ',\n'.join('  ('+base.rat(r[1])+', '+base.rat(r[2])+')'for r in C['regions']),']\n',
        'def regionMultipliers : Array (ℚ × ℚ) := #[',
        ',\n'.join('  ('+str(r[3])+', '+str(r[4])+')'for r in C['regions']),']\n',
        'def regionRange (kind : Fin 7) : ℚ × ℚ := (regionRanges[kind.val]?).getD (0,0)',
        'def multipliers (kind : Fin 7) : ℚ × ℚ := (regionMultipliers[kind.val]?).getD (0,0)\n',
        'def leafKinds : Array (Fin 7) := #['+', '.join('⟨'+str(x['kind'])+',by decide⟩'for x in C['leaves'])+']\n',
        'def yRanges : Array (ℚ × ℚ) := #[',
        ',\n'.join('  ('+base.rat(x['y'][0])+', '+base.rat(x['y'][1])+')'for x in C['leaves']),']\n',
        'def allInputs : Array (Array RE) := #[',
        ',\n'.join('  #['+', '.join(base.enclosure(v)for v in x['inputs'])+']'for x in C['leaves']),']\n',
        'def allWitnesses : Array (Array RE) := #[',
        ',\n'.join('  #['+', '.join(base.enclosure(v)for v in x['witnesses'])+']'for x in C['leaves']),']\n',
        f'def leafKind (k : Fin {N}) : Fin 7 := (leafKinds[k.val]?).getD 0',
        f'def yRange (k : Fin {N}) : ℚ × ℚ := (yRanges[k.val]?).getD (0,0)\n',
        f'def inputs (k : Fin {N}) (i : ℕ) : RE :=',
        '  if i < 11 then intervalRead 60 ((allInputs[k.val]?).getD #[]) i else RE.ofInt 60 0\n',
        f'def witnesses (k : Fin {N}) : ℕ → RE := intervalRead 60 ((allWitnesses[k.val]?).getD #[])\n',
        f'def inputRange (k : Fin {N}) (i : ℕ) : ℚ × ℚ :=',
        '  if i = 0 then (28010/100000,28040/100000) else',
        '  if i = 1 then (43450/100000,43472/100000) else',
        '  if i = 2 then yRange k else if i < 9 then (-(1/10^8),1/10^8) else',
        '  if i = 9 then ((multipliers (leafKind k)).1,(multipliers (leafKind k)).1) else',
        '  if i = 10 then ((multipliers (leafKind k)).2,(multipliers (leafKind k)).2) else (0,0)\n',
        f'noncomputable def augment (env : ℕ → ℝ) (k : Fin {N}) (i : ℕ) : ℝ :=',
        '  if i = 9 then (multipliers (leafKind k)).1 else',
        '  if i = 10 then (multipliers (leafKind k)).2 else env i\n',f'end {NS}']
    (OUT/'ThetaAngularData.lean').write_text('\n'.join(L)+'\n')


def emit_checks():
    # Reuse the general node checker emitter in a temporary directory. The
    # preexisting window certificates are never overwritten by this program.
    with TemporaryDirectory() as tmp:
        window.G,window.C,window.N,window.M,window.NS=G,C,N,M,NS
        window.OUT=Path(tmp)
        window.header=header
        window.emit_checks()
        for p in Path(tmp).glob('SpectralWindowLeaf*.lean'):
            (OUT/p.name.replace('SpectralWindow','ThetaAngular')).write_text(
                p.read_text().replace('SpectralWindow','ThetaAngular'))


def emit_cover():
    L=[header(['Erdos513.Certificates.ThetaAngularData','Erdos513.Certificates.IntervalBox']),
       f'def WithinLeaf (k : Fin {N}) (y : ℝ) : Prop :=',
       '  ((yRange k).1:ℝ) ≤ y ∧ y ≤ ((yRange k).2:ℝ)\n',
       f'theorem input_ranges_checked : ∀ k : Fin {N}, ∀ i : Fin 11,',
       '    (inputs k i).ratRangeCheck 60 (inputRange k i).1 (inputRange k i).2 = true := by',
       '  decide +kernel\n',
       'theorem cover (kind : Fin 7) (y : ℝ)',
       '    (hy : ((regionRange kind).1:ℝ) ≤ y ∧ y ≤ ((regionRange kind).2:ℝ)) :',
       f'    ∃ k : Fin {N}, leafKind k = kind ∧ WithinLeaf k y := by',
       '  fin_cases kind']
    for kind,region in enumerate(C['regions']):
        L+=['  · norm_num [regionRange,regionRanges] at hy']
        leaves={x['path']:j for j,x in enumerate(C['leaves']) if x['kind']==kind}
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
        visit('',F(region[1]),F(region[2]),'    ',0)
    L+=['',f'end {NS}']
    (OUT/'ThetaAngularCover.lean').write_text('\n'.join(L)+'\n')


def emit_domain():
    source=(OUT/'SpectralWindowDomain.lean').read_text()
    # The proof pattern is generic. Use the explicit simpler angular domain.
    L=[header(['Erdos513.Certificates.ThetaAngularCover']),f'''
structure BaseDomain (env : ℕ → ℝ) : Prop where
  qlo : 28010/100000 ≤ env 0
  qhi : env 0 ≤ 28040/100000
  tlo : 43450/100000 ≤ env 1
  thi : env 1 ≤ 43472/100000
  tails : ∀ i, 3 ≤ i → i < 9 → -(1/10^8:ℝ) ≤ env i ∧ env i ≤ 1/10^8
  zero : ∀ i, 11 ≤ i → env i = 0

theorem range_membership (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin {N}) (hk : WithinLeaf k (env 2)) (i : ℕ) (hi : i < 11) :
    ((inputRange k i).1:ℝ) ≤ augment env k i ∧
      augment env k i ≤ ((inputRange k i).2:ℝ) := by
  by_cases h0 : i = 0
  · subst i
    norm_num [inputRange,augment]
    exact ⟨by linarith [hd.qlo],by linarith [hd.qhi]⟩
  by_cases h1 : i = 1
  · subst i
    norm_num [inputRange,augment]
    exact ⟨by linarith [hd.tlo],by linarith [hd.thi]⟩
  by_cases h2 : i = 2
  · subst i
    simpa [WithinLeaf,inputRange,augment] using hk
  by_cases hsmall : i < 9
  · have h := hd.tails i (by omega) hsmall
    have h9 : i ≠ 9 := by omega
    have h10 : i ≠ 10 := by omega
    norm_num [inputRange,augment,h0,h1,h2,hsmall,h9,h10]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  by_cases h9 : i = 9
  · subst i
    simp [inputRange,augment]
  have h10 : i = 10 := by omega
  subst i
  simp [inputRange,augment]

theorem leaf_input_enclosures (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin {N}) (hk : WithinLeaf k (env 2)) :
    ∀ i, (inputs k i).Encl 60 (augment env k i) := by
  intro i
  by_cases hi : i < 11
  · have h := range_membership env hd k hk i hi
    exact RE.ratRangeCheck_sound 60 (inputs k i) _ _
      (input_ranges_checked k ⟨i,hi⟩) (augment env k i) h.1 h.2
  · have h9 : i ≠ 9 := by omega
    have h10 : i ≠ 10 := by omega
    have hz := hd.zero i (by omega)
    simpa [inputs,hi,augment,h9,h10,hz] using RE.ofInt_encl 60 0

theorem region_subset_unit (kind : Fin 7) {{y : ℝ}}
    (hy : ((regionRange kind).1:ℝ) ≤ y ∧ y ≤ ((regionRange kind).2:ℝ)) :
    y ∈ Set.Icc (0:ℝ) 1 := by
  fin_cases kind <;> norm_num [regionRange,regionRanges] at hy <;>
    constructor <;> linarith [hy.1,hy.2]

end {NS}
''']
    (OUT/'ThetaAngularDomain.lean').write_text('\n'.join(L))


def emit_aggregate():
    L=[header(['Erdos513.Certificates.ThetaAngularDomain']+
              [f'Erdos513.Certificates.ThetaAngularLeaf{i:02}'for i in range(N)]),
       f'def certifiedValues (k : Fin {N}) : ℕ → RE :=\n  match k.val with']
    L += [f'  | {i if i<N-1 else "_"} => values{i:02}'for i in range(N)]
    L += [f'''
theorem all_nodes_checked (k : Fin {N}) (i : ℕ) (hi : i < graph.size) :
    Annotated.checkNode 60 (inputs k) (witnesses k) graph (certifiedValues k) i = true := by
  fin_cases k''']
    L += [f'  · exact leaf_{i:02}_checked i hi'for i in range(N)]
    L += [f'''
theorem all_outputs_checked (k : Fin {N}) :
    outputs.all (fun i => decide (i < graph.size ∧ 0 < (certifiedValues k i).lower)) = true := by
  fin_cases k''']
    L += [f'  · exact leaf_{i:02}_outputs_positive'for i in range(N)]
    L += [f'''
theorem positive_in_leaf (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin {N}) (hk : WithinLeaf k (env 2)) (i : ℕ) (hi : i ∈ outputs) :
    0 < Annotated.value graph (augment env k) i := by
  have h := List.all_eq_true.mp (all_outputs_checked k) i hi
  have hp : i < graph.size ∧ 0 < (certifiedValues k i).lower := by
    simpa only [decide_eq_true_eq] using h
  exact Annotated.positive_of_check 60 (inputs k) (witnesses k) graph
    (certifiedValues k) (augment env k) (leaf_input_enclosures env hd k hk)
    (all_nodes_checked k) i hp.1 hp.2

theorem finite_test_positive (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin {N}) (hk : WithinLeaf k (env 2)) :
    0 < Annotated.value graph (augment env k) {G['outputs'][0]} := by
  apply positive_in_leaf env hd k hk
  decide

end {NS}
''']
    (OUT/'ThetaAngularFinite.lean').write_text('\n'.join(L))


def emit_nodes():
    L=[header(['Erdos513.Certificates.ThetaAngularData'])]
    L += ['deriving instance DecidableEq for Instr\n']
    def val(i):return f'Annotated.value graph env {i}'
    for j,node in enumerate(G['nodes']):
        op=node['op'];a=node['args']
        if op=='input':rhs=f'env {a[0]}'
        elif op=='integer':rhs=f'({base.integer(a[0])} : ℝ)'
        elif op=='add':rhs=val(a[0])+' + '+val(a[1])
        elif op=='mul':rhs=val(a[0])+' * '+val(a[1])
        elif op=='neg':rhs='-'+val(a[0])
        elif op=='pow':rhs=val(a[0])+' ^ '+str(a[1])
        elif op=='inv':rhs='1 / '+val(a[0])
        else:raise ValueError(op)
        args=a+([node['witness']]if'witness'in node else[])
        ins='(.'+op+' '+' '.join(map(base.integer,args))+')'
        L += [f'theorem graph_node_{j} (env : ℕ → ℝ) :',
              f'    {val(j)} = {rhs} := by',
              f'  simpa [Instr.value] using Annotated.value_at graph env {j} {ins}',
              '    (by decide +kernel)', '    (by simp [Instr.refs])\n']
    L += [f'end {NS}']
    (OUT/'ThetaAngularNodes.lean').write_text('\n'.join(L)+'\n')


def emit_identity():
    L=[header(['Erdos513.Certificates.ThetaAngularNodes','Erdos513.ThetaAngularJets']),
       'open Erdos513.ThetaAngularJets\n',
       'set_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false\n',
       'noncomputable def inputCurvature (env : ℕ → ℝ) : ℂ := (env 0:ℂ)*Erdos513.Theta.arc (env 1)\n']
    known={}
    def dependencies(index,stops):
        todo=[index];visited=set();found=set()
        while todo:
            i=todo.pop()
            if i in stops:found.add(i);continue
            if i in visited:continue
            visited.add(i);node=G['nodes'][i]
            if node['op'] in ['neg','inv','pow']:todo.append(node['args'][0])
            elif node['op'] in ['add','mul']:todo.extend(node['args'])
        return ['graph_node_'+str(i) for i in sorted(visited,reverse=True)]+[stops[i] for i in sorted(found)]
    def simp(indices):return '  simp only ['+', '.join(indices)+']'
    for coord,i in [('re',17),('im',20)]:
        name=f'graph_curvature_{coord}'
        L += [f'theorem {name} (env : ℕ → ℝ) :',
              f'    Annotated.value graph env {i} = (inputCurvature env).{coord} := by',
              simp(dependencies(i,{})),
              '  simp [inputCurvature,Erdos513.Theta.arc,Complex.mul_re,Complex.mul_im]',
              '  ring\n']
        known[i]=name
    for n,pair in enumerate(G['powers']):
        for coord,i in zip(['re','im'],pair):
            name=f'graph_power_{n}_{coord}'
            L += [f'theorem {name} (env : ℕ → ℝ) :',
                  f'    Annotated.value graph env {i} = ((inputCurvature env)^{n}).{coord} := by']
            if n==0:
                L += [f'  simp [graph_node_{i}]\n']
            else:
                stops={17:'graph_curvature_re',20:'graph_curvature_im'}
                for co,j in zip(['re','im'],G['powers'][n-1]):stops[j]=f'graph_power_{n-1}_{co}'
                L += [f'  calc\n    _ = ((inputCurvature env)^{n-1}*inputCurvature env).{coord} := by',
                      '    '+simp(dependencies(i,stops)+['Complex.mul_re','Complex.mul_im','sub_eq_add_neg']),
                      '    _ = _ := by rw [← pow_succ]\n']
            known[i]=name
    for order,row in enumerate(G['polynomials']):
        fn=['Erdos513.Theta.oddCosine','first','second'][order]
        for n,i in enumerate(row):
            name=f'graph_poly_{order}_{n}'
            L += [f'theorem {name} (env : ℕ → ℝ) :',
                  f'    Annotated.value graph env {i} = {fn} {n} (env 2) := by',
                  simp(dependencies(i,{})),
                  '  simp only [Erdos513.Theta.oddCosine,first,second]',
                  '  <;> ring\n']
            if i not in (3,4):known[i]=name
    L += ['@[simp] theorem oddCosine_zero (y : ℝ) : Erdos513.Theta.oddCosine 0 y = 1 := rfl',
          '@[simp] theorem first_zero (y : ℝ) : first 0 y = 0 := rfl',
          '@[simp] theorem second_zero (y : ℝ) : second 0 y = 0 := rfl',
          '@[simp] theorem second_one (y : ℝ) : second 1 y = 0 := rfl\n']
    for order,pair in enumerate(G['finite']):
        for coord,i in zip(['re','im'],pair):
            name=f'graph_finite_{order}_{coord}'
            L += [f'theorem {name} (env : ℕ → ℝ) :',
                  f'    Annotated.value graph env {i} = (finitePart {order} (inputCurvature env) (env 2)).{coord} := by',
                  simp(dependencies(i,known)),
                  '  norm_num [finitePart,term,polynomial,Finset.sum_range_succ,Erdos513.Theta.triangular,',
                  '    Nat.choose,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]',
                  '  <;> ring\n']
    L += ['noncomputable def finiteInputRaw (order : Fin 3) (env : ℕ → ℝ) : ℂ :=',
          '  finitePart order (inputCurvature env) (env 2) + ⟨env (3+2*order.val),env (4+2*order.val)⟩\n']
    rawknown={}
    finiteknown={i:f'graph_finite_{o}_{c}'for o,pair in enumerate(G['finite'])for c,i in zip(['re','im'],pair)}
    for order,pair in enumerate(G['raw']):
        for coord,i in zip(['re','im'],pair):
            name=f'graph_raw_{order}_{coord}'
            L += [f'theorem {name} (env : ℕ → ℝ) :',
                  f'    Annotated.value graph env {i} = (finiteInputRaw {order} env).{coord} := by',
                  simp(dependencies(i,finiteknown)),
                  '  rfl\n']
            rawknown[i]=name
    L += ['noncomputable def finiteFirst (env : ℕ → ℝ) : ℝ :=',
          '  4*Complex.normSq (finiteInputRaw 0 env)+',
          '    8*env 2*(finiteInputRaw 1 env*star (finiteInputRaw 0 env)).re\n',
          'noncomputable def finiteSecond (env : ℕ → ℝ) : ℝ :=',
          '  16*(finiteInputRaw 1 env*star (finiteInputRaw 0 env)).re+',
          '    8*env 2*((finiteInputRaw 2 env*star (finiteInputRaw 0 env)).re+',
          '      Complex.normSq (finiteInputRaw 1 env))\n',
          'theorem graph_test_identity (env : ℕ → ℝ) :',
          f'    Annotated.value graph env {G["outputs"][0]} = env 9*finiteFirst env+env 10*finiteSecond env := by',
          simp(dependencies(G['outputs'][0],rawknown)),
          '  simp only [finiteFirst,finiteSecond,Complex.normSq_apply,Complex.mul_re,',
          '    Complex.star_def,Complex.conj_re,Complex.conj_im]',
          '  ring\n',f'end {NS}']
    (OUT/'ThetaAngularIdentity.lean').write_text('\n'.join(L)+'\n')


def main():
    emit_data();emit_checks();emit_cover();emit_domain();emit_aggregate();emit_nodes();emit_identity()
    print(f'Emitted {N} leaf proofs and {M} exact graph node equations.')


if __name__=='__main__':main()
