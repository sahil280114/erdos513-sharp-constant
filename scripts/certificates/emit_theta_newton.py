#!/usr/bin/env python3
"""Emit exact kernel-checkable Newton residual and Jacobian certificates."""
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


base=load('newton_base_emitter',ROOT/'scripts/certificates/emit_spectral_lean.py')
window=load('newton_window_emitter',ROOT/'scripts/certificates/emit_spectral_windows.py')
angular=load('newton_angular_emitter',ROOT/'scripts/certificates/emit_theta_angular.py')
G=json.loads((ROOT/'data/theta_newton/graph.json').read_text())
C=json.loads((ROOT/'data/theta_newton/cover.json').read_text())
M=len(G['nodes']);NS='Erdos513.Certificates.ThetaNewton'


def header(imports):
    return '\n'.join('import '+i for i in imports)+f'''

/-! Generated exact Newton certificate data. The generator is untrusted;
each proposed integer enclosure is checked by Lean's kernel. These arithmetic
claims are connected to the actual infinite jets in ThetaNewtonInfinite. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace {NS}
open Erdos513.Certificates.IntervalKernel

'''


def emit_data():
    L=[header(['Erdos513.Certificates.IntervalAnnotatedDAG','Erdos513.Certificates.ThetaNewtonConstants'])]
    nodes=[]
    for n in G['nodes']:
        args=n['args']+([n['witness']] if 'witness'in n else [])
        nodes.append('(some (.'+n['op']+' '+' '.join(base.integer(a)for a in args)+'))')
    L+=['def graphTable : Annotated.Table (Option Instr) :=',base.balanced_table(nodes),
        f'\ndef graph : Annotated.Graph := ⟨{M},graphTable.get none⟩',
        f'theorem graph_size : graph.size = {M} := by decide\n',
        'def outputLists : Array (List ℕ) := #[',
        '  ['+', '.join(map(str,G['center_outputs']))+'],',
        '  ['+', '.join(map(str,G['box_outputs']))+']]\n',
        'def outputs (k : Fin 2) : List ℕ := (outputLists[k.val]?).getD []\n',
        'def parameterRanges : Array (Array (ℚ × ℚ)) := #[',
        ',\n'.join('  #['+', '.join('('+base.rat(p[0])+','+base.rat(p[1])+')'for p in leaf['ranges'])+']'for leaf in C['leaves']),']\n',
        'def parameterRange (k : Fin 2) (i : Fin 3) : ℚ × ℚ :=',
        '  (((parameterRanges[k.val]?).getD #[])[i.val]?).getD (0,0)\n',
        'def allInputs : Array (Array RE) := #[',
        ',\n'.join('  #['+', '.join(base.enclosure(v)for v in x['inputs'])+']'for x in C['leaves']),']\n',
        'def allWitnesses : Array (Array RE) := #[',
        ',\n'.join('  #['+', '.join(base.enclosure(v)for v in x['witnesses'])+']'for x in C['leaves']),']\n',
        'def inputs (k : Fin 2) (i : ℕ) : RE :=',
        '  if i < 27 then intervalRead 120 ((allInputs[k.val]?).getD #[]) i else RE.ofInt 120 0\n',
        'def witnesses (k : Fin 2) : ℕ → RE := intervalRead 120 ((allWitnesses[k.val]?).getD #[])\n',
        'def inputRange (k : Fin 2) (i : ℕ) : ℚ × ℚ :=',
        '  if hi : i < 3 then parameterRange k ⟨i,hi⟩ else',
        '  if i < 27 then (-(1/10^24),1/10^24) else (0,0)\n',f'end {NS}']
    (OUT/'ThetaNewtonData.lean').write_text('\n'.join(L)+'\n')


def emit_checks():
    with TemporaryDirectory() as tmp:
        window.G,window.C,window.N,window.M,window.NS=G,C,2,M,NS
        window.OUT=Path(tmp);window.header=header
        window.emit_checks()
        for j in range(2):
            p=Path(tmp)/f'SpectralWindowLeaf{j:02}.lean'
            text=p.read_text().replace('SpectralWindow','ThetaNewton')
            for prefix in ['RE.ofInt','Annotated.checkRange','Annotated.checkNode','Annotated.checkRange_sound']:
                text=text.replace(prefix+' 60',prefix+' 120')
            text=text.replace('outputs.all',f'(outputs ⟨{j},by decide⟩).all')
            (OUT/f'ThetaNewtonLeaf{j:02}.lean').write_text(text)
        angular.G,angular.NS,angular.OUT,angular.header=G,NS,Path(tmp),header
        angular.emit_nodes()
        (OUT/'ThetaNewtonNodes.lean').write_text((Path(tmp)/'ThetaAngularNodes.lean').read_text().replace('ThetaAngularData','ThetaNewtonData'))


def emit_domain():
    L=[header(['Erdos513.Certificates.ThetaNewtonData','Erdos513.Certificates.IntervalBox']),f'''
def ParameterDomain (k : Fin 2) (env : ℕ → ℝ) : Prop :=
  ∀ i : Fin 3, ((parameterRange k i).1:ℝ) ≤ env i ∧ env i ≤ ((parameterRange k i).2:ℝ)

structure TailDomain (env : ℕ → ℝ) : Prop where
  tails : ∀ i, 3 ≤ i → i < 27 → -(1/10^24:ℝ) ≤ env i ∧ env i ≤ 1/10^24
  zero : ∀ i, 27 ≤ i → env i = 0

theorem input_ranges_checked : ∀ k : Fin 2, ∀ i : Fin 27,
    (inputs k i).ratRangeCheck 120 (inputRange k i).1 (inputRange k i).2 = true := by
  decide +kernel

theorem leaf_input_enclosures (k : Fin 2) (env : ℕ → ℝ)
    (hp : ParameterDomain k env) (ht : TailDomain env) :
    ∀ i, (inputs k i).Encl 120 (env i) := by
  intro i
  by_cases hi : i < 27
  · apply RE.ratRangeCheck_sound 120 (inputs k i) _ _ (input_ranges_checked k ⟨i,hi⟩)
    · by_cases hj : i < 3
      · simpa [inputRange,hj] using (hp ⟨i,hj⟩).1
      · norm_num [inputRange,hj,hi]
        linarith [(ht.tails i (by omega) hi).1]
    · by_cases hj : i < 3
      · simpa [inputRange,hj] using (hp ⟨i,hj⟩).2
      · norm_num [inputRange,hj,hi]
        linarith [(ht.tails i (by omega) hi).2]
  · have hz := ht.zero i (by omega)
    simpa [inputs,hi,hz] using RE.ofInt_encl 120 0

end {NS}
''']
    (OUT/'ThetaNewtonDomain.lean').write_text('\n'.join(L))


def emit_aggregate():
    L=[header(['Erdos513.Certificates.ThetaNewtonDomain','Erdos513.Certificates.ThetaNewtonLeaf00',
               'Erdos513.Certificates.ThetaNewtonLeaf01']),f'''
def certifiedValues (k : Fin 2) : ℕ → RE := if k = 0 then values00 else values01

theorem all_nodes_checked (k : Fin 2) (i : ℕ) (hi : i < graph.size) :
    Annotated.checkNode 120 (inputs k) (witnesses k) graph (certifiedValues k) i = true := by
  fin_cases k
  · simpa [certifiedValues] using leaf_00_checked i hi
  · simpa [certifiedValues] using leaf_01_checked i hi

theorem all_outputs_checked (k : Fin 2) :
    (outputs k).all (fun i => decide (i < graph.size ∧ 0 < (certifiedValues k i).lower)) = true := by
  fin_cases k
  · simpa [certifiedValues] using leaf_00_outputs_positive
  · simpa [certifiedValues] using leaf_01_outputs_positive

theorem positive_in_leaf (k : Fin 2) (env : ℕ → ℝ)
    (hp : ParameterDomain k env) (ht : TailDomain env) (i : ℕ) (hi : i ∈ outputs k) :
    0 < Annotated.value graph env i := by
  have h := List.all_eq_true.mp (all_outputs_checked k) i hi
  have hpos : i < graph.size ∧ 0 < (certifiedValues k i).lower := by
    simpa only [decide_eq_true_eq] using h
  exact Annotated.positive_of_check 120 (inputs k) (witnesses k) graph
    (certifiedValues k) env (leaf_input_enclosures k env hp ht)
    (all_nodes_checked k) i hpos.1 hpos.2

end {NS}
''']
    (OUT/'ThetaNewtonFinite.lean').write_text('\n'.join(L))


def emit_identity():
    L=[header(['Erdos513.Certificates.ThetaNewtonNodes','Erdos513.ThetaNewtonFormulas']),
       'open Erdos513.ThetaNewtonFormulas Erdos513.ThetaJointJets\n',
       'open scoped Matrix\n',
       'set_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false\n',
       'set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n',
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
        return ['graph_node_'+str(i)for i in sorted(visited,reverse=True)]+[stops[i]for i in sorted(found)]
    def simp(names):return '  simp only ['+', '.join(names)+']'
    arcs={}
    for label,key,expr in [('arc','e','Erdos513.Theta.arc (env 1)'),
                           ('arcFirst','ep','arcFirst (env 1)'),
                           ('arcSecond','epp','arcSecond (env 1)'),
                           ('curvature','w','inputCurvature env')]:
        for coord,i in zip(['re','im'],G[key]):
            name=f'graph_{label}_{coord}'
            L += [f'theorem {name} (env : ℕ → ℝ) :',
                  f'    Annotated.value graph env {i} = ({expr}).{coord} := by',
                  simp(dependencies(i,{})),
                  '  simp [inputCurvature,Erdos513.Theta.arc,arcFirst,arcSecond,Complex.mul_re,Complex.mul_im]',
                  '  <;> ring\n']
            arcs[i]=name
    for n,pair in enumerate(G['powers']):
        for coord,i in zip(['re','im'],pair):
            name=f'graph_power_{n}_{coord}'
            L += [f'theorem {name} (env : ℕ → ℝ) :',
                  f'    Annotated.value graph env {i} = ((inputCurvature env)^{n}).{coord} := by']
            if n==0:L += [f'  simp [graph_node_{i}]\n']
            else:
                stops={j:f'graph_curvature_{co}'for co,j in zip(['re','im'],G['w'])}
                stops.update({j:f'graph_power_{n-1}_{co}'for co,j in zip(['re','im'],G['powers'][n-1])})
                L += [f'  calc\n    _ = ((inputCurvature env)^{n-1}*inputCurvature env).{coord} := by',
                      '    '+simp(dependencies(i,stops)+['Complex.mul_re','Complex.mul_im','sub_eq_add_neg']),
                      '    _ = _ := by rw [← pow_succ]\n']
            known[i]=name
    for which,jet in enumerate(G['jets']):
        angle=['1','env 2'][which]
        for order,row in enumerate(jet['polynomials']):
            fn=['Erdos513.Theta.oddCosine','ThetaAngularJets.first','ThetaAngularJets.second'][order]
            for n,i in enumerate(row):
                name=f'graph_poly_{which}_{order}_{n}'
                L += [f'theorem {name} (env : ℕ → ℝ) :',
                      f'    Annotated.value graph env {i} = {fn} {n} ({angle}) := by',
                      simp(dependencies(i,{})),
                      '  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]',
                      '  <;> ring\n']
                if G['nodes'][i]['op'] not in ['integer','input']:known[i]=name
    L += ['@[simp] theorem oddCosine_zero (y : ℝ) : Erdos513.Theta.oddCosine 0 y = 1 := rfl',
          '@[simp] theorem first_zero (y : ℝ) : ThetaAngularJets.first 0 y = 0 := rfl',
          '@[simp] theorem first_one (y : ℝ) : ThetaAngularJets.first 1 y = 4 := rfl',
          '@[simp] theorem second_zero (y : ℝ) : ThetaAngularJets.second 0 y = 0 := rfl',
          '@[simp] theorem second_one (y : ℝ) : ThetaAngularJets.second 1 y = 0 := rfl\n']
    kinds=['S','Sw','Sy','Sww','Swy','Syy']
    finiteknown={}
    for which,jet in enumerate(G['jets']):
        angle=['1','env 2'][which]
        for kind,pair in zip(kinds,jet['finite']):
            for coord,i in zip(['re','im'],pair):
                name=f'graph_finite_{which}_{kind}_{coord}'
                L += [f'theorem {name} (env : ℕ → ℝ) :',
                      f'    Annotated.value graph env {i} = (finitePart .{kind} (inputCurvature env) ({angle})).{coord} := by',
                      simp(dependencies(i,known)),
                      '  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,',
                      '    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,',
                      '    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]',
                      '  <;> ring\n']
                finiteknown[i]=name
    L += ['def kindIndex : Kind → ℕ',
          '  | .S => 0 | .Sw => 1 | .Sy => 2 | .Sww => 3 | .Swy => 4 | .Syy => 5\n',
          'noncomputable def finiteInputTerm (interior : Bool) (kind : Kind) (env : ℕ → ℝ) : ℂ :=',
          '  finitePart kind (inputCurvature env) (if interior then env 2 else 1)+',
          '    ⟨env (3+(if interior then 12 else 0)+2*kindIndex kind),',
          '      env (4+(if interior then 12 else 0)+2*kindIndex kind)⟩\n',
          'noncomputable def finiteInputJet (interior : Bool) (env : ℕ → ℝ) : RawJet where']
    L += [f'  {kind} := finiteInputTerm interior .{kind} env'for kind in kinds]
    L += ['']
    rawknown={}
    for which,jet in enumerate(G['jets']):
        flag=['false','true'][which]
        for kind,pair in zip(kinds,jet['raw']):
            for coord,i in zip(['re','im'],pair):
                name=f'graph_raw_{which}_{kind}_{coord}'
                L += [f'theorem {name} (env : ℕ → ℝ) :',
                      f'    Annotated.value graph env {i} = ((finiteInputJet {flag} env).{kind}).{coord} := by',
                      simp(dependencies(i,finiteknown)),
                      '  rfl\n']
                rawknown[i]=name
    L += ['noncomputable def finiteRealJet (interior : Bool) (env : ℕ → ℝ) : RealJet :=',
          '  realJet (env 0) (env 1) (if interior then env 2 else 1) (finiteInputJet interior env)\n']
    partknown={}
    for which,jet in enumerate(G['jets']):
        flag=['false','true'][which]
        for field,i in jet['partials'].items():
            name=f'graph_partial_{which}_{field}'
            L += [f'theorem {name} (env : ℕ → ℝ) :',
                  f'    Annotated.value graph env {i} = (finiteRealJet {flag} env).{field} := by',
                  simp(dependencies(i,arcs|rawknown)),
                  '  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,',
                  '    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,',
                  '    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,',
                  '    Complex.ofReal_pow,pow_two]',
                  '  ring\n']
            partknown[i]=name
    L += ['noncomputable def finiteResidual (env : ℕ → ℝ) : Fin 3 → ℝ :=',
          '  residualFromJets (finiteRealJet false env) (finiteRealJet true env)\n',
          'noncomputable def finiteJacobian (env : ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=',
          '  jacobianFromJets (finiteRealJet false env) (finiteRealJet true env)\n']
    resknown={};jacknown={}
    for j,i in enumerate(G['residual']):
        name=f'graph_residual_{j}'
        L += [f'theorem {name} (env : ℕ → ℝ) :',f'    Annotated.value graph env {i} = finiteResidual env {j} := by',
              simp(dependencies(i,partknown)),
              '  norm_num [finiteResidual,residualFromJets]', '  <;> ring\n']
        resknown[i]=name
    for j,row in enumerate(G['jacobian']):
        for k,i in enumerate(row):
            name=f'graph_jacobian_{j}_{k}'
            L += [f'theorem {name} (env : ℕ → ℝ) :',f'    Annotated.value graph env {i} = finiteJacobian env {j} {k} := by',
                  simp(dependencies(i,partknown)),
                  '  norm_num [finiteJacobian,jacobianFromJets]', '  <;> ring\n']
            jacknown[i]=name
    outknown={}
    for j,i in enumerate(G['preconditioned']):
        name=f'graph_preconditioned_{j}'
        L += [f'theorem {name} (env : ℕ → ℝ) :',f'    Annotated.value graph env {i} = (J *ᵥ finiteResidual env) {j} := by',
              simp(dependencies(i,resknown)),
              '  norm_num [J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]', '  <;> ring\n']
        outknown[i]=name
    for j,row in enumerate(G['newton_error']):
        for k,i in enumerate(row):
            name=f'graph_error_{j}_{k}'
            L += [f'theorem {name} (env : ℕ → ℝ) :',f'    Annotated.value graph env {i} = (1-J*finiteJacobian env) {j} {k} := by',
                  simp(dependencies(i,jacknown)),
                  '  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]', '  <;> ring\n']
            outknown[i]=name
    for a,i in enumerate(G['center_outputs']):
        j=a//2;sign=['-','+'][a%2]
        L += [f'theorem graph_center_test_{a} (env : ℕ → ℝ) :',
              f'    Annotated.value graph env {i} = eta {sign} (J *ᵥ finiteResidual env) {j} := by',
              simp(dependencies(i,outknown)), '  norm_num [eta]', '  <;> ring\n']
    for a,i in enumerate(G['box_outputs'][:18]):
        j=(a//2)//3;k=(a//2)%3;sign=['-','+'][a%2]
        L += [f'theorem graph_box_test_{a} (env : ℕ → ℝ) :',
              f'    Annotated.value graph env {i} = kappa/3 {sign} (1-J*finiteJacobian env) {j} {k} := by',
              simp(dependencies(i,outknown)), '  norm_num [kappa]', '  <;> ring\n']
    for a,i in enumerate(G['value_outputs']):
        rhs=['(finiteRealJet false env).R-lowerNorm^2','upperNorm^2-(finiteRealJet false env).R'][a]
        L += [f'theorem graph_value_test_{a} (env : ℕ → ℝ) :',
              f'    Annotated.value graph env {i} = {rhs} := by',
              simp(dependencies(i,partknown)), '  norm_num [lowerNorm,upperNorm]', '  <;> ring\n']
    L += [f'end {NS}']
    (OUT/'ThetaNewtonIdentity.lean').write_text('\n'.join(L)+'\n')


def emit_bounds():
    L=[header(['Erdos513.Certificates.ThetaNewtonFinite','Erdos513.Certificates.ThetaNewtonIdentity']),
       'open scoped Matrix\n',
       'theorem finite_residual_bound (env : ℕ → ℝ) (hp : ParameterDomain 0 env) (ht : TailDomain env)',
       '    (i : Fin 3) : |(J *ᵥ finiteResidual env) i| < eta := by',
       '  fin_cases i']
    for i in range(3):
        a=2*i;mi,pl=G['center_outputs'][a:a+2]
        L += [f'  · change |(J *ᵥ finiteResidual env) {i}| < eta',
              f'    have hm := positive_in_leaf 0 env hp ht {mi} (by decide)',
              f'    have hp := positive_in_leaf 0 env hp ht {pl} (by decide)',
              f'    rw [graph_center_test_{a}] at hm',f'    rw [graph_center_test_{a+1}] at hp',
              '    exact abs_lt.mpr ⟨by linarith,by linarith⟩']
    L += ['', 'theorem finite_jacobian_bound (env : ℕ → ℝ) (hp : ParameterDomain 1 env) (ht : TailDomain env)',
          '    (i j : Fin 3) : |(1-J*finiteJacobian env) i j| < kappa/3 := by',
          '  fin_cases i <;> fin_cases j']
    for i in range(9):
        a=2*i;mi,pl=G['box_outputs'][a:a+2]
        L += [f'  · change |(1-J*finiteJacobian env) {i//3} {i%3}| < kappa/3',
              f'    have hm := positive_in_leaf 1 env hp ht {mi} (by decide)',
              f'    have hp := positive_in_leaf 1 env hp ht {pl} (by decide)',
              f'    rw [graph_box_test_{a}] at hm',f'    rw [graph_box_test_{a+1}] at hp',
              '    exact abs_lt.mpr ⟨by linarith,by linarith⟩']
    L += ['', 'theorem finite_value_bounds (env : ℕ → ℝ) (hp : ParameterDomain 1 env) (ht : TailDomain env) :',
          '    lowerNorm^2 < (finiteRealJet false env).R ∧ (finiteRealJet false env).R < upperNorm^2 := by',
          f'  have hlo := positive_in_leaf 1 env hp ht {G["value_outputs"][0]} (by decide)',
          f'  have hhi := positive_in_leaf 1 env hp ht {G["value_outputs"][1]} (by decide)',
          '  rw [graph_value_test_0] at hlo', '  rw [graph_value_test_1] at hhi',
          '  constructor <;> linarith\n',f'end {NS}']
    (OUT/'ThetaNewtonBounds.lean').write_text('\n'.join(L)+'\n')


def emit_infinite():
    kinds=['S','Sw','Sy','Sww','Swy','Syy']
    L=[header(['Erdos513.Certificates.ThetaNewtonBounds','Erdos513.ThetaJointTail','Erdos513.ThetaRootGeometry']),
       'open Erdos513.ThetaNewtonFormulas Erdos513.ThetaJointJets\nopen scoped Matrix\n',
       'noncomputable def actualNoise (w : ℂ) (y : ℝ) (i : ℕ) : ℝ :=']
    for which in range(2):
        for j,kind in enumerate(kinds):
            for co,coord in enumerate(['re','im']):
                i=12*which+2*j+co;angle=['1','y'][which]
                L += [f'  if i = {i} then (error .{kind} w {angle}).{coord} else']
    L += ['  0\n', 'noncomputable def actualEnvironment (x : Fin 3 → ℝ) (i : ℕ) : ℝ :=',
          '  if hi : i < 3 then x ⟨i,hi⟩ else',
          '  if i < 27 then actualNoise ((x 0:ℂ)*Theta.arc (x 1)) (x 2) (i-3) else 0\n',
          'theorem norm_curvature_le_joint {x : Fin 3 → ℝ} (hx : ThetaRoot.InBox x) :',
          '    ‖(x 0:ℂ)*Theta.arc (x 1)‖ ≤ ThetaJointTail.radius := by',
          '  have hq := (ThetaRoot.inBox_parameterBox hx).1',
          '  have hq0 : 0 ≤ x 0 := (ThetaRoot.inBox_q_pos hx).le',
          '  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq0,Theta.norm_arc,mul_one]',
          '  norm_num [ThetaJointTail.radius]', '  linarith [hq.2]\n',
          'theorem actual_noise_bound {x : Fin 3 → ℝ} (hx : ThetaRoot.InBox x) (i : ℕ) (hi : i < 24) :',
          '    |actualNoise ((x 0:ℂ)*Theta.arc (x 1)) (x 2) i| < (1/10^24:ℝ) := by',
          '  have hw := norm_curvature_le_joint hx',
          '  have hzero (kind : Kind) := ThetaJointTail.error_coordinates kind hw (by norm_num : (1:ℝ) ∈ Set.Icc 0 1)',
          '  have hinterior (kind : Kind) := ThetaJointTail.error_coordinates kind hw (ThetaRoot.inBox_y_unit hx)',
          '  interval_cases i']
    for which in range(2):
        for kind in kinds:
            for co in [1,2]:L += [f'  · simpa [actualNoise] using ({["hzero","hinterior"][which]} .{kind}).{co}']
    L += ['','theorem actual_tail_domain {x : Fin 3 → ℝ} (hx : ThetaRoot.InBox x) :',
          '    TailDomain (actualEnvironment x) := by',
          '  constructor',
          '  · intro i hlo hhi',
          '    have h := abs_le.mp (actual_noise_bound hx (i-3) (by omega)).le',
          '    have hnot : ¬i < 3 := by omega',
          '    simpa [actualEnvironment,hnot,hhi] using h',
          '  · intro i hi', '    have h3 : ¬i < 3 := by omega',
          '    have h27 : ¬i < 27 := by omega', '    simp [actualEnvironment,h3,h27]\n',
          'theorem actual_parameter_center : ParameterDomain 0 (actualEnvironment center) := by',
          '  intro i', '  fin_cases i <;> norm_num [parameterRange,parameterRanges,actualEnvironment,center]\n',
          'theorem actual_parameter_box {x : Fin 3 → ℝ} (hx : ThetaRoot.InBox x) :',
          '    ParameterDomain 1 (actualEnvironment x) := by',
          '  intro i', '  have h := abs_le.mp (hx i)',
          '  fin_cases i <;> norm_num [parameterRange,parameterRanges,actualEnvironment,center,radius] at h ⊢ <;>',
          '    constructor <;> linarith\n',
          'theorem actual_raw_term (interior : Bool) (kind : Kind) (x : Fin 3 → ℝ) :',
          '    finiteInputTerm interior kind (actualEnvironment x) =',
          '      full kind ((x 0:ℂ)*Theta.arc (x 1)) (if interior then x 2 else 1) := by',
          '  rw [full_eq_finite_add_error]',
          '  cases interior <;> cases kind <;>',
          '    simp [finiteInputTerm,kindIndex,inputCurvature,actualEnvironment,actualNoise]\n',
          'theorem actual_raw_jet (interior : Bool) (x : Fin 3 → ℝ) :',
          '    finiteInputJet interior (actualEnvironment x) =',
          '      actualJet ((x 0:ℂ)*Theta.arc (x 1)) (if interior then x 2 else 1) := by',
          '  ext <;> simp [finiteInputJet,actualJet,actual_raw_term]\n',
          'theorem actual_real_jet (interior : Bool) (x : Fin 3 → ℝ) :',
          '    finiteRealJet interior (actualEnvironment x) = valueJet (x 0) (x 1) (if interior then x 2 else 1) := by',
          '  simp [finiteRealJet,actual_raw_jet,valueJet,actualEnvironment]\n',
          'theorem actual_residual_identity (x : Fin 3 → ℝ) :',
          '    finiteResidual (actualEnvironment x) = actualResidual x := by',
          '  simp [finiteResidual,actualResidual,actual_real_jet]\n',
          'theorem actual_jacobian_identity (x : Fin 3 → ℝ) :',
          '    finiteJacobian (actualEnvironment x) = actualJacobian x := by',
          '  simp [finiteJacobian,actualJacobian,actual_real_jet]\n',
          'theorem actual_value_identity (x : Fin 3 → ℝ) :',
          '    (finiteRealJet false (actualEnvironment x)).R = Theta.squaredValue (x 0) (x 1) 1 := by',
          '  rw [actual_real_jet]',
          '  simp [valueJet,realJet,actualJet,Theta.squaredValue,Theta.innerSeries,',
          '    full,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial]\n',
          '/-- The three actual preconditioned residual coordinates fit the strict certified radius. -/',
          'theorem actual_residual_bound (i : Fin 3) : |(J *ᵥ actualResidual center) i| ≤ eta := by',
          '  have h := finite_residual_bound (actualEnvironment center) actual_parameter_center',
          '    (actual_tail_domain ThetaRoot.center_inBox) i',
          '  rw [actual_residual_identity] at h', '  exact h.le\n',
          '/-- All nine actual Jacobian errors are controlled uniformly on the complete root box. -/',
          'theorem actual_jacobian_bound (x : Fin 3 → ℝ) (hx : ThetaRoot.InBox x) (i j : Fin 3) :',
          '    |(1-J*actualJacobian x) i j| ≤ kappa/3 := by',
          '  have h := finite_jacobian_bound (actualEnvironment x) (actual_parameter_box hx)',
          '    (actual_tail_domain hx) i j', '  rw [actual_jacobian_identity] at h', '  exact h.le\n',
          '/-- The original infinite active value lies in the claimed strict enclosure throughout the box. -/',
          'theorem actual_squared_value_bounds (x : Fin 3 → ℝ) (hx : ThetaRoot.InBox x) :',
          '    lowerNorm^2 < Theta.squaredValue (x 0) (x 1) 1 ∧',
          '      Theta.squaredValue (x 0) (x 1) 1 < upperNorm^2 := by',
          '  have h := finite_value_bounds (actualEnvironment x) (actual_parameter_box hx) (actual_tail_domain hx)',
          '  simpa only [actual_value_identity] using h\n',f'end {NS}']
    (OUT/'ThetaNewtonInfinite.lean').write_text('\n'.join(L)+'\n')


def main():
    emit_data();emit_checks();emit_domain();emit_aggregate();emit_identity();emit_bounds();emit_infinite()
    print(f'Emitted two {M}-node Newton leaves and exact node equations.')


if __name__=='__main__':main()
