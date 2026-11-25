#!/usr/bin/env python3
"""Generate exact interval certificates for the two Section12 angle windows.

The original graph is preserved as a prefix. The extra real inputs U,V are
proposed positive upper norms, not assumed bounds: the output tests include
U^2-|Hp|^2>0 and V^2-|Hpp|^2>0. All claims must pass the Lean checker.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT/'data/spectral_windows'
OUT = ROOT/'lean/Erdos513/Certificates'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def evaluate(g, graph, inputs):
    values = []
    witnesses = [None]*graph['witness_count']
    S = g.SCALE
    for node in graph['nodes']:
        op = node['op']; a = node['args']
        if op == 'input': value = inputs[a[0]]
        elif op == 'integer': value = (a[0]*S, 0)
        elif op == 'neg': value = (-values[a[0]][0], values[a[0]][1])
        elif op == 'add':
            p, q = [values[i] for i in a]; value = (p[0]+q[0], p[1]+q[1])
        elif op == 'mul': value = g.mul(values[a[0]], values[a[1]])
        elif op == 'pow':
            value = (S, 0)
            for _ in range(a[1]): value = g.mul(value, values[a[0]])
        elif op in ('inv', 'sqrt'):
            lo, hi = g.bounds(values[a[0]])
            if op == 'inv':
                assert lo > 0
                lower = S*S//hi; upper = -(-(S*S)//lo)
            else:
                assert lo >= 0, ('negative radicand enclosure', len(values), lo)
                lower = isqrt(lo*S); upper = isqrt(hi*S)
                if upper*upper < hi*S: upper += 1
                if lower == 0 and upper % 2: upper += 1
            center = (lower+upper)//2
            value = (center, max(center-lower, upper-center))
            vl, vu = g.bounds(value)
            if op == 'inv': assert vl >= 0 and vl*hi <= S*S <= vu*lo
            else: assert vl >= 0 and vl*vl <= S*lo and S*hi <= vu*vu
            witnesses[node['witness']] = value
        else: raise ValueError(op)
        values.append(value)
    outputs = [values[i] for i in graph['outputs']]
    return dict(inputs=inputs, witnesses=witnesses, values=values, outputs=outputs,
                minimum_lower=min(g.bounds(x)[0] for x in outputs))


def main():
    g = load('spectral_base_windows', ROOT/'scripts/certificates/generate_spectral_dag.py')
    original = json.loads((ROOT/'data/spectral/graph.json').read_text())
    landmarks = json.loads((ROOT/'data/spectral/formula_landmarks.json').read_text())
    gr = g.Graph()
    gr.nodes = original['nodes'].copy()
    gr.cache = {(n['op'], *n['args']): i for i, n in enumerate(gr.nodes)}
    gr.input_names = original['input_names'].copy()
    gr.witness_count = original['witness_count']
    def real(i): return g.R(gr, i)
    def z(a, b): return g.C(real(a), real(b))
    hpp = z(5, 5)
    for n in range(9):
        power = z(*landmarks['powers'][n*(n+1)//2])
        hpp = hpp + power*((-2*(2*n+1)**2)*real(landmarks['interior']['co'][n]))
    finite_hpp = [hpp.re.id, hpp.im.id]
    hpp = hpp.widen('interior.Hpp')
    hp = z(1541, 1543); h = z(1537, 1539)
    hp2 = hp.norm2(); hpp2 = hpp.norm2()
    U = gr.noise('Hp.upperNorm'); V = gr.noise('Hpp.upperNorm'); L = gr.noise('window.L')
    second = (h.conj()*hpp*2).re+2*hp2
    e, A, A1, Ax, Axx = F(101,4000), F(171,100), F(13,5), F(91,10), F(34)
    margin = second-4*e*Ax*U-2*e*(A*Axx+A1*V+e*A1*Axx)+L
    tests = [U, V, U.square()-hp2, V.square()-hpp2, margin]
    graph = dict(original, nodes=gr.nodes, input_names=gr.input_names,
                 witness_count=gr.witness_count, outputs=[a.id for a in tests],
                 finite_hpp=finite_hpp, hpp=[hpp.re.id,hpp.im.id],
                 hp_squared=hp2.id, hpp_squared=hpp2.id,
                 norm_inputs=[U.id,V.id], L_input=L.id,
                 scope='Two angular second-derivative windows with checked norm witnesses.')
    assert graph['nodes'][:2050] == original['nodes']
    assert len(gr.input_names) == 37

    def initial_inputs(lo, hi, u, v, L):
        ybox = g.enclosure(lo, hi)
        if hi == 1:
            lower = (lo.numerator*g.SCALE)//lo.denominator
            if (lower+g.SCALE) % 2: lower -= 1
            ybox = ((lower+g.SCALE)//2, (g.SCALE-lower)//2)
        return [g.enclosure('.28010','.28040'),g.enclosure('.43450','.43472'),
                g.enclosure(1),ybox]+[g.enclosure('-1e-12','1e-12')]*30+[
                g.enclosure(u),g.enclosure(v),g.enclosure(L)]

    def upper_norm(squared):
        upper = max(0,g.bounds(squared)[1])
        z = isqrt((upper*(1<<80))//g.SCALE)+1
        return F(z,1<<40)+F(1,10**8)

    windows = [(F(391,400),F(1),6),(F(563,1000),F(713,1000),14)]
    leaves = []
    for kind,(a,b,L) in enumerate(windows):
        todo = [(a,b,0,'')]
        while todo:
            lo,hi,depth,path = todo.pop()
            raw = evaluate(g,graph,initial_inputs(lo,hi,0,0,L))
            Uval = upper_norm(raw['values'][hp2.id])
            Vval = upper_norm(raw['values'][hpp2.id])
            result = evaluate(g,graph,initial_inputs(lo,hi,Uval,Vval,L))
            if result['minimum_lower'] > 0:
                leaves.append(dict(kind=kind,y=[str(lo),str(hi)],depth=depth,path=path,
                                   upper_norms=[str(Uval),str(Vval)],L=L,**result))
            else:
                if depth >= 15: raise RuntimeError(('window depth exhausted',kind,lo,hi))
                mid = (lo+hi)/2
                todo.extend([(mid,hi,depth+1,path+'1'),(lo,mid,depth+1,path+'0')])
    cover = dict(scale_exponent=60,leaf_count=len(leaves),
                 windows=[list(map(str,x)) for x in windows],leaves=leaves)
    DATA.mkdir(exist_ok=True)
    (DATA/'graph.json').write_text(json.dumps(graph,indent=2)+'\n')
    (DATA/'cover.json').write_text(json.dumps(cover,indent=2)+'\n')
    print(json.dumps({'nodes':len(gr.nodes),'inputs':len(gr.input_names),'witnesses':gr.witness_count,
                      'leaves_by_window':[sum(x['kind']==i for x in leaves)for i in range(2)],
                      'max_depth':max(x['depth']for x in leaves),
                      'minimum_lower':min(x['minimum_lower']for x in leaves)/g.SCALE,
                      'outputs':graph['outputs']},indent=2))


if __name__ == '__main__':
    main()
