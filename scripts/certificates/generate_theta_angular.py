#!/usr/bin/env python3
"""Untrusted exact generator for Section 4's seven angular derivative signs.

The formulas are the actual first two derivatives of R=4*y*|S|^2,
where S and its first two angular derivatives have independent certified
coordinate errors of size 10^-8. All integer arithmetic is checked by Lean.
"""
from pathlib import Path
from fractions import Fraction as F
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'data/theta_angular'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    g = load('theta_angular_graph', ROOT/'scripts/certificates/generate_spectral_dag.py')
    windows = load('theta_angular_eval', ROOT/'scripts/certificates/generate_spectral_windows.py')
    gr = g.Graph()
    gr.input_names = ['q', 't', 'y']
    q, t, y = [gr.add('input', i) for i in range(3)]
    one, zero = gr.const(1), gr.const(0)
    w = g.C((t.square()-1)/(1+t.square()), 2*t/(1+t.square()))*q
    powers = [g.C(one, zero)]
    for _ in range(36):
        powers.append(powers[-1]*w)
    s, sy, syy = [one, 4*y-3], [zero, gr.const(4)], [zero, zero]
    for n in range(7):
        s.append((4*y-2)*s[-1]-s[-2])
        sy.append(4*s[n+1]+(4*y-2)*sy[-1]-sy[-2])
        syy.append(8*sy[n+1]+(4*y-2)*syy[-1]-syy[-2])
    finite = []
    raw = []
    for name, poly in [('S', s), ('Sy', sy), ('Syy', syy)]:
        total = g.C(zero, zero)
        for n in range(9):
            total = total + powers[g.tri(n)]*poly[n]
        finite.append([total.re.id, total.im.id])
        raw.append(total.widen(name))
    S, Sy, Syy = raw
    ry = 4*S.norm2()+8*y*(Sy*S.conj()).re
    ryy = 16*(Sy*S.conj()).re+8*y*((Syy*S.conj()).re+Sy.norm2())
    a, b = gr.noise('first_multiplier'), gr.noise('second_multiplier')
    result = a*ry+b*ryy
    graph = dict(scale_exponent=60, input_names=gr.input_names,
                 witness_count=gr.witness_count, nodes=gr.nodes, outputs=[result.id],
                 powers=[[p.re.id,p.im.id] for p in powers],
                 polynomials=[[v.id for v in row] for row in [s,sy,syy]],
                 finite=finite, raw=[[v.re.id,v.im.id] for v in raw],
                 derivatives=[ry.id,ryy.id], multipliers=[a.id,b.id],
                 scope='Finite angular jet with true-series error inputs.')
    regions = [('rise0',F(0),F(62,100),1,0),
               ('concave',F(62,100),F(66,100),0,-1),
               ('fall',F(66,100),F(86,100),-1,0),
               ('convex',F(86,100),F(90,100),0,1),
               ('rise1',F(90,100),F(1),1,0),
               ('leftSign',F(633,1000),F(633,1000),1,0),
               ('rightSign',F(643,1000),F(643,1000),-1,0)]
    leaves = []
    for kind,(name,start,end,a,b) in enumerate(regions):
        todo = [(start,end,0,'')]
        while todo:
            lo,hi,depth,path = todo.pop()
            inputs = [g.enclosure('.28010','.28040'),g.enclosure('.43450','.43472'),
                      g.enclosure(lo,hi)]+[g.enclosure('-1e-8','1e-8')]*6+[
                          g.enclosure(a),g.enclosure(b)]
            proof = windows.evaluate(g,graph,inputs)
            if proof['minimum_lower'] > 0:
                leaves.append(dict(kind=kind,y=[str(lo),str(hi)],depth=depth,path=path,**proof))
            else:
                if depth >= 20 or lo==hi:
                    raise RuntimeError(('angular subdivision exhausted',name,lo,hi,proof['minimum_lower']))
                mid=(lo+hi)/2
                todo.extend([(mid,hi,depth+1,path+'1'),(lo,mid,depth+1,path+'0')])
    DATA.mkdir(exist_ok=True)
    (DATA/'graph.json').write_text(json.dumps(graph,indent=2)+'\n')
    cover=dict(scale_exponent=60,leaf_count=len(leaves),
               regions=[[name,str(lo),str(hi),a,b] for name,lo,hi,a,b in regions],leaves=leaves)
    (DATA/'cover.json').write_text(json.dumps(cover,indent=2)+'\n')
    print(json.dumps(dict(nodes=len(gr.nodes),inputs=len(gr.input_names),witnesses=gr.witness_count,
                         leaves=[sum(l['kind']==i for l in leaves) for i in range(7)],
                         minimum_lower=min(l['minimum_lower'] for l in leaves)/g.SCALE,
                         max_depth=max(l['depth'] for l in leaves),
                         outputs=graph['outputs']),indent=2))


if __name__ == '__main__':
    main()
