#!/usr/bin/env python3
"""Exact proposed polynomial rejection cover for Section 6's radial test P."""
from pathlib import Path
from fractions import Fraction as F
import importlib.util
import json

ROOT=Path(__file__).resolve().parents[2]
DATA=ROOT/'data/plateau_p'


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    return m


def main():
    g=load('plateau_p_graph',ROOT/'scripts/certificates/generate_spectral_dag.py')
    evaluator=load('plateau_p_eval',ROOT/'scripts/certificates/generate_spectral_windows.py')
    gr=g.Graph();gr.input_names=['c','u']
    c,u=gr.add('input',0),gr.add('input',1)
    C=F(171,100);A0=1/(C*C-1);L=C-1/C;s0=1-1/(L*L);r0=L*s0;P=F(41,100)**2
    xi=(c+A0)/r0
    c2=-2*A0*c-A0*A0-s0*xi.square()
    allowance=r0*(1-xi.square())
    remainder=C*C-2-P-c.square()/P-u.square()/(P*P)
    linear=F(1,20)-F(4,5)*u
    tests=[xi.square()-1,c2-u-allowance,u-c2-allowance,-remainder,
           linear,linear.square()-P**3*remainder/(1-P)]
    graph=dict(scale_exponent=60,input_names=gr.input_names,witness_count=gr.witness_count,
               nodes=gr.nodes,outputs=[z.id for z in tests],
               landmarks=dict(xi=xi.id,c2=c2.id,allowance=allowance.id,remainder=remainder.id,linear=linear.id),
               constants={key:str(value)for key,value in dict(C=C,A0=A0,L=L,s0=s0,r0=r0,P=P).items()})
    leaves=[]
    def cover(box,depth):
        inputs=[g.enclosure(lo,hi)for lo,hi in box]
        proof=evaluator.evaluate(g,graph,inputs)
        kind=next((i for i in range(4)if g.bounds(proof['values'][tests[i].id])[0]>0),None)
        if kind is None and all(g.bounds(proof['values'][tests[i].id])[0]>0 for i in [4,5]):kind=4
        if kind is not None:
            selected=[graph['outputs'][kind]] if kind<4 else graph['outputs'][4:]
            proof['minimum_lower']=min(g.bounds(proof['values'][i])[0]for i in selected)
            index=len(leaves)
            leaves.append(dict(kind=kind,ranges=[[str(lo),str(hi)]for lo,hi in box],depth=depth,**proof))
            return dict(leaf=index)
        if depth>=25:raise RuntimeError(('depth',box))
        axis=max(range(2),key=lambda i:box[i][1]-box[i][0])
        mid=sum(box[axis])/2
        left=box.copy();right=box.copy()
        left[axis]=(box[axis][0],mid);right[axis]=(mid,box[axis][1])
        return dict(axis=axis,mid=str(mid),left=cover(left,depth+1),right=cover(right,depth+1))
    tree=cover([(F(-1),F(0)),(F(-1),F(1))],0)
    DATA.mkdir(exist_ok=True)
    (DATA/'graph.json').write_text(json.dumps(graph,indent=2)+'\n')
    (DATA/'cover.json').write_text(json.dumps(dict(scale_exponent=60,tree=tree,leaves=leaves),indent=2)+'\n')
    print(json.dumps(dict(nodes=len(gr.nodes),witnesses=gr.witness_count,leaves=len(leaves),
                         by_kind=[sum(x['kind']==i for x in leaves)for i in range(5)],
                         max_depth=max(x['depth']for x in leaves),
                         minimum_lower=min(x['minimum_lower']for x in leaves)/g.SCALE,
                         constants=graph['constants']),indent=2))


if __name__=='__main__':main()
