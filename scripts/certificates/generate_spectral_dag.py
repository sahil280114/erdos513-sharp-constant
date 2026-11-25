#!/usr/bin/env python3
"""Generate a shared expression graph for the Section12 finite matrix tests.

The formulas reproduce the independent audit's verify_section12.py. This file
is an untrusted certificate generator, not itself a proof. Real/imaginary raw
series tails are independent named inputs in [-10^-12,10^-12]. The graph and
integer enclosures must be checked by Lean; the analytic interpretation of raw
tail inputs is a separate obligation.
"""
from fractions import Fraction as F
from pathlib import Path
from math import comb, isqrt
import argparse
import json

ROOT = Path(__file__).resolve().parents[2]
E = 60
SCALE = 1 << E


class Graph:
    def __init__(self):
        self.nodes = []
        self.cache = {}
        self.input_names = ['q', 't', 'X', 'y']
        self.witness_count = 0

    def add(self, op, *args):
        key = (op, *args)
        if key not in self.cache:
            node = {'op': op, 'args': list(args)}
            if op in ('inv', 'sqrt'):
                node['witness'] = self.witness_count
                self.witness_count += 1
            self.cache[key] = len(self.nodes)
            self.nodes.append(node)
        return R(self, self.cache[key])

    def const(self, value):
        if isinstance(value, R):
            assert value.graph is self
            return value
        q = F(value)
        a = self.add('integer', q.numerator)
        if q.denominator == 1:
            return a
        return a * self.add('inv', self.add('integer', q.denominator).id)

    def noise(self, label):
        i = len(self.input_names)
        self.input_names.append(label)
        return self.add('input', i)


class R:
    def __init__(self, graph, index):
        self.graph, self.id = graph, index

    def coerce(self, other):
        return self.graph.const(other)

    def __add__(self, other):
        other = self.coerce(other)
        return self.graph.add('add', self.id, other.id)
    __radd__ = __add__

    def __neg__(self):
        return self.graph.add('neg', self.id)

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) + -self

    def __mul__(self, other):
        other = self.coerce(other)
        return self.graph.add('mul', self.id, other.id)
    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        return self * self.graph.add('inv', other.id)

    def __pow__(self, exponent):
        return self.graph.add('pow', self.id, exponent)

    def square(self):
        return self ** 2

    def sqrt(self):
        return self.graph.add('sqrt', self.id)


class C:
    def __init__(self, re, im):
        self.re, self.im = re, im

    def coerce(self, other):
        return other if isinstance(other, C) else C(self.re.coerce(other), self.re.coerce(0))

    def __add__(self, other):
        other = self.coerce(other)
        return C(self.re + other.re, self.im + other.im)

    def __mul__(self, other):
        other = self.coerce(other)
        return C(self.re*other.re-self.im*other.im, self.re*other.im+self.im*other.re)

    def conj(self):
        return C(self.re, -self.im)

    def times_i(self):
        return C(-self.im, self.re)

    def norm2(self):
        return self.re.square()+self.im.square()

    def row(self):
        return self.re, -self.im

    def widen(self, label):
        graph = self.re.graph
        return C(self.re+graph.noise(label+'.re'),self.im+graph.noise(label+'.im'))


def tri(n): return n*(n+1)//2
def mscale(a, s): return tuple(x*s for x in a)
def madd(a,b): return tuple(x+y for x,y in zip(a,b))
def outer(a): return a[0].square(),a[0]*a[1],a[1].square()


def make_graph():
    graph = Graph()
    q,t,X,Y = [graph.add('input',i) for i in range(4)]
    one = graph.const(1)
    zero = graph.const(0)
    w = C((t.square()-1)/(1+t.square()),2*t/(1+t.square()))*q
    powers = [C(one,zero)]
    for _ in range(36): powers.append(powers[-1]*w)

    def angular(y,label):
        co,si = [one,4*y-3],[one,4*y-1]
        for _ in range(1,8):
            co.append((4*y-2)*co[-1]-co[-2])
            si.append((4*y-2)*si[-1]-si[-2])
        cy,sy = y.sqrt(),(1-y).sqrt()
        co,si = [cy*p for p in co],[sy*p for p in si]
        h,hp = C(zero,zero),C(zero,zero)
        for n in range(9):
            j=2*n+1
            h=h+powers[tri(n)]*(2*co[n])
            hp=hp+powers[tri(n)]*(-2*j*si[n])
        return co,si,h.widen(label+'.H'),hp.widen(label+'.Hp')

    def spectral_at(y,which):
        label = ['zero','interior'][which]
        co,si,h,hp = angular(y,label)
        cc,ss,cheb = [one,2*X-1],[one,2*X+1],[one,X]
        for _ in range(1,7):
            cc.append(2*X*cc[-1]-cc[-2])
            ss.append(2*X*ss[-1]-ss[-2])
            cheb.append(2*X*cheb[-1]-cheb[-2])
        u=v=up=vp=zraw=C(zero,zero)
        for n in range(1,9):
            pn=sum((n-r)*cc[r] for r in range(n))
            sn=sum((n-r)*ss[r] for r in range(n))
            j,tn=2*n+1,tri(n)
            u=u+powers[tn-1]*(2*co[n]*pn)
            v=v+powers[tn-1]*(2*si[n]*sn)
            up=up+powers[tn-1]*(-2*j*si[n]*pn)
            vp=vp+powers[tn-1]*(2*j*co[n]*sn)
            if n>=2:
                kn=graph.const(sum(comb(n-r,2) for r in range(n)))
                for r in range(n):
                    for s in range(r+1,n):kn=kn+cheb[s-r]*((n-r)*(n-s))
                zraw=zraw+powers[tn-2]*(co[n]*kn)
        u,v,up,vp,zraw=[z.widen(label+'.'+name) for z,name in
                        zip((u,v,up,vp,zraw),('U','V','Up','Vp','Zraw'))]
        z=h.conj()*zraw*4
        energy=u.norm2()*((1+X)/2)+v.norm2()*((1-X)/2)
        mat=energy*F(24,25)+z.re,-z.im,energy*F(24,25)-z.re
        ru=(h.conj()*u*2).row()
        rv=(h.conj()*v*2).times_i().row()
        rdu=((hp.conj()*u+h.conj()*up)*2).row()
        rdv=((hp.conj()*v+h.conj()*vp)*2).times_i().row()
        value=madd(mscale(outer(ru),(1+X)/2),mscale(outer(rv),(1-X)/2))
        derivative=madd(mscale(outer(rdu),(1+X)/2),mscale(outer(rdv),(1-X)/2))
        kp=(F(14,5)*F(5,8),F(1,5)*F(7,10))[which]
        cq=(F(31,1000)*F(1,4),F(17,500)*F(3,4))[which]
        return madd(madd(mat,mscale(value,kp)),mscale(derivative,cq))

    m0,m1=spectral_at(one,0),spectral_at(Y,1)
    outputs=[]
    matrices=[]
    for weight in (F(7,25),F(3,10)):
        a,b,c=madd(mscale(m0,weight),mscale(m1,1-weight))
        a,c=a-F(4,3),c-F(4,3)
        matrices.append([a.id,b.id,c.id])
        outputs.extend([a.id,c.id,(a*c-b.square()).id])
    return {'scale_exponent':E,'input_names':graph.input_names,'witness_count':graph.witness_count,
            'nodes':graph.nodes,'outputs':outputs,'matrices':matrices,
            'scope':'Finite spectral expression; raw analytic tails are independent bounded inputs.'}


def enclosure(lo,hi=None):
    lo=F(lo);hi=lo if hi is None else F(hi)
    lower=(lo.numerator*SCALE)//lo.denominator
    upper=-((-hi.numerator*SCALE)//hi.denominator)
    center=(lower+upper)//2
    return center,max(center-lower,upper-center)


def mul(a,b):
    ac,ar=a;bc,br=b
    return ac*bc//SCALE,(abs(ac)*br+abs(bc)*ar+ar*br)//SCALE+2


def bounds(pair):return pair[0]-pair[1],pair[0]+pair[1]


def eval_graph(graph,xb,yb):
    inputs=[enclosure('.28010','.28040'),enclosure('.43450','.43472'),enclosure(*xb),enclosure(*yb)]
    inputs += [enclosure('-1e-12','1e-12')]*(len(graph['input_names'])-4)
    values=[];witnesses=[None]*graph['witness_count']
    for node in graph['nodes']:
        op=node['op'];args=node['args']
        if op=='input':value=inputs[args[0]]
        elif op=='integer':value=(args[0]*SCALE,0)
        elif op=='neg':a=values[args[0]];value=(-a[0],a[1])
        elif op=='add':a,b=[values[i] for i in args];value=(a[0]+b[0],a[1]+b[1])
        elif op=='mul':value=mul(*[values[i] for i in args])
        elif op=='pow':
            a=values[args[0]];value=(SCALE,0)
            for _ in range(args[1]):value=mul(value,a)
        elif op in ('inv','sqrt'):
            lo,hi=bounds(values[args[0]])
            if op=='inv':
                assert lo>0,('inverse',lo,hi)
                lower=SCALE*SCALE//hi;upper=-(-(SCALE*SCALE)//lo)
            else:
                assert lo>=0,('square root',lo,hi)
                lower=isqrt(lo*SCALE);upper=isqrt(hi*SCALE)
                if upper*upper<hi*SCALE:upper+=1
            center=(lower+upper)//2
            value=center,max(center-lower,upper-center)
            vl,vu=bounds(value)
            if op=='inv':assert vl>=0 and vl*hi<=SCALE*SCALE<=vu*lo
            else:assert vl>=0 and vl*vl<=SCALE*lo and SCALE*hi<=vu*vu
            witnesses[node['witness']]=value
        else:raise RuntimeError(op)
        values.append(value)
    outputs=[values[i] for i in graph['outputs']]
    return {'inputs':inputs,'witnesses':witnesses,'outputs':outputs,'values':values,
            'minimum_lower':min(bounds(p)[0] for p in outputs)}


def cover(graph,max_depth):
    todo=[((F(-1),F(1)),(F('0.633'),F('0.643')),0,'')]
    leaves=[]
    while todo:
        xb,yb,depth,path=todo.pop()
        result=eval_graph(graph,xb,yb)
        if result['minimum_lower']>0:
            leaves.append({'x':list(map(str,xb)),'y':list(map(str,yb)),'depth':depth,'path':path,**result})
        else:
            if depth>=max_depth:raise RuntimeError(('depth exhausted',xb,yb,result['minimum_lower']/SCALE))
            if xb[1]-xb[0]>=3*(yb[1]-yb[0]):
                m=sum(xb)/2
                todo.extend([((m,xb[1]),yb,depth+1,path+'X1'),((xb[0],m),yb,depth+1,path+'X0')])
            else:
                m=sum(yb)/2
                todo.extend([(xb,(m,yb[1]),depth+1,path+'Y1'),(xb,(yb[0],m),depth+1,path+'Y0')])
    return leaves


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--graph-only',action='store_true')
    parser.add_argument('--max-depth',type=int,default=20)
    args=parser.parse_args()
    graph=make_graph()
    directory=ROOT/'data/spectral'
    directory.mkdir(parents=True,exist_ok=True)
    (directory/'graph.json').write_text(json.dumps(graph,separators=(',',':'))+'\n')
    print(f'Graph: {len(graph["nodes"])} nodes, {len(graph["input_names"])} inputs, {graph["witness_count"]} witnesses.',flush=True)
    if not args.graph_only:
        leaves=cover(graph,args.max_depth)
        result={'scale_exponent':E,'leaf_count':len(leaves),'max_depth':max(x['depth'] for x in leaves),
                'minimum_lower':min(x['minimum_lower'] for x in leaves),'leaves':leaves}
        (directory/'cover.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
        print(f'Cover: {len(leaves)} leaves; depth {result["max_depth"]}; minimum {result["minimum_lower"]/SCALE}.',flush=True)


if __name__=='__main__':main()
