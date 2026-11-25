#!/usr/bin/env python3
"""Independent directed fixed-point interval checks for Section 4.

Every endpoint is an integer divided by 2**60. All arithmetic rounds outward.
No floating-point value determines acceptance. The only infinite-series input
is the paper's explicit derivative-tail majorant, checked here by rational
arithmetic; the resulting 1e-8 uncertainty is added to each component sum.
"""
from fractions import Fraction as F
from pathlib import Path
from dataclasses import dataclass
import json

SCALE = 2**60


def floor_fraction(x):
    return x.numerator // x.denominator


def ceil_div(a, b):
    return -((-a)//b)


@dataclass(frozen=True)
class I:
    lo: int
    hi: int

    @staticmethod
    def of(lo, hi=None):
        lo = F(lo)
        hi = lo if hi is None else F(hi)
        assert lo <= hi
        return I(floor_fraction(lo*SCALE), -floor_fraction(-hi*SCALE))

    @staticmethod
    def coerce(x):
        return x if isinstance(x,I) else I.of(x)

    def __add__(self,b):
        b=I.coerce(b)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__

    def __neg__(self): return I(-self.hi,-self.lo)

    def __sub__(self,b): return self+-I.coerce(b)

    def __rsub__(self,b): return I.coerce(b)+-self

    def __mul__(self,b):
        b=I.coerce(b)
        vals=[self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi]
        return I(min(vals)//SCALE,ceil_div(max(vals),SCALE))
    __rmul__=__mul__

    def square(self):
        low=0 if self.lo <= 0 <= self.hi else min(self.lo*self.lo,self.hi*self.hi)
        high=max(self.lo*self.lo,self.hi*self.hi)
        return I(low//SCALE,ceil_div(high,SCALE))

    def reciprocal(self):
        if self.lo <= 0 <= self.hi: raise ZeroDivisionError(self)
        vals=[F(SCALE*SCALE,self.lo),F(SCALE*SCALE,self.hi)]
        return I(floor_fraction(min(vals)),-floor_fraction(-max(vals)))

    def __truediv__(self,b): return self*I.coerce(b).reciprocal()

    def __rtruediv__(self,b): return I.coerce(b)*self.reciprocal()

    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        ans=I.of(1);a=self
        while n:
            if n&1:ans=ans*a
            a=a.square();n//=2
        return ans

    def out(self):
        return {"lower_numerator":self.lo,"upper_numerator":self.hi,
                "denominator":SCALE,"display":[self.lo/SCALE,self.hi/SCALE]}


ZERO=I.of(0)
ONE=I.of(1)


@dataclass(frozen=True)
class C:
    re: I
    im: I

    @staticmethod
    def coerce(x):return x if isinstance(x,C) else C(I.coerce(x),ZERO)

    def __add__(self,b):
        b=C.coerce(b);return C(self.re+b.re,self.im+b.im)
    __radd__=__add__

    def __neg__(self):return C(-self.re,-self.im)

    def __sub__(self,b):return self+-C.coerce(b)

    def __rsub__(self,b):return C.coerce(b)+-self

    def __mul__(self,b):
        b=C.coerce(b)
        return C(self.re*b.re-self.im*b.im,self.re*b.im+self.im*b.re)
    __rmul__=__mul__

    def __pow__(self,n):
        assert n>=0
        a=self;out=C.coerce(1)
        while n:
            if n&1:out=out*a
            a=a*a;n//=2
        return out

    def norm2(self):return self.re.square()+self.im.square()

    def dot(self,b):return self.re*b.re+self.im*b.im

    def widen(self,e):return C(self.re+e,self.im+e)


def complex_series_derivatives(q,t,y):
    d=1+t.square()
    e=C((t.square()-1)/d,2*t/d)
    ep=C(4*t/d.square(),2*(1-t.square())/d.square())
    epp=C(4*(1-3*t.square())/(d**3),4*t*(t.square()-3)/(d**3))
    sp=[(ONE,ZERO,ZERO),(4*y-3,I.of(4),ZERO)]
    for n in range(1,8):
        a,b,c=sp[n];ap,bp,cp=sp[n-1]
        sp.append(((4*y-2)*a-ap,(4*y-2)*b-bp+4*a,
                   (4*y-2)*c-cp+8*b))
    keys=['v','q','t','y','qq','qt','qy','tt','ty','yy']
    out={k:C.coerce(0) for k in keys}
    for n in range(9):
        T=n*(n+1)//2
        epow=e**T
        p=epow*(q**T)
        pq=epow*(T*(q**(T-1))) if T else C.coerce(0)
        pqq=epow*(T*(T-1)*(q**(T-2))) if T>=2 else C.coerce(0)
        pt=(e**(T-1))*ep*(T*(q**T)) if T else C.coerce(0)
        pqt=(e**(T-1))*ep*(T*T*(q**(T-1))) if T else C.coerce(0)
        ptt=((e**(T-1))*epp*T + ((e**(T-2))*(ep*ep)*(T*(T-1))
             if T>=2 else C.coerce(0)))*(q**T) if T else C.coerce(0)
        a,b,c=sp[n]
        terms={'v':p*a,'q':pq*a,'t':pt*a,'y':p*b,'qq':pqq*a,
               'qt':pqt*a,'qy':pq*b,'tt':ptt*a,'ty':pt*b,'yy':p*c}
        for k in keys:out[k]=out[k]+terms[k]
    err=I.of(F(-1,10**8),F(1,10**8))
    return {k:z.widen(err) for k,z in out.items()}


def r_derivatives(q,t,y):
    z=complex_series_derivatives(q,t,y)
    v,dq,dt,dy=z['v'],z['q'],z['t'],z['y']
    return {
       'v':4*y*v.norm2(),
       'q':8*y*dq.dot(v),'t':8*y*dt.dot(v),
       'y':4*v.norm2()+8*y*dy.dot(v),
       'qq':8*y*(dq.norm2()+z['qq'].dot(v)),
       'qt':8*y*(z['qt'].dot(v)+dq.dot(dt)),
       'tt':8*y*(dt.norm2()+z['tt'].dot(v)),
       'qy':8*dq.dot(v)+8*y*(z['qy'].dot(v)+dq.dot(dy)),
       'ty':8*dt.dot(v)+8*y*(z['ty'].dot(v)+dt.dot(dy)),
       'yy':16*dy.dot(v)+8*y*(dy.norm2()+z['yy'].dot(v))
    }


def verify():
    # A sufficient exact geometric bound for the derivative tail printed in S4.
    first=16*(45+1)**2*9**2*7**9*F(3,10)**45
    ratio=112*F(3,10)**10
    assert ratio < F(1,2) and 2*first < F(1,10**8)
    q=I.of('.28010','.28040');t=I.of('.43450','.43472')
    rows=[('0','.62','y',1,8,'.00032'),('.62','.66','yy',-1,1,'3.93'),
          ('.66','.86','y',-1,16,'.0152'),('.86','.90','yy',1,1,'4.03'),
          ('.90','1','y',1,5,'.0389'),('.633','.633','y',1,1,'.0205'),
          ('.643','.643','y',-1,1,'.0188')]
    results=[]
    for a,b,key,sign,wanted_count,wanted_bound in rows:
        stack=[(F(a),F(b),0)];leaves=[];maxdepth=0
        while stack:
            lo,hi,depth=stack.pop()
            value=r_derivatives(q,t,I.of(lo,hi))[key]*sign
            # Reproduce the printed lower bound itself, not only positivity.
            # This can subdivide a positive interval once more than necessary.
            if F(value.lo,SCALE)>=F(wanted_bound):
                leaves.append((lo,hi,value.lo));maxdepth=max(maxdepth,depth)
            else:
                if depth>=30 or lo==hi:
                    raise AssertionError(('interval sign unresolved',a,b,key,sign,lo,hi,value.out()))
                mid=(lo+hi)/2
                stack.append((mid,hi,depth+1));stack.append((lo,mid,depth+1))
        minimum=min(x[2] for x in leaves)
        # Positivity is the theorem needed; count/margin differences are reported,
        # never treated as mathematical failures by themselves.
        results.append({'y':[a,b],'quantity':('' if sign==1 else '-')+key,
                        'leaves':len(leaves),'printed_leaves':wanted_count,
                        'same_leaf_count':len(leaves)==wanted_count,
                        'max_depth':maxdepth,'minimum_lower_numerator':minimum,
                        'denominator':SCALE,'minimum_lower_display':minimum/SCALE,
                        'printed_lower_bound':wanted_bound,
                        'printed_lower_bound_reproduced':F(minimum,SCALE)>=F(wanted_bound),
                        'positive_exactly_verified':minimum>0})
    z0=r_derivatives(q,t,ONE)
    z1=r_derivatives(q,t,I.of('.633','.643'))
    Dq=z0['q']-z1['q'];Dt=z0['t']-z1['t']
    assert z0['t'].lo>0 and z1['t'].hi<0
    assert Dq.hi<0 and Dt.lo>0
    s=-Dq/Dt;lam=-z1['t']/Dt
    assert lam.lo>0 and lam.hi<SCALE
    h0=z0['qq']+2*s*z0['qt']+s.square()*z0['tt']
    h1=(z1['qq']+2*s*z1['qt']+s.square()*z1['tt']
        -(z1['qy']+s*z1['ty']).square()/z1['yy'])
    h=lam*h0+(1-lam)*h1
    return {'source':'hexagon:2611.00583v1 Section 4',
            'arithmetic':'outward-rounded fixed-point intervals at scale2^60',
            'status':'PASS' if h.lo>0 else 'INCONCLUSIVE_HESSIAN',
            'derivative_tail_geometric_check_exact':True,
            'tail_twice_first_display':float(2*first),
            'q_interval':['.28010','.28040'],
            't_interval':['.43450','.43472'],
            'angular_rows':results,'F0_t':z0['t'].out(),'F1_t':z1['t'].out(),
            'D_q':Dq.out(),'D_t':Dt.out(),'s':s.out(),'lambda':lam.out(),
            'restricted_hessian':h.out(),
            'restricted_hessian_gt_18_75':F(h.lo,SCALE)>F('18.75'),
            'printed_18_7552_lower_reproduced':F(h.lo,SCALE)>F('18.7552'),
            'limitations':'Assumes the analytic derivative formulas and tail comparison justified as described; not the full minimax cover or entire-function theorem.'}


if __name__=='__main__':
    out=verify()
    Path(__file__).with_name('section4_derivative_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))
