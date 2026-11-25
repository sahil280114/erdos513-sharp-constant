"""Exact prototype A4 using interval powers and corner sector bounds."""
from pathlib import Path
from fractions import Fraction as Q
import importlib.util,json,math
ROOT=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('a2',Path(__file__).with_name('generate_arithmetic_a2.py'))
b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
a=b.a
R=Q(8,25)
def zpow(z,n):
    out=(Q(1),Q(0))
    for _ in range(n):out=(out[0]*z[0]-out[1]*z[1],out[0]*z[1]+out[1]*z[0])
    return out
def cross(z,w):return z[0]*w[1]-z[1]*w[0]
def dot(z,w):return z[0]*w[0]+z[1]*w[1]
def support_corner(l,r,re,im):
    u=(Q(re,a.S),Q(im,a.S))
    if cross(l,u)>=0 and cross(u,r)>=0:
        nn=re*re+im*im;q=math.isqrt(nn)
        return q+(q*q<nn)
    p=max(dot(u,l),dot(u,r),0)
    return a.cd(p.numerator*a.S,p.denominator)
def evaluate(M,box):
    xl,xh,tl,th=box;X=(a.rational(xl)[0],a.rational(xh)[1]);RI=a.rational(R);phase=a.phase_box(tl,th)
    def factor(n):
        v=a.cadd(a.smul(a.powi(RI,n-1),M[0,-n]),a.smul(a.powi(X,n),a.smul(a.powi(RI,n-1),M[0,n])))
        return a.cadd(a.cadd(v,M[1,-n]),a.smul(a.powi(X,n),a.smul(a.powi(RI,2*n),M[1,n])))
    known=a.cadd(a.cadd(M[0,0],a.smul(RI,M[1,0])),a.cmul(phase,factor(1)))[0]
    qs=[];ss=a.rat(0)
    for n in range(2,7):
        f=factor(n)
        if n<=3:
            z=a.cmul(a.cpow(phase,n),f);u=(a.neg(z[0]),z[1])
            l=zpow(a.chiq(Q(3,5)),n*(n-1));r=zpow(a.chiq(Q(1)),n*(n-1))
            q=max(support_corner(l,r,re,im) for re in u[0] for im in u[1])
        else:q=a.sqrt_witness(a.nsq(f))
        qs.append(q);ss=a.add(ss,a.mul(a.powi(RI,(n-1)*(n-2)//2),(0,q)))
    tail=a.rational((1+R**21)*R**15/(1-R**6))
    return a.sub(a.sub(a.sub(known,ss),tail),a.rational(b.CAP))[0],qs

def main():
    data=json.loads((ROOT/'references/original/source/anc/A-arithmetic-windows.json').read_text())['A4']
    passed=failed=extra=0;minimum=10**100;maxdepth=0
    for part in data:
        mm=[{(g,n):b.moment(rr,g,n) for g in range(2) for n in range(-6,7)} for rr in part['weights']]
        def rec(box,j,depth):
            nonlocal extra,minimum,maxdepth
            lower,qs=evaluate(mm[j],box)
            if lower>0:minimum=min(minimum,lower);maxdepth=max(maxdepth,depth);return 1
            if depth>=12:raise RuntimeError((box,lower))
            # Radial uncertainty is small relative to angular uncertainty here.
            xl,xh,tl,th=box;tm=(tl+th)/2
            return rec((xl,xh,tl,tm),j,depth+1)+rec((xl,xh,tm,th),j,depth+1)
        for rr in part['covers']:
            box=tuple(map(Q,rr[:4]));j=rr[4];lower,_=evaluate(mm[j],box)
            if lower>0:passed+=1
            else:failed+=1
            extra+=rec(box,j,0)
    print(dict(original_pass=passed,original_fail=failed,total_refined_leaves=extra,maximum_extra_depth=maxdepth,minimum_margin=str(Q(minimum,a.S))))
if __name__=='__main__':main()
