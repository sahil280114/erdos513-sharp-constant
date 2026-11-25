"""Exact A5 prototype preserving the source radial factorization."""
from pathlib import Path
from fractions import Fraction as Q
import importlib.util,json
ROOT=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('a4',Path(__file__).with_name('generate_arithmetic_a4.py'))
b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
a=b.a;R=Q(8,25);CAP=Q(85459,50000)

def evaluate(M,sigma,box):
    xl,xh,tl,th=box;X=(a.rational(xl)[0],a.rational(xh)[1]);RI=a.rational(R);phase=a.phase_box(tl,th)
    def factor(n):
        if n==1:
            powers=[0,0,0,2,1,5];d=0
        else:
            powers=[2*n-3,2*n-3,n-2,3*n-2,0,4*n];d=(n-2)*(n-3)//2
        v=a.CZ
        for g in range(3):
            p=a.smul(a.powi(RI,powers[2*g]),M[g,-n])
            q=a.smul(a.powi(X,n),a.smul(a.powi(RI,powers[2*g+1]),M[g,n]))
            v=a.cadd(a.cadd(v,p),q)
        return v if n==1 else a.smul(a.powi(RI,d),v)
    mean=a.cadd(a.cadd(M[0,0],a.smul(RI,M[1,0])),a.smul(a.powi(RI,3),M[2,0]))
    known=a.cadd(mean,a.cmul(phase,factor(1)))[0]
    known=a.add(known,a.rational(CAP*(1-Q(3,400))*sigma))
    qs=[];ss=a.rat(0)
    for n in range(2,7):
        f=factor(n)
        if n<=3:
            z=a.cmul(a.cpow(phase,n),f)
            if n==2:
                cor=a.smul(a.rational(CAP*sigma),(a.rat(-1),a.rational(Q(-8,15))))
                z=a.cadd(z,(a.neg(cor[0]),a.neg(cor[1])))
            u=(a.neg(z[0]),z[1])
            l=b.zpow(a.chiq(Q(3,5)),n*(n-1));r=b.zpow(a.chiq(Q(1)),n*(n-1))
            q=max(b.support_corner(l,r,re,im) for re in u[0] for im in u[1])
        else:q=a.sqrt_witness(a.nsq(f))
        qs.append(q);ss=a.add(ss,(0,q))
    tail=a.rational((1+R**35)*R**10/(1-R**5))
    return a.sub(a.sub(a.sub(known,ss),tail),a.rational(CAP))[0],qs

def main():
    parts=json.loads((ROOT/'references/original/source/anc/A-arithmetic-windows.json').read_text())['A5']
    passed=failed=extra=0;minimum=10**100;maxdepth=0
    for part in parts:
        mm=[{(g,n):b.moment(rr,g,n) for g in range(3) for n in range(-6,7)} for rr in part['weights']]
        sigmas=[Q(sum(r[1] for r in rr if r[0]==2),sum(r[1] for r in rr)) for rr in part['weights']]
        def rec(box,j,depth):
            nonlocal extra,minimum,maxdepth
            lower,qs=evaluate(mm[j],sigmas[j],box)
            if lower>0:minimum=min(minimum,lower);maxdepth=max(maxdepth,depth);return 1
            if depth>=12:raise RuntimeError((box,lower))
            xl,xh,tl,th=box;tm=(tl+th)/2
            return rec((xl,xh,tl,tm),j,depth+1)+rec((xl,xh,tm,th),j,depth+1)
        for rr in part['covers']:
            box=tuple(map(Q,rr[:4]));j=rr[4];lower,_=evaluate(mm[j],sigmas[j],box)
            if lower>0:passed+=1
            else:failed+=1
            extra+=rec(box,j,0)
    print(dict(original_pass=passed,original_fail=failed,total_refined_leaves=extra,maximum_extra_depth=maxdepth,minimum_margin=str(Q(minimum,a.S))))
if __name__=='__main__':main()
