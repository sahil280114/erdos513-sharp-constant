"""Exact shared annular-sector prototype for A6, A7, and A8."""
from pathlib import Path
from fractions import Fraction as Q
import importlib.util,json,math
ROOT=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('a5',Path(__file__).with_name('generate_arithmetic_a5.py'))
b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
a=b.a;R=Q(8,25);CAP=Q(85459,50000)

def support_corner(l,r,rho,re,im):
    u=(Q(re,a.S),Q(im,a.S))
    if b.cross(l,u)>=0 and b.cross(u,r)>=0:
        nn=re*re+im*im;q=math.isqrt(nn)
        return q+(q*q<nn)
    p=max(b.dot(u,l),b.dot(u,r));v=p if p>=0 else rho*p
    return a.cd(v.numerator*a.S,v.denominator)

def evaluate(M0,sigma,box):
    M={(g,n):(a.cadd(M0[2,n],M0[3,n]) if g==2 else M0[g,n]) for g in range(3) for n in range(-6,7)}
    xl,xh,tl,th=box;X=(a.rational(xl)[0],a.rational(xh)[1]);RI=a.rational(R);phase=a.phase_box(tl,th)
    def factor(n):
        if n==1:powers=[0,0,0,2,1,5];d=0
        else:powers=[2*n-3,2*n-3,n-2,3*n-2,0,4*n];d=(n-2)*(n-3)//2
        v=a.CZ
        for g in range(3):
            p=a.smul(a.powi(RI,powers[2*g]),M[g,-n])
            q=a.smul(a.powi(X,n),a.smul(a.powi(RI,powers[2*g+1]),M[g,n]))
            v=a.cadd(a.cadd(v,p),q)
        return v if n==1 else a.smul(a.powi(RI,d),v)
    mean=a.cadd(a.cadd(M[0,0],a.smul(RI,M[1,0])),a.smul(a.powi(RI,3),M[2,0]))
    known=a.cadd(mean,a.cmul(phase,factor(1)))[0]
    known=a.add(known,a.rational(CAP*sigma))
    qs=[];ss=a.rat(0)
    for n in range(2,7):
        f=factor(n)
        if n<=4:
            z=a.cmul(a.cpow(phase,n),f)
            if n==2:
                cor=a.smul(a.rational(CAP*sigma),(a.rational(Q(-2023,2727)),a.rational(Q(-5780,8181))))
                z=a.cadd(z,(a.neg(cor[0]),a.neg(cor[1])))
            u=(a.neg(z[0]),z[1]);degree=n*(n-1)//2
            l=b.zpow(a.chiq(Q(3,5)),2*degree);r=b.zpow(a.chiq(Q(19,25)),2*degree)
            q=max(support_corner(l,r,Q(15,32)**degree,re,im) for re in u[0] for im in u[1])
        else:q=a.sqrt_witness(a.nsq(f))
        qs.append(q);ss=a.add(ss,(q,q))
    tail=a.rational((1+R**35)*R**10/(1-R**5))
    return a.sub(a.sub(a.sub(known,ss),tail),a.rational(CAP))[0],qs

def split_box(box,axis):
    lo,hi=box[axis],box[axis+1];mid=(lo+hi)/2
    l=list(box);r=list(box);l[axis+1]=mid;r[axis]=mid
    return tuple(l),tuple(r)

def refine(M,sigma,box,depth=0):
    lower,qs=evaluate(M,sigma,box)
    if lower>0:return [(box,qs,lower,depth)]
    if depth>=20:raise RuntimeError((box,lower))
    choices=[]
    for axis in (0,2):
        if box[axis]<box[axis+1]:
            l,r=split_box(box,axis)
            score=min(evaluate(M,sigma,l)[0],evaluate(M,sigma,r)[0])
            choices.append((score,axis,l,r))
    _,axis,l,r=max(choices)
    return refine(M,sigma,l,depth+1)+refine(M,sigma,r,depth+1)

def main():
    source=json.loads((ROOT/'references/original/source/anc/A-arithmetic-windows.json').read_text())
    for key in ('A6','A7','A8'):
        passed=failed=extra=0;minimum=10**100;maxdepth=0
        for part in source[key]:
            mm=[{(g,n):b.moment(rr,g,n) for g in range(4) for n in range(-6,7)} for rr in part['weights']]
            sigmas=[Q(sum(r[1] for r in rr if r[0]==3),sum(r[1] for r in rr)) for rr in part['weights']]
            for rr in part['covers']:
                if key=='A7':box=(Q(part['root'][0]),Q(part['root'][1]),Q(rr[0]),Q(rr[1]));j=rr[2]
                else:box=tuple(map(Q,rr[:4]));j=rr[4]
                lower,_=evaluate(mm[j],sigmas[j],box)
                if lower>0:passed+=1
                else:failed+=1
                refined=refine(mm[j],sigmas[j],box)
                extra+=len(refined);minimum=min(minimum,min(r[2] for r in refined));maxdepth=max(maxdepth,max(r[3] for r in refined))
        print(key,dict(original_pass=passed,original_fail=failed,total_refined_leaves=extra,maximum_extra_depth=maxdepth,minimum_margin=str(Q(minimum,a.S))),flush=True)
if __name__=='__main__':main()
