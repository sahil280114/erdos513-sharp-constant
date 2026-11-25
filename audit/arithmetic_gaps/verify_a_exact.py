"""Independent exact rational interval replay of manuscript Table A.

The raw angular rows are converted to exact Gaussian rationals. Each resulting
moment coordinate is enclosed on a 2^-96 grid; every subsequent interval operation
uses Fraction. All square roots are rounded UP at the manuscript's 2^56 scale.
This adds a negligible, rigorously propagated conservatism to the paper's rule.
No floating arithmetic decides validity. Floats appear only in report summaries.
"""
import json, math, sys, time
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from functools import lru_cache
from verify_a_float import check_cover, depth_group

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/'source/anc/A-arithmetic-windows.json'
A=json.loads(SOURCE.read_text())
C0=Q(85459,50000); C1=Q(171,100)
S96=2**96; S56=2**56
ZERO=(Q(0),Q(0)); ONE=(Q(1),Q(0))
CARDS=(ONE,(Q(0),Q(1)),(Q(-1),Q(0)),(Q(0),Q(-1)))

def zzadd(a,b):return(a[0]+b[0],a[1]+b[1])
def zzmul(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def zzscale(a,b):return(a[0]*b,a[1]*b)
def conj(a):return(a[0],-a[1])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def power(a,n):
    if n<0:return power(conj(a),-n)
    z=ONE
    while n:
        if n&1:z=zzmul(z,a)
        a=zzmul(a,a);n//=2
    return z
def chi(t):
    if t is None:return(Q(-1),Q(0))
    d=1+t*t
    return((1-t*t)/d,2*t/d)
def sample(v):return chi(None if v is None else Q(v,2**18))
def T(n):return n*(n+1)//2
def upper_sqrt(q):
    assert q>=0
    a=q.numerator*S56*S56;b=q.denominator;s=math.isqrt(a//b)
    if s*s*b<a:s+=1
    assert s*s*b>=a
    return Q(s,S56)
def zzabs(z):return upper_sqrt(dot(z,z))

def real(x):return(x,x)
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def neg(a):return(-a[1],-a[0])
def mul(a,b):
    v=[x*y for x in a for y in b];return(min(v),max(v))
def cpx(z):return(real(z[0]),real(z[1]))
def cadd(a,b):return(add(a[0],b[0]),add(a[1],b[1]))
def cscale(a,b):return(mul(a[0],b),mul(a[1],b))
def cmul(a,b):return(add(mul(a[0],b[0]),neg(mul(a[1],b[1]))),add(mul(a[0],b[1]),mul(a[1],b[0])))
def cnorm(a):return upper_sqrt(max(abs(x) for x in a[0])**2+max(abs(x) for x in a[1])**2)
def enclose96(q):
    n=(q*S96).__floor__();m=(q*S96).__ceil__()
    return(Q(n,S96),Q(m,S96))

@lru_cache(None)
def phase_box(tl,th,n):
    # arg chi is 2 atan(t), increasing for our nonnegative parameters.
    # 2n(th-tl) < 3 < pi proves the lifted endpoint arc has width < pi.
    assert 0<=tl<=th<=1 and 2*n*(th-tl)<3
    l,r=power(chi(tl),n),power(chi(th),n)
    pts=[l,r]
    if tl<th:
        assert cross(l,r)>0
        pts.extend(c for c in CARDS if cross(l,c)>=0 and cross(c,r)>=0)
    return((min(z[0] for z in pts),max(z[0] for z in pts)),
           (min(z[1] for z in pts),max(z[1] for z in pts)))

@lru_cache(None)
def sector(sl,sh,degree):
    l0=power(chi(sl),2);r0=power(chi(sh),2)
    q=zzmul(conj(l0),r0)
    assert q[0]>0 and q[1]>0  # base width in (0,pi/2)
    qq=ONE
    for j in range(1,degree+1):
        qq=zzmul(qq,q)
        if qq[1]<=0:return None
    return(power(l0,degree),power(r0,degree))

def support(z,rho,lr):
    l,r=lr;u=(-z[0],z[1])
    if cross(l,u)>=0 and cross(u,r)>=0:return zzabs(u)
    p=max(dot(u,l),dot(u,r))
    return p if p>=0 else rho*p
def sector_bound(box,rho,lr):
    return max(support((x,y),rho,lr) for x in box[0] for y in box[1])

def moments(a,rows,N):
    if a==1:rows=[[0]+r for r in rows]
    assert all(len(r)==4 and r[1]>0 for r in rows)
    total=sum(r[1] for r in rows);out={}
    for g,weight,z,e in rows:
        if g not in out:out[g]=[Q(0),{j:ZERO for j in range(-N,N+1)}]
        wt=Q(weight,total);z=sample(z);e=conj(sample(e))
        out[g][0]+=wt
        for j in range(-N,N+1):
            out[g][1][j]=zzadd(out[g][1][j],zzscale(zzmul(e,power(z,j)),wt))
    for g in out:
        for j,v in out[g][1].items():out[g][1][j]=(enclose96(v[0]),enclose96(v[1]))
    assert sum(v[0] for v in out.values())==1
    return out

def settings(a,root):
    if a==1:return None,None,None,None,6,0
    if a==2:return None,None,None,None,6,1
    if a==3:return Q('.32'),Q(0),Q(0),Q('.6'),6,1
    if a==4:return Q('.32'),Q(0),Q('.6'),Q(1),6,1
    if a==5:return Q('.32'),Q('.10'),Q('.6'),Q(1),6,2
    if a<=8:return Q('.32'),Q('.15'),Q('.6'),Q('.76'),6,2
    if a==9:return Q('.31'),Q('.19'),Q('.62'),Q('.72'),8,3
    if a==10:return Q('.31'),Q('.215'),Q('.632'),Q('.70'),9,4
    return Q(root[1]),Q('.228'),Q('.633'),Q('.696'),9,4

def evaluate(a,root,box,M,floor=False):
    xl,xh,tl,th=box
    R,m,sl,sh,N,K=settings(a,root)
    xp=lambda n:(xl**n,xh**n)
    p1=phase_box(tl,th,1)
    if a==1:
        mm=M[0][1]
        val=mm[0][0][0]+cmul(p1,cadd(mm[-1],cscale(mm[1],xp(1))))[0][0]
        tp=C1*C1-2;P=tp/2;rho=upper_sqrt(max(0,tp-xl*xl))
        for n in range(2,7):
            val-=rho*P**((n-1)**2//4)*cnorm(cadd(mm[-n],cscale(mm[n],xp(n))))
        val-=2*rho*P**9/(1-P**3)
        return val-C1
    val=Q(0)
    for g,(sigma,mm) in M.items():
        k,corrected=depth_group(a,g)
        val+=cscale(mm[0],xp(T(k)) if a==2 else real(R**T(k)))[0][0]
        if corrected:
            if a>=6:assert m**(k-1)>=R**k
            val+=C0*(1-(Q('.0075') if a==5 else 0))*sigma
    slope_sub=Q(0);slope_known=cpx(ZERO)
    for n in range(1,N+1):
        fact=Q(1);const=cpx(ZERO);b=cpx(ZERO);rect=cpx(ZERO);correction=ZERO
        if a==2:
            fact=xh**((n-1)*(n-2)//2)
            for g,(_,mm) in M.items():
                if g==0:
                    rect=cadd(rect,cscale(mm[-n],xp(n-1)))
                    rect=cadd(rect,cscale(mm[n],xp(2*n-1)))
                else:
                    assert g==1
                    rect=cadd(rect,mm[-n]);rect=cadd(rect,cscale(mm[n],xp(3*n)))
        elif a in (3,4):
            fact=R**((n-1)*(n-2)//2)
            for g,(_,mm) in M.items():
                k,_=depth_group(a,g)
                aa=cscale(mm[-n],real(R**(n-1+T(k)-k*n)))
                bb=cscale(mm[n],real(R**(n-1+T(k)+k*n)))
                rect=cadd(rect,aa);rect=cadd(rect,cscale(bb,xp(n)))
                const=cadd(const,aa);b=cadd(b,bb)
        else:
            if a<=8:fact=R**((n-2)*(n-3)//2)
            for g,(sigma,mm) in M.items():
                k,corr=depth_group(a,g)
                aa=cscale(mm[-n],real(R**(T(n-1)+T(k)-k*n)/fact))
                bb=cscale(mm[n],real(R**(T(n-1)+T(k)+k*n)/fact))
                const=cadd(const,aa);b=cadd(b,bb)
                if a<=8:
                    rect=cadd(rect,aa);rect=cadd(rect,cscale(bb,xp(n)))
                if corr and n==k:
                    lr=sector(sl,sh,T(n-1));assert lr is not None
                    l,r=lr
                    jc=zzscale(conj(zzadd(l,r)),1/(1+dot(l,r)))
                    correction=zzadd(correction,zzscale(jc,-C0*sigma/fact))
            if a>=9:rect=cadd(const,cscale(b,xp(n)))
        if n==1:
            val+=fact*cmul(p1,rect)[0][0]
            if a!=2:slope_known=cscale(b,real(fact))
        else:
            degree=T(n-1)
            use_sector=(a==4 and n<=3) or (a==5 and n<=3) or (6<=a<=8 and n<=4) or (a==9 and n<=5)
            if a>=10:use_sector=sector(sl,sh,degree) is not None
            if use_sector:
                lr=sector(sl,sh,degree);assert lr is not None
                rho=Q(0) if a<=5 else (m/R)**degree
                rotated=cadd(cmul(phase_box(tl,th,n),rect),cpx(correction))
                val-=fact*sector_bound(rotated,rho,lr)
            else:
                assert correction==ZERO
                val-=fact*cnorm(rect)
            if a!=2:slope_sub+=fact*n*xh**(n-1)*cnorm(b)
    if K==1:
        rr=xh if a==2 else R
        tail=(1+rr**21)*rr**15/(1-rr**6)
    elif K==2:tail=(1+R**35)*R**10/(1-R**5)
    else:tail=2*R**15/(1-R**6)
    val-=tail
    if floor:
        assert xl==xh==Q(root[1])
        bracket=-cmul(p1,slope_known)[0][1]-slope_sub
        val+=min(bracket,0)*(xh-Q(root[0]))
    return val-C0

TARGETS={
1:[['.68','.962','0','1']],2:[['.32','.68','0','1']],3:[['0','.32','0','.6']],
4:[['0','.10','.6','1']],5:[['.10','.15','.6','1'],['.15','.32','.76','1']],
6:[['.15','.17','.6','.76']],7:[['.17','.19','.6','.76']],
8:[['.19','.32','.6','.62'],['.19','.32','.72','.76'],['.31','.32','.62','.72']],
9:[['.19','.215','.62','.72'],['.215','.31','.62','.632'],['.215','.31','.70','.72']],
10:[['.215','.228','.632','.70'],['.228','.31','.632','.633'],['.228','.31','.696','.70']],
11:[['.308','.31','.633','.696']]}

def check_roots(a,parts):
    roots=[list(map(Q,p['root'])) for p in parts]
    targets=[list(map(Q,r)) for r in TARGETS[a]]
    for b in roots:
        assert any(r[0]<=b[0]<b[1]<=r[1] and r[2]<=b[2]<b[3]<=r[3] for r in targets)
    assert sum((b[1]-b[0])*(b[3]-b[2]) for b in roots)==sum((b[1]-b[0])*(b[3]-b[2]) for b in targets)
    for i,b in enumerate(roots):
        for c in roots[i+1:]:
            assert c[1]<=b[0] or c[0]>=b[1] or c[3]<=b[2] or c[2]>=b[3]

def main():
    results={};start=time.monotonic();count=0
    for name,parts in A.items():
        if len(sys.argv)>1 and name not in sys.argv[1:]:continue
        a=int(name[1:]);check_roots(a,parts);summary=[]
        for pi,part in enumerate(parts):
            root=part['root'];_,_,_,_,N,_=settings(a,root)
            check_cover(root,part['covers'])
            mm=[moments(a,rows,N) for rows in part['weights']]
            worst=None;failed=[]
            for ci,row in enumerate(part['covers']):
                floor=len(row)==3
                box=(Q(root[1]),Q(root[1]),Q(row[0]),Q(row[1])) if floor else tuple(map(Q,row[:-1]))
                value=evaluate(a,root,box,mm[row[-1]],floor)
                if worst is None or value<worst[0]:worst=(value,ci,row)
                if value<=0:failed.append({'leaf':ci,'margin':str(value),'approx':float(value),'record':row})
            count+=len(part['covers'])
            rec={'part':pi,'leaves':len(part['covers']),'exact_geometry':True,
                 'minimum_margin_rational':str(worst[0]),'minimum_margin_approx':float(worst[0]),
                 'worst_leaf':worst[1],'worst_record':worst[2],'failures':failed}
            summary.append(rec)
            print(name,'part',pi,'leaves',rec['leaves'],'minimum',rec['minimum_margin_approx'],
                  'failures',len(failed),'seconds',time.monotonic()-start,flush=True)
        results[name]=summary
        (HERE/'a_exact_result.json').write_text(json.dumps(results,indent=2)+'\n')
    results['_metadata']={'arithmetic':'Fraction intervals; exact Gaussian-rational moments enclosed on 2^-96 grid; 2^56 upward square roots',
                          'exact_root_coverage':True,'total_leaves':count,'elapsed_seconds':time.monotonic()-start}
    (HERE/'a_exact_result.json').write_text(json.dumps(results,indent=2)+'\n')
    assert not any(p['failures'] for k,v in results.items() if not k.startswith('_') for p in v)
    print('ALL CHECKS PASSED',count,'leaves',flush=True)

if __name__=='__main__':main()
