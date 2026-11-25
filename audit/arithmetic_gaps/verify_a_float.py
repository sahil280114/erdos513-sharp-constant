"""Independent floating point reconstruction of manuscript Table A.

Diagnostic only: double precision intervals do not constitute directed certificates.
All cover geometry is checked with exact fractions.
"""
import json, math, cmath, sys, time
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'source/anc/A-arithmetic-windows.json'
A = json.loads(SOURCE.read_text())
C0 = 85459/50000
C1 = 171/100

def real(x): return (x,x)
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b):
    p=[x*y for x in a for y in b]
    return (min(p),max(p))
def neg(a): return (-a[1],-a[0])
def cpx(z): return (real(z.real),real(z.imag))
def cadd(a,b): return (add(a[0],b[0]),add(a[1],b[1]))
def cmul(a,b):
    return (add(mul(a[0],b[0]),neg(mul(a[1],b[1]))),add(mul(a[0],b[1]),mul(a[1],b[0])))
def cscale(a,b): return (mul(a[0],b),mul(a[1],b))
def cnorm(a): return math.hypot(max(abs(x) for x in a[0]),max(abs(x) for x in a[1]))
def chi(t): return complex(1-t*t,2*t)/(1+t*t)
def sample(v): return -1+0j if v is None else chi(v/2**18)
def T(n): return n*(n+1)//2

def phase_box(tl,th,n):
    lo,hi=2*n*math.atan(tl),2*n*math.atan(th)
    pts=[cmath.exp(1j*lo),cmath.exp(1j*hi)]
    for j in range(math.floor(lo/(math.pi/2)),math.ceil(hi/(math.pi/2))+1):
        z=j*math.pi/2
        if lo<=z<=hi: pts.append((1,1j,-1,-1j)[j%4])
    return ((min(z.real for z in pts),max(z.real for z in pts)),
            (min(z.imag for z in pts),max(z.imag for z in pts)))

def support(z,rho,lo,hi):
    # Return support of sector in direction -conj(z).
    u=-z.conjugate()
    theta=cmath.phase(u)
    if (theta-lo)%(2*math.pi)<=hi-lo+1e-14: return abs(u)
    p=max((u.conjugate()*cmath.exp(1j*lo)).real,
          (u.conjugate()*cmath.exp(1j*hi)).real)
    return p if p>=0 else rho*p

def sector_bound(box,rho,lo,hi):
    return max(support(complex(x,y),rho,lo,hi) for x in box[0] for y in box[1])

def depth_group(a,g):
    if a<=4: return g,False
    if a==5: return g,g==2
    if g<=1: return g,False
    return (g+2)//2,g%2==1

def moments(a,rows,N):
    if a==1: rows=[[0]+r for r in rows]
    tot=sum(r[1] for r in rows)
    out={}
    for g,p,z,e in rows:
        if g not in out: out[g]=[0.,{j:0j for j in range(-N,N+1)}]
        wt=p/tot; z=sample(z); e=sample(e).conjugate()
        out[g][0]+=wt
        for j in range(-N,N+1):out[g][1][j]+=wt*e*z**j
    return out

def settings(a,root):
    if a==1:return None,None,None,None,6,0
    if a==2:return None,None,None,None,6,1
    if a==3:return .32,0.,0.,.6,6,1
    if a==4:return .32,0.,.6,1.,6,1
    if a==5:return .32,.10,.6,1.,6,2
    if a<=8:return .32,.15,.6,.76,6,2
    if a==9:return .31,.19,.62,.72,8,3
    if a==10:return .31,.215,.632,.70,9,4
    return float(Q(root[1])),.228,.633,.696,9,4

def evaluate(a,root,box,M):
    xl,xh,tl,th=box
    R,m,sl,sh,N,K=settings(a,root)
    xp=lambda n:(xl**n,xh**n)
    p1=phase_box(tl,th,1)
    if a==1:
        mm=M[0][1]
        val=mm[0].real+cmul(p1,cadd(cpx(mm[-1]),cscale(cpx(mm[1]),xp(1))))[0][0]
        tp=C1*C1-2; P=tp/2; rho=math.sqrt(max(0,tp-xl*xl))
        for n in range(2,7):
            val-=rho*P**((n-1)**2//4)*cnorm(cadd(cpx(mm[-n]),cscale(cpx(mm[n]),xp(n))))
        val-=2*rho*P**9/(1-P**3)
        return val-C1

    val=0.
    slope_positive=0j
    for g,(sigma,mm) in M.items():
        k,corrected=depth_group(a,g)
        if a==2:
            val += cscale(cpx(mm[0]),xp(T(k)))[0][0]
        else: val += (R**T(k)*mm[0]).real
        if corrected: val += C0*(1-(.0075 if a==5 else 0))*sigma
    slope_sub=0.
    slope_known=0j
    for n in range(1,N+1):
        fact=1.; const=0j; b=0j; rect=cpx(0j); correction=0j
        if a==2:
            fact=xh**((n-1)*(n-2)//2)
            for g,(_,mm) in M.items():
                if g==0:
                    rect=cadd(rect,cscale(cpx(mm[-n]),xp(n-1)))
                    rect=cadd(rect,cscale(cpx(mm[n]),xp(2*n-1)))
                else:
                    rect=cadd(rect,cpx(mm[-n]))
                    rect=cadd(rect,cscale(cpx(mm[n]),xp(3*n)))
        elif a in (3,4):
            fact=R**((n-1)*(n-2)//2)
            for g,(_,mm) in M.items():
                k,_=depth_group(a,g)
                aa=R**(n-1+T(k)-k*n)*mm[-n]
                bb=R**(n-1+T(k)+k*n)*mm[n]
                rect=cadd(rect,cpx(aa))
                rect=cadd(rect,cscale(cpx(bb),xp(n)))
                const+=aa; b+=bb
        else:
            if a<=8: fact=R**((n-2)*(n-3)//2)
            for g,(sigma,mm) in M.items():
                k,corr=depth_group(a,g)
                aa=R**(T(n-1)+T(k)-k*n)/fact*mm[-n]
                bb=R**(T(n-1)+T(k)+k*n)/fact*mm[n]
                const+=aa; b+=bb
                if a<=8:
                    rect=cadd(rect,cpx(aa)); rect=cadd(rect,cscale(cpx(bb),xp(n)))
                if corr and n==k:
                    lo,hi=T(n-1)*4*math.atan(sl),T(n-1)*4*math.atan(sh)
                    l,r=cmath.exp(1j*lo),cmath.exp(1j*hi)
                    jc=(l.conjugate()+r.conjugate())/(1+(l.conjugate()*r).real)
                    correction-=C0*sigma*jc/fact
            if a>=9: rect=cadd(cpx(const),cscale(cpx(b),xp(n)))

        if n==1:
            val+=fact*cmul(p1,rect)[0][0]
            if a!=2: slope_known=fact*b
        else:
            degree=T(n-1)
            sector=(a==4 and n<=3) or (a==5 and n<=3) or (6<=a<=8 and n<=4) or (a==9 and n<=5) or (a>=10 and degree*4*(math.atan(sh)-math.atan(sl))<math.pi)
            if sector:
                lo,hi=degree*4*math.atan(sl),degree*4*math.atan(sh)
                rho=0. if a<=5 else (m/R)**degree
                rotated=cadd(cmul(phase_box(tl,th,n),rect),cpx(correction))
                val-=fact*sector_bound(rotated,rho,lo,hi)
            else:
                assert abs(correction)<1e-12
                val-=fact*cnorm(rect)
            if a!=2: slope_sub+=fact*n*xh**(n-1)*abs(b)
    if K==1:
        rr=xh if a==2 else R
        tail=(1+rr**21)*rr**15/(1-rr**6)
    elif K==2:tail=(1+R**35)*R**10/(1-R**5)
    else:tail=2*R**15/(1-R**6)
    val-=tail
    if len(box)==4 and xl==xh and float(Q(root[0]))<float(Q(root[1])):
        # Only radial-floor callers supply a degenerate interval in x.
        bracket=-cmul(p1,cpx(slope_known))[0][1]-slope_sub
        val+=min(bracket,0)*(xh-float(Q(root[0])))
    return val-C0

def check_cover(root,covers):
    r=list(map(Q,root)); isfloor=len(covers[0])==3
    boxes=[]
    for row in covers:
        b=list(map(Q,row[:-1]))
        if isfloor: assert r[2]<=b[0]<b[1]<=r[3]
        else:assert r[0]<=b[0]<b[1]<=r[1] and r[2]<=b[2]<b[3]<=r[3]
        boxes.append(b)
    if isfloor:
        b=sorted(boxes)
        assert b[0][0]==r[2] and b[-1][1]==r[3]
        assert all(x[1]==y[0] for x,y in zip(b,b[1:]))
    else:
        assert sum((b[1]-b[0])*(b[3]-b[2]) for b in boxes)==(r[1]-r[0])*(r[3]-r[2])
        boxes.sort()
        for i,b in enumerate(boxes):
            for c in boxes[i+1:]:
                if c[0]>=b[1]:break
                assert c[3]<=b[2] or c[2]>=b[3]
    return True

def main():
    results={}; start=time.time()
    for name,parts in A.items():
        if len(sys.argv)>1 and name not in sys.argv[1:]: continue
        ai=int(name[1:]); summary=[]
        for pi,part in enumerate(parts):
            root=part['root']; _,_,_,_,N,_=settings(ai,root)
            check_cover(root,part['covers'])
            moments_all=[moments(ai,rows,N) for rows in part['weights']]
            vals=[]
            for ci,row in enumerate(part['covers']):
                if len(row)==3:
                    y=float(Q(root[1])); box=(y,y,float(Q(row[0])),float(Q(row[1])))
                else:box=tuple(float(Q(v)) for v in row[:-1])
                vals.append(evaluate(ai,root,box,moments_all[row[-1]]))
            worst=min(range(len(vals)),key=vals.__getitem__)
            rec={'part':pi,'leaves':len(vals),'exact_geometry':True,'min_float_margin':vals[worst],
                 'worst_leaf':worst,'worst_record':part['covers'][worst],
                 'nonpositive_count':sum(x<=0 for x in vals)}
            summary.append(rec);print(name,rec,flush=True)
        results[name]=summary
    results['_elapsed_seconds']=time.time()-start
    (HERE/'a_float_result.json').write_text(json.dumps(results,indent=2)+'\n')

if __name__=='__main__': main()
