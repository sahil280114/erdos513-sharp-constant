"""Independent exact-rational replay of Section 11.4, Table K.

No code from the manuscript is executed. All complex coordinates use Fraction;
square roots are rounded upward on the stated 2**56 grid.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from itertools import product
from collections import Counter
import json
import time

BASE = Path(__file__).resolve().parent
S48, S56 = 2**48, 2**56
C0, R, M = F(85459,50000), F(308,1000), F(228,1000)
ZERO, ONE = (F(0),F(0)), (F(1),F(0))

def add(a,b): return (a[0]+b[0], a[1]+b[1])
def sub(a,b): return (a[0]-b[0], a[1]-b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def scale(a,s): return (a[0]*s,a[1]*s)
def conj(a): return (a[0],-a[1])
def norm2(a): return a[0]*a[0]+a[1]*a[1]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def power(a,n):
    if n<0: return power(conj(a),-n)  # Only used on unit complex numbers.
    z=ONE
    while n:
        if n&1: z=mul(z,a)
        a=mul(a,a); n//=2
    return z
def chi(t):
    if t is None: return (F(-1),F(0))
    d=1+t*t
    return ((1-t*t)/d,2*t/d)
def sqrt_up(x):
    assert x>=0
    a=x.numerator*S56*S56; b=x.denominator
    s=isqrt(a//b)
    if s*s*b<a: s+=1
    assert s*s*b>=a and (s==0 or (s-1)*(s-1)*b<a)
    return F(s,S56)
def abs_up(z): return sqrt_up(norm2(z))
def floor48(z): return tuple(F((v*S48).__floor__(),S48) for v in z)
def tri(n): return n*(n+1)//2

L=power(chi(F(633,1000)),2)
U=power(chi(F(696,1000)),2)
SECTORS={n:(power(L,tri(n-1)),power(U,tri(n-1)),(M/R)**tri(n-1))
         for n in range(2,7)}
J=scale(conj(add(L,U)),1/(1+dot(L,U)))
TAIL=2*R**15/(1-R**6)
ROUND_ALLOWANCE=F(118,S48)

def support(z,n):
    if n==7: return abs_up(z)
    l,r,rho=SECTORS[n]
    u=(-z[0],z[1])
    if cross(l,u)>=0 and cross(u,r)>=0: return abs_up(u)
    p=max(dot(u,l),dot(u,r))
    return p if p>=0 else rho*p

GROUPS={1:('L',0),2:('L',1),3:('L',2),4:('L',2),
        5:('P',0),6:('P',1),7:('P',2),8:('P',2)}

def make_coefficients(rows):
    assert all(len(row)==4 and row[0] in range(9) and row[1]>0 for row in rows)
    total=sum(row[1] for row in rows)
    mm={(g,n):ZERO for g in range(9) for n in range(-7,9)}
    sigma={g:F(0) for g in range(9)}
    for g,weight,zv,ev in rows:
        z=chi(None if zv is None else F(zv,2**18))
        eta=chi(None if ev is None else F(ev,2**18))
        w=F(weight,total); sigma[g]+=w
        for n in range(-7,9):
            mm[g,n]=add(mm[g,n],scale(mul(conj(eta),power(z,n)),w))
    cb=add(mm[0,0],mm[0,1]); cx=cy=ZERO
    for g,(side,k) in GROUPS.items():
        if side=='L':
            cb=add(cb,scale(mm[g,0],R**tri(k)))
            cx=add(cx,scale(mm[g,1],R**(tri(k)+k)))
        else:
            cb=add(cb,scale(mm[g,1],R**tri(k)))
            cy=add(cy,scale(mm[g,0],R**(tri(k)+k)))
        if g in (4,8): cb=add(cb,(C0*sigma[g],F(0)))
    sides=[]
    for side in ('L','P'):
        nn=[]
        for n in range(1,8):
            mode=-n if side=='L' else n+1
            a=ZERO; d=ZERO; b=scale(mm[0,mode],R**tri(n-1))
            for g,(gs,k) in GROUPS.items():
                if gs==side: a=add(a,scale(mm[g,mode],R**(tri(k)+tri(n-1)-k*n)))
                else: d=add(d,scale(mm[g,mode],R**(tri(k)+tri(n-1)+k*(n+1))))
            e=scale(J,-C0*sigma[4 if side=='L' else 8]) if n==2 else ZERO
            nn.append(tuple(map(floor48,(a,b,d,e))))
        sides.append(nn)
    return (floor48(cb),floor48(cx),floor48(cy),*sides)

def side_value(coeffs,x,t,y):
    phase=power(chi(t),2); phase_n=ONE
    ans=F(0)
    for n,(a,b,d,e) in enumerate(coeffs,1):
        phase_n=mul(phase_n,phase)
        z=add(mul(phase_n,add(a,scale(add(b,scale(d,y**(n+1))),x**n))),e)
        ans+=z[0] if n==1 else -support(z,n)
    return ans

def side_error(coeffs,xb,tb,yb):
    xl,xh=xb; yl,yh=yb; tl,th=tb
    ex=ey=et=F(0)
    for n,(a,b,d,e) in enumerate(coeffs,1):
        bnorm=max(abs_up(add(b,scale(d,y**(n+1)))) for y in yb)
        anorm=max(abs_up(add(a,scale(add(b,scale(d,y**(n+1))),x**n))) for x,y in product(xb,yb))
        if n>1: ex+=n*(n-1)*xh**(n-2)*bnorm
        ey+=n*(n+1)*xh**n*yh**(n-1)*abs_up(d)
        et+=(n*n*(4/(1+tl*tl))**2+3*n)*anorm
    return (ex*(xh-xl)**2+ey*(yh-yl)**2+et*(th-tl)**2)/8

def check_leaf(coeff,box):
    cb,cx,cy,lc,rc=coeff
    xb,tb,yb,sb=box
    vals=[]
    for x,t,y,s in product(xb,tb,yb,sb):
        v=cb[0]+cx[0]*x+cy[0]*y
        v+=side_value(lc,x,t,y)+side_value(rc,y,s,x)
        vals.append(v)
    err=side_error(lc,xb,tb,yb)+side_error(rc,yb,sb,xb)
    value=min(vals)-err-TAIL-ROUND_ALLOWANCE
    return value-C0

def collect_leaves(tree):
    i=0; leaves=[]; counts=Counter()
    root=((M,R),(F(633,1000),F(696,1000)),(M,R),(F(633,1000),F(696,1000)))
    center=(F(-191206,10**6),F(204897,10**6))
    def visit(box,depth,branch):
        nonlocal i
        entry=tree[i];i+=1
        if entry in range(4):
            lo,hi=box[entry];mid=(lo+hi)/2
            for bit,interval in enumerate(((lo,mid),(mid,hi))):
                child=list(box);child[entry]=interval
                visit(tuple(child),depth+1,(branch+(bit,))[:2])
        elif entry==-2:
            assert box[0][0]>box[2][1], ('bad ordering leaf',box)
            counts['ordering']+=1
        elif entry==-1:
            for rb,pb in ((box[0],box[1]),(box[2],box[3])):
                for rad,phase in product(rb,pb):
                    z=scale(power(chi(phase),2),rad)
                    assert norm2(sub(z,center))<F(1,40)**2, ('bad disk leaf',box)
                assert dot(center,power(chi(pb[0]),2))>0
                assert dot(center,power(chi(pb[1]),2))>0
            counts['disk']+=1
        else:
            assert entry>=4
            counts['comparison']+=1
            leaves.append((entry-4,box,branch))
    visit(root,0,())
    assert i==len(tree)
    assert counts=={'ordering':69,'disk':103,'comparison':935},counts
    return leaves,counts

def enc_coeff(c):
    if isinstance(c,tuple) or isinstance(c,list):return [enc_coeff(x) for x in c]
    return str(c)
def dec_coeff(c):
    if isinstance(c,list):return tuple(dec_coeff(x) for x in c)
    return F(c)

def main():
    started=time.monotonic()
    data=json.loads((BASE/'source/anc/K-adjacent-pairs.json').read_text())
    leaves,counts=collect_leaves(data['tree'])
    print('Tree and all 172 non-comparison leaves verified:',dict(counts),flush=True)
    cache=BASE/'k_coefficients_exact.json'
    if cache.exists():coefficients=dec_coeff(json.loads(cache.read_text()))
    else:
        coefficients=[]
        for i,rows in enumerate(data['weights']):
            coefficients.append(make_coefficients(rows))
            if (i+1)%40==0:print('Exact coefficient tables',i+1,flush=True)
        cache.write_text(json.dumps(enc_coeff(coefficients)))
    minima={};failures=[]
    for i,(idx,box,branch) in enumerate(leaves):
        margin=check_leaf(coefficients[idx],box)
        key=''.join(map(str,branch))
        if key not in minima or margin<minima[key]['margin']:
            minima[key]={'margin':margin,'leaf':i,'weights':idx,'box':box}
        if margin<=0:
            failures.append({'leaf':i,'weights':idx,'margin':str(margin),'approx':float(margin),'box':[[str(z) for z in b] for b in box]})
            print('FAIL',failures[-1],flush=True)
        if (i+1)%25==0:print('Leaves',i+1,'minimum',min(float(m['margin']) for m in minima.values()),'seconds',time.monotonic()-started,flush=True)
    result={'source':'Hexagon2611.00583v1, Section11.4, TableK','arithmetic':'Fraction with exact upward2**56 square roots; coefficient floor2**48','counts':dict(counts),'comparison_count':len(leaves),'failures':failures,'minima':{k:{'margin':str(v['margin']),'approx':float(v['margin']),'leaf':v['leaf'],'weights':v['weights'],'box':[[str(z) for z in b] for b in v['box']]} for k,v in minima.items()},'seconds':time.monotonic()-started}
    (BASE/'k_replay_result.json').write_text(json.dumps(result,indent=2))
    print(json.dumps({k:v for k,v in result.items() if k!='failures'},indent=2),flush=True)
    assert not failures

if __name__=='__main__':main()
