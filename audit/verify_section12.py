"""Independent exact interval checks for the final spectral comparison.

All acceptance decisions use outward-rounded integer intervals, scale 2**60.
The interval primitives were independently written for this audit; no author
verification program is used. Truncation error is checked with rational bounds.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt, comb
import sys,json,time
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE/'certificates'))
from verify_section4_derivatives import I,C,SCALE,ZERO,ONE

TAIL=I.of('-0.000000000001','0.000000000001')
Q=I.of('.28010','.28040')
T=I.of('.43450','.43472')
WP=C((T.square()-1)/(1+T.square()),2*T/(1+T.square()))*Q
POW=[C.coerce(1)]
for _ in range(36):POW.append(POW[-1]*WP)

def conj(z):return C(z.re,-z.im)
def sqrt_interval(x):
    assert x.lo>=0
    lo=isqrt(x.lo*SCALE); hi=isqrt(x.hi*SCALE)
    if hi*hi<x.hi*SCALE:hi+=1
    return I(lo,hi)
def modulus(z):return sqrt_interval(z.norm2())
def realrow(z):return (z.re,-z.im)
def times_i(z):return C(-z.im,z.re)
def outer(a):return (a[0].square(),a[0]*a[1],a[1].square())
def mscale(a,s):return tuple(x*s for x in a)
def madd(a,b):return tuple(x+y for x,y in zip(a,b))
def tri(n):return n*(n+1)//2

def angular(y):
    co=[ONE,4*y-3];si=[ONE,4*y-1]
    for n in range(1,8):
        co.append((4*y-2)*co[-1]-co[-2])
        si.append((4*y-2)*si[-1]-si[-2])
    cy=sqrt_interval(y);sy=sqrt_interval(1-y)
    co=[cy*p for p in co];si=[sy*p for p in si]
    h=hp=hpp=hw=C.coerce(0)
    for n in range(9):
        j=2*n+1; t=tri(n)
        h=h+POW[t]*(2*co[n])
        hp=hp+POW[t]*(-2*j*si[n])
        hpp=hpp+POW[t]*(-2*j*j*co[n])
        if t:hw=hw+POW[t-1]*(2*t*co[n])
    return co,si,*(z.widen(TAIL) for z in (h,hp,hpp,hw))

def weight_tests(y):
    _,_,h,hp,_,hw=angular(y)
    _,_,h0,_,_,hw0=angular(ONE)
    g0=h0.dot(hw0)*2;g1=h.dot(hw)*2
    return (g0,-g1,-g1*F(18,25)-g0*F(7,25),
            g0*F(3,10)+g1*F(7,10),I.of(F(6,5))-modulus(hp))

def window_test(y,L):
    _,_,h,hp,hpp,_=angular(y)
    e=F(101,4000);A=F(171,100);A1=F(13,5);Ax=F(91,10);Axx=F(34)
    lower=h.dot(hpp)*2+hp.norm2()*2
    lower=lower-modulus(hp)*(4*e*Ax)
    lower=lower-(I.of(A*Axx)+modulus(hpp)*A1+e*A1*Axx)*(2*e)+L
    return (lower,)

def spectral_at(y,X,which):
    co,si,h,hp,_,_=angular(y)
    cc=[ONE,2*X-1];ss=[ONE,2*X+1];cheb=[ONE,X]
    for r in range(1,7):
        cc.append(2*X*cc[-1]-cc[-2])
        ss.append(2*X*ss[-1]-ss[-2])
        cheb.append(2*X*cheb[-1]-cheb[-2])
    u=v=up=vp=zraw=C.coerce(0)
    for n in range(1,9):
        pn=sum((n-r)*cc[r] for r in range(n))
        sn=sum((n-r)*ss[r] for r in range(n))
        j=2*n+1;tn=tri(n)
        u=u+POW[tn-1]*(2*co[n]*pn)
        v=v+POW[tn-1]*(2*si[n]*sn)
        up=up+POW[tn-1]*(-2*j*si[n]*pn)
        vp=vp+POW[tn-1]*(2*j*co[n]*sn)
        if n>=2:
            kn=I.of(sum(comb(n-r,2) for r in range(n)))
            for r in range(n):
                for s in range(r+1,n):kn=kn+cheb[s-r]*((n-r)*(n-s))
            zraw=zraw+POW[tn-2]*(co[n]*kn)
    u,v,up,vp,zraw=(z.widen(TAIL) for z in (u,v,up,vp,zraw))
    z=conj(h)*zraw*4
    energy=u.norm2()*((1+X)/2)+v.norm2()*((1-X)/2)
    mat=(energy*F(24,25)+z.re,-z.im,energy*F(24,25)-z.re)
    ru=realrow(conj(h)*u*2);rv=realrow(times_i(conj(h)*v*2))
    rdu=realrow((conj(hp)*u+conj(h)*up)*2)
    rdv=realrow(times_i((conj(hp)*v+conj(h)*vp)*2))
    value=madd(mscale(outer(ru),(1+X)/2),mscale(outer(rv),(1-X)/2))
    derivative=madd(mscale(outer(rdu),(1+X)/2),mscale(outer(rdv),(1-X)/2))
    kp=(F(14,5)*F(5,8),F(1,5)*F(7,10))[which]
    cq=(F(31,1000)*F(1,4),F(17,500)*F(3,4))[which]
    return madd(madd(mat,mscale(value,kp)),mscale(derivative,cq))

def spectral_tests(xb,yb):
    X=I.of(*xb);Y=I.of(*yb)
    m0=spectral_at(ONE,X,0);m1=spectral_at(Y,X,1)
    out=[]
    for lam in (F(7,25),F(3,10)):
        a,b,c=madd(mscale(m0,lam),mscale(m1,1-lam))
        a=a-F(4,3);c=c-F(4,3)
        out.extend((a,c,a*c-b.square()))
    return out

def one_dim_cover(lo,hi,test,maxdepth=30):
    todo=[(F(lo),F(hi),0)];leaves=[]
    while todo:
        a,b,d=todo.pop();vals=test(I.of(a,b));minimum=min(v.lo for v in vals)
        if minimum>0:leaves.append((a,b,d,minimum))
        else:
            assert d<maxdepth,('unresolved',a,b,d,minimum/SCALE)
            m=(a+b)/2;todo.extend([(m,b,d+1),(a,m,d+1)])
    return {'leaves':len(leaves),'depth':max(z[2] for z in leaves),
            'minimum_lower_numerator':min(z[3] for z in leaves),'denominator':SCALE,
            'minimum_display':min(z[3] for z in leaves)/SCALE}

def rational_constants():
    R=F(153,500);e=F(101,4000);A=F(171,100)
    center=C(I.of(F(-191206,10**6)),I.of(F(204897,10**6)))
    distance2=(WP-center).norm2()
    assert F(distance2.hi,SCALE)<F(1,4000)**2
    disk_slack=(R-F(1,40))**2-F(191206**2+204897**2,10**12)
    assert disk_slack>0
    first=2*10**6*19**2*R**42
    ratio=16*R**10
    assert ratio<F(1,2) and 2*first<F(1,10**12)
    maj=[F(0) for _ in range(6)]
    for n in range(1,9):
        t=tri(n);j=2*n+1
        for k in range(3):maj[k]+=2*j**k*t*R**(t-1)
        if t>=2:
            maj[3]+=2*comb(t,2)*R**(t-2)
            maj[4]+=2*j*comb(t,2)*R**(t-2)
        if t>=3:maj[5]+=2*comb(t,3)*R**(t-3)
    constants=[F(13,5),F(91,10),F(34),F(211,100),F(111,10),F(161,50)]
    slacks=[c-v-F(1,10**12) for c,v in zip(constants,maj)]
    assert all(s>0 for s in slacks)
    A1,Ax,Axx,B2,Bx,B3=constants
    Dmax=F(111,500);h=F(24,25)
    assert 2*A*A1*e-(A1*e)**2<Dmax
    rows=[]
    for K,c,d,s,L,b,p,q in [(F(14,5),F(31,1000),F(3,20),F(1,6),F(6),F(0),F(5,8),F(1,4)),
                            (F(1,5),F(17,500),F(7,100),F(7,100),F(14),F(6,5),F(7,10),F(3,4))]:
        gamma=s-L*s*s/2
        step=s*2*e*(A*Ax+b*A1+e*A1*Ax)
        cap_slack=1-K*Dmax-c/gamma
        bf=e*(2*A*B2+A1*A1)
        bd=2*e*(A*Bx+b*B2+A1*Ax)
        err=2*A*e*B3+h/(1-h)*(e*B2)**2+K*p/(1-p)*bf**2+c*q/(1-q)*bd**2
        assert gamma>0 and step<d and cap_slack>0 and err<1
        rows.append({'step_slack':str(d-step),'cap_slack':str(cap_slack),'error_slack':str(1-err),'error_slack_display':float(1-err)})
    return {'minimizer_center_distance_squared':distance2.out(),
            'center_disk_modulus_slack':str(disk_slack),
            'tail_twice_first':str(2*first),'tail_ratio':str(ratio),
            'six_constant_slacks':list(map(str,slacks)),'scalar_tests':rows}

def phase_synchronization():
    """The four exact corner bounds used between Tables A3 and A4."""
    R=F(8,25);c=F(161,289);C0=F(85459,50000)
    e=R**6+R**15/(1-R**6)
    h=R**3+R**6+2*R**10/(1-R**5)
    smax=R*F(240,289)
    slacks=[]
    assert 3*R/c-1>0  # separate convexity of the bracket
    for s1 in (F(0),smax):
        for s2 in (F(0),smax):
            bracket=(3*R/c-1)*(s1*s1+s2*s2)-2*s1*s2+2*h*(s1+s2)+6*e
            slack=3-C0*C0-F(3,1000)-bracket
            assert slack>0
            slacks.append(str(slack))
    return {'corner_slacks_beyond_0.003':slacks}

def main():
    start=time.monotonic();out={'arithmetic':'exact outward2**60 integer intervals',
          'rational_constants':rational_constants(),'phase_synchronization':phase_synchronization()}
    out['weight_cover']=one_dim_cover('.633','.643',weight_tests)
    print('Weight',out['weight_cover'],flush=True)
    out['zero_window']=one_dim_cover(F(391,400),1,lambda y:window_test(y,6))
    out['interior_window']=one_dim_cover(F(563,1000),F(713,1000),lambda y:window_test(y,14))
    print('Windows',out['zero_window'],out['interior_window'],flush=True)
    todo=[((F(-1),F(1)),(F(633,1000),F(643,1000)),0)]
    leaves=[]
    while todo:
        xb,yb,d=todo.pop();vals=spectral_tests(xb,yb);minimum=min(v.lo for v in vals)
        if minimum>0:
            leaves.append((xb,yb,d,minimum))
        else:
            assert d<25,('spectral unresolved',xb,yb,d,minimum/SCALE)
            if xb[1]-xb[0]>=3*(yb[1]-yb[0]):
                mid=sum(xb)/2;todo.extend([((mid,xb[1]),yb,d+1),((xb[0],mid),yb,d+1)])
            else:
                mid=sum(yb)/2;todo.extend([(xb,(mid,yb[1]),d+1),(xb,(yb[0],mid),d+1)])
    out['spectral_cover']={'leaves':len(leaves),'depth':max(v[2] for v in leaves),
          'minimum_lower_numerator':min(v[3] for v in leaves),'denominator':SCALE,
          'minimum_display':min(v[3] for v in leaves)/SCALE,
          'all_boxes':[[*[str(q) for q in xb],*[str(q) for q in yb],d,v] for xb,yb,d,v in leaves]}
    out['status']='PASS';out['seconds']=time.monotonic()-start
    (BASE/'section12_result.json').write_text(json.dumps(out,indent=2))
    print(json.dumps({k:({q:w for q,w in v.items() if q!='all_boxes'} if isinstance(v,dict) else v) for k,v in out.items()},indent=2),flush=True)

if __name__=='__main__':main()
