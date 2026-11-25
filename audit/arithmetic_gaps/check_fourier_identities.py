"""Numerical sanity check of Section12 Fourier identities on finite cycles.

Direct product differentiation is compared to quadratic Fourier symbols, using
trigonometric sums instead of the manuscript's polynomial quotient recurrence.
This is a floating-point diagnostic, NOT a directed certificate or formal proof.
"""
from pathlib import Path
import numpy as np
import math, cmath, json

HERE=Path(__file__).resolve().parent
W=.28025*complex(.43461**2-1,2*.43461)/(1+.43461**2)
HRET=.96
N=8

def tri(n):return n*(n+1)//2
def base(x):
    h=hp=0j
    for n in range(N+1):
        j=2*n+1;p=W**tri(n)
        h+=2*p*math.cos(j*x);hp-=2*j*p*math.sin(j*x)
    return h,hp

def direct(v,x,which):
    period=len(v);h,hp=base(x)
    u=np.zeros(period,complex);up=u.copy();e2=u.copy()
    for k in range(period):
        for n in range(1,N+1):
            j=2*n+1;t=tri(n)
            for sign in (1,-1):
                vs=np.array([v[(k+r if sign==1 else k-1-r)%period] for r in range(n)])
                mm=np.arange(n,0,-1)
                s1=np.dot(mm,vs);s2=np.dot(mm,vs*vs)
                phase=cmath.exp(sign*1j*j*x)
                uu=phase*W**(t-1)*s1
                u[k]+=uu;up[k]+=sign*1j*j*uu
                if t>=2:e2[k]+=phase*W**(t-2)*(s1*s1-s2)/2
    ell=2*(h.conjugate()*u).real
    ellp=2*(hp.conjugate()*u+h.conjugate()*up).real
    kp=(2.8*.625,.2*.7)[which];cq=(.031*.25,.034*.75)[which]
    return (2*(h.conjugate()*e2).real+HRET*abs(u)**2+kp*ell**2+cq*ellp**2).mean()

def symbol(x,omega,which):
    h,hp=base(x);uc=vs=ucp=vsp=zr=0j
    for n in range(1,N+1):
        j=2*n+1;t=tri(n);m=np.arange(n,0,-1);r=np.arange(n)
        pc=sum(m*np.cos((r+.5)*omega));ps=sum(m*np.sin((r+.5)*omega))
        co,si=math.cos(j*x),math.sin(j*x)
        uc+=2*W**(t-1)*co*pc;vs+=2*W**(t-1)*si*ps
        ucp-=2*j*W**(t-1)*si*pc;vsp+=2*j*W**(t-1)*co*ps
        if n>=2:
            kn=sum(mm*(mm-1)/2 for mm in m)
            kn+=sum(m[r]*m[s]*math.cos((s-r)*omega) for r in range(n) for s in range(r+1,n))
            zr+=W**(t-2)*co*kn
    z=4*h.conjugate()*zr
    mat=HRET*(abs(uc)**2+abs(vs)**2)*np.eye(2)+np.array([[z.real,-z.imag],[-z.imag,-z.real]])
    row=lambda z:np.array([z.real,-z.imag])
    ru=row(2*h.conjugate()*uc);rv=row(2j*h.conjugate()*vs)
    du=row(2*(hp.conjugate()*uc+h.conjugate()*ucp))
    dv=row(2j*(hp.conjugate()*vs+h.conjugate()*vsp))
    kp=(2.8*.625,.2*.7)[which];cq=(.031*.25,.034*.75)[which]
    return mat+kp*(np.outer(ru,ru)+np.outer(rv,rv))+cq*(np.outer(du,du)+np.outer(dv,dv))

def spectral(v,x,which):
    period=len(v)
    f=np.stack([np.fft.fft(v.real)/period,np.fft.fft(v.imag)/period],axis=1)
    return sum((f[k].conjugate()@symbol(x,2*math.pi*k/period,which)@f[k]).real for k in range(period))

def main():
    rng=np.random.default_rng(513);results=[]
    for period in (1,2,3,4,5,6,7,8,13):
        for case in range(6):
            if case==0:v=np.ones(period,dtype=complex)*(1+.3j)
            elif case==1:v=np.array([(-1)**k*(.4+.8j) for k in range(period)])
            else:v=rng.normal(size=period)+1j*rng.normal(size=period)
            for which,x in [(0,0.),(1,math.acos(math.sqrt(.638)))]:
                lhs=(direct(v,x,which)+direct(v,-x,which))/2
                rhs=spectral(v,x,which)
                error=abs(lhs-rhs);tol=2e-12*max(1.,abs(lhs),abs(rhs))
                assert error<tol,(period,case,which,lhs,rhs,error,tol)
                results.append({'period':period,'case':case,'angle_type':which,'absolute_error':error,'relative_error':error/max(1.,abs(lhs),abs(rhs))})
    out={'scope':'Floating diagnostic only; direct differentiated products vs trigonometric Fourier matrices',
         'cases':len(results),'maximum_absolute_error':max(r['absolute_error'] for r in results),
         'maximum_relative_error':max(r['relative_error'] for r in results),'results':results,'status':'PASS'}
    (HERE/'fourier_identity_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k!='results'})

if __name__=='__main__':main()
