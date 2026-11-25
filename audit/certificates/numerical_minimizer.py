#!/usr/bin/env python3
"""High-precision numerical cross-check only; not an interval certificate."""
import mpmath as mp
import json
from pathlib import Path

mp.mp.dps=60
N=18


def R(q,t,y):
    w=q*(t*t-1+2j*t)/(1+t*t)
    a,b=mp.mpf(1),4*y-3
    value=mp.mpc(a)+w*b
    for n in range(2,N+1):
        a,b=b,(4*y-2)*b-a
        value+=w**(n*(n+1)//2)*b
    return 4*y*abs(value)**2


def equations(q,t,y):
    q0=mp.diff(lambda x:R(x,t,1),q)
    t0=mp.diff(lambda x:R(q,x,1),t)
    q1=mp.diff(lambda x:R(x,t,y),q)
    t1=mp.diff(lambda x:R(q,x,y),t)
    return mp.diff(lambda x:R(q,t,x),y),R(q,t,1)-R(q,t,y),q0*t1-t0*q1


if __name__=='__main__':
    q,t,y=mp.findroot(equations,(mp.mpf('.28025449'),mp.mpf('.43460175'),mp.mpf('.63804001')))
    A=mp.sqrt(R(q,t,1))
    result={'kind':'high precision numerical cross-check only; not a certificate',
        'series_truncation':N,'q':mp.nstr(q,57),'t':mp.nstr(t,57),'y':mp.nstr(y,57),
        'A':mp.nstr(A,57),'B':mp.nstr(1/A,57),
        'equation_residuals':[mp.nstr(v,57) for v in equations(q,t,y)]}
    Path(__file__).with_name('minimizer_numerical.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
