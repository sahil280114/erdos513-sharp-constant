"""Rigorous fast angular quadrature using only integer/rational decisions.

The C++ kernel receives coefficient centers rounded at scale 2**30. True
coefficient errors are charged separately using the norm's Lipschitz bound.
Its only floating computation seeds an integer square root which is then
corrected and verified by exact integer comparisons.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from math import factorial,isqrt
import ctypes
import subprocess
import numpy as np

HERE=Path(__file__).resolve().parent
UNIT=2**30
LIB=HERE/'directed_quadrature_kernel.so'
SRC=HERE/'directed_quadrature.cpp'
if not LIB.exists() or LIB.stat().st_mtime<SRC.stat().st_mtime:
    subprocess.run(['g++','-std=c++17','-O3','-shared','-fPIC',str(SRC),'-o',str(LIB)],check=True)
lib=ctypes.CDLL(str(LIB))
_integrate=lib.integrate_integer
_integrate.argtypes=[ctypes.POINTER(ctypes.c_int64),ctypes.c_int,ctypes.c_int,ctypes.c_int,
    ctypes.POINTER(ctypes.c_int64),ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int,
    ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_uint64)]
_integrate.restype=ctypes.c_int


def atan_bounds(inv,n):
    s=sum((-1)**k*F(1,(2*k+1)*inv**(2*k+1)) for k in range(n))
    e=F(1,(2*n+1)*inv**(2*n+1))
    return (s,s+e) if n%2==0 else (s-e,s)


@lru_cache(None)
def pi_bounds():
    a,b=atan_bounds(5,24)
    c,d=atan_bounds(239,8)
    return 16*a-4*d,16*b-4*c


@lru_cache(None)
def phase(t):
    """Integer approximations of exp(i*pi*t), coordinate errors <=2^-30.

    Exact alternating Taylor estimates and exact Machin bounds establish the
    coordinate error assertions; no libm values enter these assertions.
    """
    t=F(t)%2
    quadrant=int(2*t)
    r=t-F(quadrant,2)
    pl,ph=pi_bounds()
    x=(pl+ph)*r/2
    delta=(ph-pl)*r/2
    co=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(16))
    si=sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(16))
    errors=[x**32/factorial(32)+delta,x**33/factorial(33)+delta]
    values=[co,si]
    rotations=[[(1,0),(1,1)],[(-1,1),(1,0)],[(-1,0),(-1,1)],[(1,1),(-1,0)]]
    out=[]
    for sign,k in rotations[quadrant]:
        v=sign*values[k]
        y=v*UNIT+F(1,2)
        z=y.numerator//y.denominator
        assert abs(v-F(z,UNIT))+errors[k]<=F(1,UNIT)
        out.append(z)
    return tuple(out)


@lru_cache(None)
def roots(grid):
    return np.array([phase(F(2*j,grid)) for j in range(grid)],dtype=np.int64)


def upper_root(x,scale=2**50):
    x=F(x)
    assert x>=0
    return F(isqrt(x.numerator*scale*scale//x.denominator)+1,scale)


def normmean(coef,grid=512,lo=-9,kind='euclidean',eta=F(0),zeta=F(0),edges=None,middle=0,coefficient_error=F(0)):
    """Upper bound on the continuous angular mean of the specified norm.

    coef: shape(components,modes,2), integers at scale 2**30.
    coefficient_error: rigorous sum of absolute real/imaginary coefficient
      errors between the actual polynomial and these integer centers.
    Norm kinds: euclidean; graph; ap; two_extra. All returned quantities are
    exact Fraction bounds, with 2*pi<44/7 in the interpolation curvature term.
    """
    coef=np.ascontiguousarray(coef,dtype=np.int64)
    assert coef.ndim==3 and coef.shape[2]==2
    comps,modes,_=coef.shape
    # These bounds make every signed 128-bit DFT accumulator safe before the
    # kernel's finer, sample-specific energy checks.
    assert modes<=1024 and all(abs(int(x))<2**50 for x in coef.flat)
    hi=lo+modes-1
    if edges is None: edges=[(i,j) for i in range(comps) for j in range(i+1,comps)]
    edgemask=sum(1<<(4*i+j) for i,j in edges)
    typ={'euclidean':0,'graph':1,'ap':2,'two_extra':3}[kind]
    eta,zeta=F(eta),F(zeta)
    tab=roots(grid)
    out=ctypes.c_uint64()
    code=_integrate(coef.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),comps,lo,hi,
        tab.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),grid,typ,
        eta.numerator,eta.denominator,zeta.numerator,zeta.denominator,edgemask,middle,ctypes.byref(out))
    if code:raise ArithmeticError(('integer quadrature range check',code))
    sampled=F(out.value,grid*2**35)
    # Each root coordinate has error <=2^-30. Sum of coordinatewise absolute
    # coefficient parts bounds root propagation. Complex error <=2*2^-30.
    root_error=F(2*sum(abs(int(x)) for x in coef.flat),UNIT*UNIT)
    # Each sampled real/imaginary coordinate was rounded down at scale2^35.
    # sqrt(2*components) <= components for components>=2, <=2 for one.
    sample_round_error=F(max(2,comps),2**35)
    curvature_numerator=0
    shifts=[]
    for component in coef:
        energies=[int(x)**2+int(y)**2 for x,y in component]
        options=[(sum(e*(n-s)**4 for n,e in zip(range(lo,hi+1),energies)),s) for s in range(lo,hi+1)]
        best,s=min(options)
        curvature_numerator+=best
        shifts.append(s)
    curvature=F(44,7)**2/(12*grid*grid)*upper_root(F(curvature_numerator,UNIT*UNIT))
    total=sampled+root_error+sample_round_error+curvature+F(coefficient_error)
    return total,dict(sampled=sampled,root_error=root_error,sample_round_error=sample_round_error,
        curvature=curvature,coefficient_error=F(coefficient_error),shifts=shifts)
