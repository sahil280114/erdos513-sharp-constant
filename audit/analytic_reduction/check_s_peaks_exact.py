"""Directed full replay of every S-peaks angular comparison.

Uses exact integer brackets for rational powers, fixed-point coefficient
intervals, rational derivative bounds, and the independent integer quadrature
kernel in ../certificates/. Does not execute author-supplied code.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import isqrt
import json,sys
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
OUT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'certificates'))
from directed_quadrature import normmean,phase
from check_s_peaks import make_columns

W=2**48
RAW=2**30
SHIFT=2**18
C=F(171,100)

def ceil_div(a,b): return -((-a)//b)
def fixed(x):
    x=F(x)
    return x.numerator*W//x.denominator,ceil_div(x.numerator*W,x.denominator)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def mul(a,b):
    v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]
    return min(v)//W,ceil_div(max(v),W)
def pmul(a,b): return ceil_div(a*b,W)
def upper_sqrt(x):
    r=isqrt(x)
    return r+(r*r<x)

@lru_cache(None)
def power_iv(base,exponent):
    base,exponent=F(base),F(exponent)
    if exponent==0:return W,W
    if base==0:
        assert exponent>0
        return 0,0
    assert base>0
    if exponent<0:base,exponent=1/base,-exponent
    j,k=exponent.numerator,exponent.denominator
    lhs_multiplier=base.denominator**j
    rhs=base.numerator**j*W**k
    # The float is only a seed; exact integer inequalities establish the bracket.
    seed=int(float(base)**float(exponent)*W)
    while seed**k*lhs_multiplier>rhs:seed-=1
    while (seed+1)**k*lhs_multiplier<=rhs:seed+=1
    assert seed**k*lhs_multiplier<=rhs<(seed+1)**k*lhs_multiplier
    return seed,seed+(seed**k*lhs_multiplier!=rhs)

def fact_iv(e,point,name):
    a,b=point[:2]
    u=point[2] if name=='Coincident-4' else F(0)
    p,dp,q,dq=e
    return mul(power_iv(a,F(p)+dp*u),power_iv(b,F(q)+dq*u))

def int_row(name,row):
    nc=2 if name.startswith('Coincident') else 3
    weights=np.array(row['weights'],dtype=np.int64)
    if nc==3: weights=np.stack([weights,np.zeros_like(weights)],axis=-1)
    return weights.reshape(3,nc,-1,2)

def coeff_iv(value):
    x=int(value)*SHIFT
    return x,x

def transport(raw,columns,point,name):
    # Python integer interval endpoints, avoiding any fixed-width overflow.
    co=np.empty(raw.shape+(2,),dtype=object)
    for ix in np.ndindex(raw.shape):co[ix]=coeff_iv(raw[ix])
    N=(0,0)
    if name.startswith('Coincident'):
        re,im=phase(point[-1])
        ph=[((re-1)*SHIFT,(re+1)*SHIFT),((im-1)*SHIFT,(im+1)*SHIFT)]
    for ci,ni,pivot,known,phased,exps in columns:
        g=[fact_iv(e,point,name) for e in exps]
        if known:
            for k in range(3):N=add(N,mul(coeff_iv(raw[k,ci,ni,0]),g[k]))
            if phased:
                for k in range(3):
                    re=coeff_iv(raw[k,ci,ni,0]);im=coeff_iv(raw[k,ci,ni,1])
                    co[k,ci,ni,0]=add(mul(re,ph[0]),neg(mul(im,ph[1])))
                    co[k,ci,ni,1]=add(mul(re,ph[1]),mul(im,ph[0]))
        else:
            for part in range(2):
                v=(0,0)
                for k in range(3):
                    if k!=pivot:v=add(v,mul(coeff_iv(raw[k,ci,ni,part]),g[k]))
                co[pivot,ci,ni,part]=neg(v)
    centers=np.empty(raw.shape,dtype=np.int64)
    errs=[0,0,0]
    for ix in np.ndindex(raw.shape):
        lo,hi=co[ix]
        center=(lo+hi)//(2*SHIFT)
        centers[ix]=center
        errs[ix[0]]+=max(abs(lo-center*SHIFT),abs(hi-center*SHIFT))
    return centers,N[0],errs

@lru_cache(None)
def log_upper(x):
    z=(1-x)/(1+x)
    return 2*(sum(z**(2*j+1)/F(2*j+1) for j in range(6))+z**13/(13*(1-z*z)))

def factor_bounds(e,box,name):
    (a0,a1),(b0,b1)=box[:2]
    u0,u1=box[2] if name=='Coincident-4' else (F(0),F(0))
    p,dp,q,dq=e
    p0,p1=sorted((F(p)+dp*u0,F(p)+dp*u1))
    q0,q1=sorted((F(q)+dq*u0,F(q)+dq*u1))
    def scalar_second(lo,hi):
        vals=[abs(lo*(lo-1)),abs(hi*(hi-1))]
        if lo<=F(1,2)<=hi:vals.append(F(1,4))
        return max(vals)
    ap=power_iv(a1,p0)[1];bp=power_iv(b1,q0)[1]
    aa=scalar_second(p0,p1);bb=scalar_second(q0,q1)
    A=0 if aa==0 else pmul(pmul(fixed(aa)[1],power_iv(a0 if p0<2 else a1,p0-2)[1]),bp)
    B=0 if bb==0 else pmul(pmul(fixed(bb)[1],ap),power_iv(b0 if q0<2 else b1,q0-2)[1])
    ds=[A,B]
    if name=='Coincident-4':
        logs=abs(dp)*fixed(log_upper(a0))[1]+abs(dq)*fixed(log_upper(b0))[1]
        ds.append(pmul(pmul(ap,bp),ceil_div(logs*logs,W)))
    if name.startswith('Coincident'):ds.append(0)
    return ds

def interpolation(raw,columns,box,name):
    ndim=len(box)
    DN=[0]*ndim
    DK=[[0]*3 for _ in range(ndim)]
    for ci,ni,pivot,known,phased,exps in columns:
        b=[factor_bounds(e,box,name) for e in exps]
        mag=[upper_sqrt((int(raw[k,ci,ni,0])**2+int(raw[k,ci,ni,1])**2)*SHIFT**2) for k in range(3)]
        if known:
            for d in range(ndim):DN[d]+=sum(pmul(mag[k],b[k][d]) for k in range(3))
            if phased:
                for k in range(3):
                    value=ceil_div(mag[k]*484,49)
                    DK[-1][k]+=value*value
        else:
            for d in range(ndim):
                value=sum(pmul(mag[k],b[k][d]) for k in range(3) if k!=pivot)
                DK[d][pivot]+=value*value
    loss=F(0)
    for d,(lo,hi) in enumerate(box):
        loss+=(hi-lo)**2/8*(F(DN[d],W)+C*sum(F(upper_sqrt(DK[d][k]),W) for k in range(3)))
    return loss

def norm_parameters(name):
    if name in ('Euclidean','Coincident-2'):return dict(kind='euclidean')
    if name in ('AP-middle-F','AP-middle-H'):return dict(kind='ap',middle=0 if name=='AP-middle-F' else 1)
    if name=='All-pairs':return dict(kind='graph',eta=F(21,125))
    if name=='Two-edges-F':return dict(kind='graph',eta=F(1,5),edges=[(0,1),(0,2)])
    if name=='Two-edges-G':return dict(kind='graph',eta=F(1,5),edges=[(0,2),(1,2)])
    return dict(kind='graph',eta=F(1,5) if name=='Coincident-3' else F(1,4))

def main():
    data=json.loads((ROOT/'source/anc/S-peaks.json').read_text())
    selected=sys.argv[1:]
    report={}
    for name,model in data.items():
        if selected and name not in selected:continue
        rows={r['id']:int_row(name,r) for r in model['rows']}
        columns=make_columns(name,model['degree'])
        corners={}
        minimum=None;num=0;floor_failures=0
        parameters=norm_parameters(name)
        for index,record in enumerate(model['boxes']):
            if 'prune' in record:continue
            values=[F(x) for x in record['box']]
            box=tuple(zip(values[::2],values[1::2]))
            raw=rows[record['row']]
            margins=[]
            for point in product(*box):
                key=(record['row'],point)
                if key not in corners:
                    centers,N,errors=transport(raw,columns,point,name)
                    upper=F(0)
                    for k in range(3):
                        upper+=normmean(centers[k],grid=model['grid'],lo=-model['degree'],coefficient_error=F(errors[k],W),**parameters)[0]
                    corners[key]=F(N,W)-C*upper
                margins.append(corners[key])
            bound=min(margins)-interpolation(raw,columns,box,name)
            assert bound>0,(name,index,'nonpositive directed margin',float(bound))
            if bound<F(record['margin_floor_1e9'])/10**9:floor_failures+=1
            if minimum is None or bound<minimum[0]:minimum=bound,index
            num+=1
            if num%250==0:print(name,'completed',num,'comparisons',flush=True)
        result=dict(comparison_boxes=num,distinct_row_corners=len(corners),all_directed_bounds_positive=True,
                    minimum_lower_bound=str(minimum[0]),minimum_lower_decimal=float(minimum[0]),worst_box=minimum[1],
                    below_author_floor_but_still_positive=floor_failures)
        report[name]=result
        print(name,json.dumps(result),flush=True)
        (OUT/('s_exact_'+name.lower().replace('-','_')+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    (OUT/'s_peaks_exact_results.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
