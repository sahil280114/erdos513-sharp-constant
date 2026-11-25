#!/usr/bin/env python3
"""Independent exact replay of Table D angular rows and interpolation bounds.

The geometry and the non-row prunes are separately replayed by
../arithmetic_gaps/verify_sd_geometry_prunes.py. This script verifies all
angular vertex comparisons, all fixed-row corners, and every row-box margin.
All acceptance decisions are rational/integer comparisons.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from itertools import product
from collections import Counter
import json,time,sys
import numpy as np
from directed_quadrature import normmean,phase,upper_root,UNIT

ROOT=Path(__file__).resolve().parents[1]
C=F(85459,50000)
MODES=list(range(-9,10))
PARAMS={'Order-2':(2,1,F(0),F(0)),
        'Orders-3-to-5':(5,4,F(1,5),F(0)),
        'Order-6-and-higher':(1,1,F(1,4),F(15,64))}
ANCHORS={(0,0),(0,1),(0,2),(1,3)}


def load_models():
    models={}
    for p in sorted((ROOT/'source/anc').glob('D-equal-gaps-??.json')):
        for name,model in json.loads(p.read_text()).items():
            if name in models:models[name]['rows'].extend(model['rows'])
            else:models[name]=model
    return models


def exponents(m,h):
    if m<=0:return 0,((0,0),(-m,0),(-m,h-m))
    if m<=h:return 1,((m,0),(0,0),(0,h-m))
    return 2,((m,m-h),(0,m-h),(0,0))


@lru_cache(None)
def columns(h,r):
    out=[]
    for comp in range(2):
        for n in MODES:
            m=h*(n-1)+(r-h if comp else 0)
            pivot,powers=exponents(m,h)
            out.append((comp,n,pivot,powers,(comp,n) in ANCHORS))
    return out


@lru_cache(None)
def factors(a,b,h,r):
    ap=[a**j for j in range(66)]
    bp=[b**j for j in range(66)]
    return tuple(tuple(ap[p]*bp[q] for p,q in powers) for _,_,_,powers,_ in columns(h,r))


def nearest(x):
    x+=F(1,2)
    return x.numerator//x.denominator


def corner(row,point,h,r,eta,zeta):
    a,b,t=map(F,point)
    raw=np.array(row['weights'],dtype=np.int64).reshape(3,2,19,2)
    # Work in raw integer weight units until rounding. This reduces Fraction
    # sizes without altering any rational expression.
    coef=[[[[F(int(x)) for x in z] for z in component] for component in knot] for knot in raw]
    gs=factors(a,b,h,r)
    numer=F(0)
    phase_error=[F(0)]*3
    phre,phim=phase(t)
    for col,((comp,n,pivot,powers,known),g) in enumerate(zip(columns(h,r),gs)):
        idx=n+9
        if known:
            numer+=sum(F(int(raw[k,comp,idx,0]))*g[k] for k in range(3))
            if (comp,n)==(0,2):
                for k in range(3):
                    re,im=map(int,raw[k,comp,idx])
                    coef[k][comp][idx]=[F(re*phre-im*phim,UNIT),F(re*phim+im*phre,UNIT)]
                    phase_error[k]+=F(2*(abs(re)+abs(im)),UNIT*UNIT)
        else:
            coef[pivot][comp][idx]=[-sum(F(int(raw[k,comp,idx,j]))*g[k] for k in range(3) if k!=pivot) for j in range(2)]
    means=[]
    for k in range(3):
        rounded=np.empty((2,19,2),dtype=np.int64)
        error=phase_error[k]
        for comp in range(2):
            for idx in range(19):
                for j in range(2):
                    value=coef[k][comp][idx][j]
                    z=nearest(value)
                    rounded[comp,idx,j]=z
                    error+=abs(value-z)/UNIT
        mean,_=normmean(rounded,grid=512,lo=-9,kind='two_extra' if zeta else ('graph' if eta else 'euclidean'),eta=eta,zeta=zeta,coefficient_error=error)
        means.append(mean)
    return numer/UNIT-C*sum(means)


def derivative_factor(p,q,axis,degree,ahi,bhi):
    power=p if axis==0 else q
    if power<degree:return F(0)
    c=power if degree==1 else power*(power-1)
    return c*ahi**(p-degree if axis==0 else p)*bhi**(q-degree if axis==1 else q)


def interpolation(raws,box,h,r):
    """Mixed interpolation allowance for vertex-dependent raw rows.

    Constants M and D use Euclidean complex magnitudes (upper rational roots).
    Known-column numerator depends only on raw real parts. Unknown columns
    contribute at the replaced pivot. The phase column contributes at all
    three knots, with |phase'|<22/7 and |phase''|<(22/7)^2.
    """
    widths=[box[2*j+1]-box[2*j] for j in range(3)]
    ahi,bhi=box[1],box[3]
    raw=np.array(raws,dtype=np.int64).reshape(8,3,2,19,2)
    total=F(0)
    total_errors=[[F(0)]*38 for _ in range(3)]
    for axis,w in enumerate(widths):
        dn=F(0)
        errors=[[F(0)]*38 for _ in range(3)]
        bit=1<<(2-axis)
        edges=[(v,v|bit) for v in range(8) if not(v&bit)]
        for ci,(comp,n,pivot,powers,known) in enumerate(columns(h,r)):
            idx=n+9
            for k,(p,q) in enumerate(powers):
                if axis<2:
                    b1=derivative_factor(p,q,axis,1,ahi,bhi)
                    b2=derivative_factor(p,q,axis,2,ahi,bhi)
                    if not b1 and not b2:continue
                    if known:
                        vals=[int(raw[v,k,comp,idx,0]) for v in range(8)]
                        m=F(max(abs(z) for z in vals),UNIT)
                        d=F(max(abs(vals[v]-vals[u]) for u,v in edges),UNIT)
                        dn+=w*w*m*b2/8+w*d*b1/4
                    elif k!=pivot:
                        vals=[tuple(map(int,raw[v,k,comp,idx])) for v in range(8)]
                        m=upper_root(F(max(x*x+y*y for x,y in vals),UNIT*UNIT))
                        d=upper_root(F(max((vals[v][0]-vals[u][0])**2+(vals[v][1]-vals[u][1])**2 for u,v in edges),UNIT*UNIT))
                        errors[pivot][ci]+=w*w*m*b2/8+w*d*b1/4
                elif (comp,n)==(0,2):
                    vals=[tuple(map(int,raw[v,k,comp,idx])) for v in range(8)]
                    m=upper_root(F(max(x*x+y*y for x,y in vals),UNIT*UNIT))
                    d=upper_root(F(max((vals[v][0]-vals[u][0])**2+(vals[v][1]-vals[u][1])**2 for u,v in edges),UNIT*UNIT))
                    errors[k][ci]+=w*w*m*F(22,7)**2/8+w*d*F(22,7)/4
        total+=dn
        # Bound each coefficient's complete interpolation error by the sum of
        # its coordinate errors, then take its Euclidean vector norm. This is
        # valid coefficientwise and sharper than separately summing norms.
        for k in range(3):
            for j in range(38):total_errors[k][j]+=errors[k][j]
    return total+C*sum(upper_root(sum(e*e for e in row)) for row in total_errors)


def evaluate_model(name,model):
    h,r,eta,zeta=PARAMS[name]
    rows={row['id']:row for row in model['rows']}
    needed=sorted({rid for box in model['boxes'] for rid in box.get('vertex_rows',[])})
    corner_cache={}
    floors_failed=[]
    start=time.monotonic()
    for num,rid in enumerate(needed):
        row=rows[rid]
        v=corner(row,row['point'],h,r,eta,zeta)
        corner_cache[rid]=v
        if v<F(int(row['vertexFloor']),10**9):floors_failed.append((rid,float(v),row['vertexFloor']))
        if num%250==0:print(name,'vertices',num,'/',len(needed),'seconds',round(time.monotonic()-start,2),flush=True)
    least=None
    bad=[]
    stored_floor_fail=[]
    count=Counter()
    for index,record in enumerate(model['boxes']):
        if 'prune' in record:continue
        box=list(map(F,record['box']))
        if 'vertex_rows' in record:
            ids=record['vertex_rows']
            raws=[rows[rid]['weights'] for rid in ids]
            vmin=min(corner_cache[rid] for rid in ids)
            count['interpolated']+=1
        else:
            row=rows[record['row']]
            raws=[row['weights']]*8
            points=product(*[(box[2*j],box[2*j+1]) for j in range(3)])
            vmin=min(corner(row,p,h,r,eta,zeta) for p in points)
            count['fixed']+=1
        loss=interpolation(raws,box,h,r)
        value=vmin-loss
        if least is None or value<least[0]:least=(value,index)
        if value<=0:bad.append((index,float(value)))
        if value<F(int(record['margin_floor_1e9']),10**9):stored_floor_fail.append((index,float(value),record['margin_floor_1e9']))
        if index%250==0:print(name,'boxes',index,'/',len(model['boxes']),'seconds',round(time.monotonic()-start,2),flush=True)
    result={'model':name,'used_vertex_rows':len(needed),'comparison_counts':dict(count),
        'minimum_margin':str(least[0]),'minimum_margin_decimal':float(least[0]),'worst_box_index':least[1],
        'positive_box_failures':bad,'published_vertex_floor_failures':floors_failed,
        'published_box_floor_failures':stored_floor_fail,'seconds':time.monotonic()-start,
        'all_exact_integer_or_rational_decisions':True}
    print({k:v for k,v in result.items() if k!='minimum_margin'},flush=True)
    return result


if __name__=='__main__':
    models=load_models()
    if '--one' in sys.argv:
        name='Order-2';model=models[name]
        row=next(x for x in model['rows'] if 'point' in x)
        v=corner(row,row['point'],*PARAMS[name])
        print(name,row['id'],float(v),'published',F(int(row['vertexFloor']),10**9))
    else:
        results=[]
        for name in ['Order-2','Orders-3-to-5','Order-6-and-higher']:
            results.append(evaluate_model(name,models[name]))
            Path(__file__).with_name('d_rows_result.json').write_text(json.dumps(results,indent=2)+'\n')
        assert all(not x['positive_box_failures'] for x in results)
