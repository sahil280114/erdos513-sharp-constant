"""Independent full floating screen of S, with exact cover geometry.

Numerical margins here are diagnostic, not directed certificates.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json, math
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
OUT=Path(__file__).resolve().parent
C=1.71
T=C*C-2
CONFIG={
 'Euclidean':(9,8,8), 'AP-middle-F':(1,1,1), 'AP-middle-H':(1,1,1),
 'All-pairs':(1,1,1), 'Two-edges-F':(1,1,1), 'Two-edges-G':(3,2,3),
 'Coincident-2':(2,1,1), 'Coincident-3':(3,1,2), 'Coincident-4':(8,None,None)
}

def row_array(model,row):
    nc=2 if model.startswith('Coincident') else 3
    a=np.array(row['weights'],dtype=np.float64)/2**30
    if nc==2: a=a.reshape(-1,2)[:,0]+1j*a.reshape(-1,2)[:,1]
    return a.reshape(3,nc,-1).astype(np.complex128)

def make_columns(name,degree):
    h,r,s=CONFIG[name]
    columns=[]
    for component in range(2 if name.startswith('Coincident') else 3):
        for n in range(-degree,degree+1):
            # m=constant+slope*u, with u present only in Coincident-4.
            if component==0: c,d=h*n,0
            elif name.startswith('Coincident'):
                c,d=(h*n,-h) if name=='Coincident-4' else (h*n-r,0)
            elif component==1: c,d=h*n-r,0
            else: c,d=h*n+h+s,0
            m=c+d*.25
            if m<=0: pivot=0; exps=[(0,0,0,0),(-c,-d,0,0),(-c,-d,h-c,-d)]
            elif m<=h: pivot=1; exps=[(c,d,0,0),(0,0,0,0),(0,0,h-c,-d)]
            else: pivot=2; exps=[(c,d,c-h,d),(0,0,c-h,d),(0,0,0,0)]
            known=(component==0 and n in (0,1)) or (component>0 and (n in (0,2) if name.startswith('Coincident') else n==0))
            phase=component==1 and n==2 and name.startswith('Coincident')
            columns.append((component,n+degree,pivot,known,phase,exps))
    return columns

def power(a,b,e,u):
    p,dp,q,dq=e
    return a**(p+dp*u)*b**(q+dq*u)

def transport_row(raw,columns,point,name):
    a,b=point[:2]
    u=point[2] if name=='Coincident-4' else 0
    t=point[-1] if name.startswith('Coincident') else 0
    phase=np.exp(1j*np.pi*t)
    coeff=raw.copy()
    N=0.
    for ci,ni,pivot,known,phased,exps in columns:
        g=np.array([power(a,b,e,u) for e in exps])
        if known:
            N+=float(np.dot(raw[:,ci,ni].real,g))
            if phased: coeff[:,ci,ni]*=phase
        else:
            coeff[pivot,ci,ni]=-sum(raw[k,ci,ni]*g[k] for k in range(3) if k!=pivot)
    return coeff,N

def norms(samples,name):
    E=abs(samples)**2
    S=E.sum(axis=-2)
    r=np.sqrt(S)
    safe=np.where(S>0,S,1)
    if name=='Euclidean' or name=='Coincident-2': return r
    if name.startswith('AP-middle'):
        mid=0 if name=='AP-middle-F' else 1
        ends=[i for i in range(3) if i!=mid]
        x2=E[...,mid,:]; y2=E[...,ends[0],:]; z2=E[...,ends[1],:]
        loss=y2*z2/4+x2*(np.sqrt(y2)-np.sqrt(z2))**2/16
    elif name=='All-pairs': loss=21/125*(E[...,0,:]*E[...,1,:]+E[...,0,:]*E[...,2,:]+E[...,1,:]*E[...,2,:])
    elif name=='Two-edges-F': loss=.2*E[...,0,:]*(E[...,1,:]+E[...,2,:])
    elif name=='Two-edges-G': loss=.2*E[...,2,:]*(E[...,0,:]+E[...,1,:])
    else: loss=(.2 if name=='Coincident-3' else .25)*E[...,0,:]*E[...,1,:]
    return r-loss/safe**1.5

def normmean(coeff,name,grid):
    degree=(coeff.shape[-1]-1)//2
    n=np.arange(-degree,degree+1)
    padded=np.zeros(coeff.shape[:-1]+(grid,),dtype=complex)
    padded[...,n%grid]=coeff
    samples=np.fft.ifft(padded,axis=-1)*grid
    sampled=norms(samples,name).mean(axis=-1)
    energy=abs(coeff)**2
    # For each component independently minimize the frequency-shifted fourth moment.
    shiftcost=np.min(np.sum(energy[...,None,:]*(n[None,:]-n[:,None])**4,axis=-1),axis=-1)
    curvature=(44/7/grid)**2/12*np.sqrt(shiftcost.sum(axis=-1))
    return sampled+curvature

def log_upper(x):
    z=(1-x)/(1+x)
    return 2*(sum(z**(2*j+1)/(2*j+1) for j in range(6))+z**13/(13*(1-z*z)))

def factor_second(e,box,name):
    a0,a1=box[0];b0,b1=box[1]
    u0,u1=box[2] if name=='Coincident-4' else (0,0)
    p,dp,q,dq=e
    p0,p1=sorted((p+dp*u0,p+dp*u1));q0,q1=sorted((q+dq*u0,q+dq*u1))
    def mag_second(lo,hi):
        vals=[abs(lo*(lo-1)),abs(hi*(hi-1))]
        if lo<=.5<=hi: vals.append(.25)
        return max(vals)
    def upper_power(lo,hi,exponent):
        return (lo if exponent<0 else hi)**exponent
    aa=mag_second(p0,p1)
    bb=mag_second(q0,q1)
    A=0. if aa==0 else aa*upper_power(a0,a1,p0-2)*b1**q0
    B=0. if bb==0 else bb*a1**p0*upper_power(b0,b1,q0-2)
    ds=[A,B]
    if name=='Coincident-4': ds.append(a1**p0*b1**q0*(abs(dp)*log_upper(a0)+abs(dq)*log_upper(b0))**2)
    if name.startswith('Coincident'): ds.append(0.)
    return np.array(ds)

def interpolation_error(raw,columns,box,name):
    ndim=len(box)
    DN=np.zeros(ndim)
    DK=np.zeros((ndim,3))
    for ci,ni,pivot,known,phased,exps in columns:
        bounds=np.array([factor_second(e,box,name) for e in exps])
        weights=abs(raw[:,ci,ni])
        if known:
            DN+=np.sum(weights[:,None]*bounds,axis=0)
            if phased: DK[-1,:]+=(weights*(22/7)**2)**2
        else:
            err=sum(weights[k]*bounds[k] for k in range(3) if k!=pivot)
            DK[:,pivot]+=err*err
    widths=np.array([b-a for a,b in box])
    return float(np.dot(widths**2/8,DN+C*np.sqrt(DK).sum(axis=1)))

def exact_geometry(name,records):
    boxes=[tuple(F(v) for v in b['box']) for b in records]
    ndim=len(boxes[0])//2
    ambient=[(F(0),F(1))]*ndim
    if name=='Coincident-4': ambient=[(F(3,8),F(199,200)),(F(3,8),F(199,200)),(F(1,46),F(1,2)),(F(0),F(1))]
    for box in boxes:
        assert all(lo<=box[2*k]<box[2*k+1]<=hi for k,(lo,hi) in enumerate(ambient))
    volume=sum(math.prod(box[2*k+1]-box[2*k] for k in range(ndim)) for box in boxes)
    assert volume==math.prod(hi-lo for lo,hi in ambient)
    ranks=[]
    for k in range(ndim):
        ordered=sorted(set(x for b in boxes for x in b[2*k:2*k+2]))
        ranks.append({x:i for i,x in enumerate(ordered)})
    ints=np.array([[ranks[k//2][v] for k,v in enumerate(b)] for b in boxes])
    for i in range(len(boxes)-1):
        overlap=np.ones(len(boxes)-i-1,dtype=bool)
        for k in range(ndim):
            overlap &= (np.maximum(ints[i,2*k],ints[i+1:,2*k])<np.minimum(ints[i,2*k+1],ints[i+1:,2*k+1]))
        assert not overlap.any(),(name,'overlap',i,np.where(overlap)[0]+i+1)
    return dict(count=len(boxes),volume=str(volume),exact_cover=True)

def prune_margin(name,record):
    box=np.array([float(F(x)) for x in record['box']]).reshape(-1,2)
    h,r,s=CONFIG[name]
    if record['prune']=='energy': return box[0,0]**(2*r)+box[1,0]**(2*s)-T
    if record['prune']=='central-energy': return box[0,0]**(16*box[2,1])+box[1,0]**(16*(1-box[2,0]))-T
    if record['prune']=='reflection': return box[0,0]-box[1,1]
    return None

def main():
    data=json.loads((ROOT/'source/anc/S-peaks.json').read_text())
    report={}
    for name,model in data.items():
        result=exact_geometry(name,model['boxes'])
        rows={r['id']:row_array(name,r) for r in model['rows']}
        columns=make_columns(name,model['degree'])
        worst=(float('inf'),None)
        fail=[]; floors=[];prunes=Counter();reflection_equal=0
        for index,rec in enumerate(model['boxes']):
            if 'prune' in rec:
                prunes[rec['prune']]+=1
                margin=prune_margin(name,rec)
                if margin is not None:
                    if margin< -1e-14: fail.append((index,rec['prune'],margin))
                    if rec['prune']=='reflection' and margin==0: reflection_equal+=1
                continue
            box=np.array([float(F(x)) for x in rec['box']]).reshape(-1,2)
            raw=rows[rec['row']]
            margins=[]
            for point in product(*box):
                coeff,N=transport_row(raw,columns,point,name)
                margins.append(N-C*sum(normmean(coeff,name,model['grid'])))
            loss=interpolation_error(raw,columns,box,name)
            lower=min(margins)-loss
            floor=float(rec['margin_floor_1e9'])*1e-9
            if lower<worst[0]: worst=lower,index
            if lower<=0: fail.append((index,'comparison',lower,floor))
            floors.append(lower-floor)
        result.update(minimum_comparison=worst[0],worst_box=worst[1],minimum_difference_from_stated_floor=min(floors),prunes=dict(prunes),reflection_boxes_with_equal_boundary=reflection_equal,failures=fail)
        report[name]=result
        print(name,json.dumps(result),flush=True)
    (OUT/'s_peaks_floating_results.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__': main()
