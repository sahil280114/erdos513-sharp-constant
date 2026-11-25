"""Independent exact cover/lookup/prune audit of Tables S and D.

This does NOT verify the angular row comparisons or their interpolation budgets.
Those remain separate proof obligations. Every non-row prune is recomputed here.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
import json, math, time
from verify_a_exact import upper_sqrt, C0, C1

HERE=Path(__file__).resolve().parent;ANC=HERE.parent/'source/anc'
T=C1*C1-2;T0=C0*C0-2

def atan_bounds(x,n=45):
    s=sum((-1)**j*x**(2*j+1)/Q(2*j+1) for j in range(n))
    nxt=(-1)**n*x**(2*n+1)/Q(2*n+1)
    return min(s,s+nxt),max(s,s+nxt)
_a=atan_bounds(Q(1,5));_b=atan_bounds(Q(1,239))
PI=(16*_a[0]-4*_b[1],16*_a[1]-4*_b[0])

@lru_cache(None)
def cos_pi_lower(t):
    assert 0<=t<=1
    if t==1:return Q(-1)
    x=PI[1]*t
    if x>=PI[0]:return Q(-1)
    # Degree 26 ends in a negative term; the subsequent alternating tail is positive.
    return sum((-1)**j*x**(2*j)/math.factorial(2*j) for j in range(14))

@lru_cache(None)
def pow_lower(x,p):
    assert 0<=x<=1 and p>=0
    if p.denominator==1:return x**p.numerator
    y=x**p.numerator;den=p.denominator;scale=2**42
    lo=0;hi=scale+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**den*y.denominator<=y.numerator*scale**den:lo=mid
        else:hi=mid
    v=Q(lo,scale)
    assert v**den<=y and Q(lo+1,scale)**den>y
    return v

def SS(y,c):
    h=2*c*c-1;y2=y*y
    return y2/(2*(1-y2))+y2*(4*h**3-3*h-y2*h)/(2*(1-2*y2*(2*h*h-1)+y2*y2))
def BB(y,c,tt=T):return upper_sqrt((tt-y*y)*SS(y,c))
def BW(y,c):
    B0=Q(12451,10000);G0=Q(107,200)
    assert 2*y*y<=B0*G0
    l0=SS(y,c);l2=y**12/(1-y*y);l5=y**10/(1-y*y)
    j0=Q(2,21)*(2*upper_sqrt(l0*l2)+l2)
    return upper_sqrt((B0*G0-y*y)*(l0+j0/G0))+Q(25,280)*y*upper_sqrt(l5)+upper_sqrt(l2)/40

def check_cover(boxes,root):
    dims=len(root)//2;rr=tuple(map(Q,root));bs=[tuple(map(Q,x['box'])) for x in boxes]
    assert all(len(b)==2*dims for b in bs)
    for b in bs:assert all(rr[2*j]<=b[2*j]<b[2*j+1]<=rr[2*j+1] for j in range(dims))
    volume=lambda b:math.prod(b[2*j+1]-b[2*j] for j in range(dims))
    assert sum(map(volume,bs))==volume(rr)
    ss=sorted(bs)
    for i,b in enumerate(ss):
        for c in ss[i+1:]:
            if c[0]>=b[1]:break
            assert any(c[2*j+1]<=b[2*j] or c[2*j]>=b[2*j+1] for j in range(1,dims))
    return bs

SMODELS={'Euclidean':(9,8,8),'AP-middle-F':(1,1,1),'AP-middle-H':(1,1,1),
         'All-pairs':(1,1,1),'Two-edges-F':(1,1,1),'Two-edges-G':(3,2,3),
         'Coincident-2':(2,1,1),'Coincident-3':(3,1,2)}
DMODELS={'Order-2':(2,1,Q(0)),'Orders-3-to-5':(5,4,Q(1,5)),
         'Order-6-and-higher':(1,1,Q(1,4))}

def check_s_prune(model,b,reason):
    al,ah,bl,bh=b[:4]
    if reason=='reflection':
        assert model in ('Euclidean','AP-middle-F','All-pairs','Two-edges-F','Coincident-2')
        return al-bh
    if reason=='energy':
        _,r,s=SMODELS[model]
        return al**(2*r)+bl**(2*s)-T
    assert model=='Coincident-4'
    ul,uh=b[4:6]
    if reason=='central-energy':return pow_lower(al,16*uh)+pow_lower(bl,16*(1-ul))-T
    if reason=='radial':
        y,beta=ah**8,bh**8
        assert max(y,beta)<=Q('.19') or (min(y,beta)<=Q('.15') and max(y,beta)<=Q('.23'))
        assert 2*max(y,beta)**2<=T
        return 2*Q('.91')-BB(y,Q('.91'))-BB(beta,Q('.91'))-C1
    if reason=='two-point':
        assert ah<=Q('.65') and bh<=Q('.87')
        assert BB(Q('.65')**8,Q('.935'))<=Q(3,200)
        assert BB(Q('.87')**8,Q('.935'))<=Q(143,1000)
        return 2*Q('.935')-BB(ah**8,Q('.935'))-BB(bh**8,Q('.935'))-C0
    if reason=='weighted-two-point':
        assert ah<=Q('.72') and bh<=Q('.87') and uh<=Q('.08')
        assert BB(Q('.72')**8,Q('.94'))<=Q(7,200)
        assert BW(Q('.87')**8,Q('.94'))<=Q(16,125)
        return 2*Q('.94')-BB(ah**8,Q('.94'))-BW(bh**8,Q('.94'))-C0
    raise ValueError(reason)

def check_d_prune(model,b,reason):
    h,r,eta=DMODELS[model];al,ah,bl,bh,tl,th=b
    if reason=='energy':return al**(2*h)+bl**(2*r)-T0
    assert reason=='known-test'
    X=al**h;Y=bl**r
    N=2+X*X+Y*Y;M=(2+X)**2+Y*Y
    V=2*(1+2*X*X+2*X*cos_pi_lower(th))
    assert V>=0
    sn=upper_sqrt(N);sm=upper_sqrt(M)
    bound=sn-V/(2*sn*(sm+sn)**2)-eta*(2+X*X)*Y*Y/(M*sm)
    return N-C0*bound

def model_audit(kind,name,data):
    rows={r['id']:r for r in data['rows']}
    assert len(rows)==len(data['rows'])
    if kind=='S':root=['0','1']*(4 if name=='Coincident-4' else 3 if name.startswith('Coincident') else 2)
    else:root=['0','1']*3
    if name=='Coincident-4':root=['3/8','199/200','3/8','199/200','1/46','1/2','0','1']
    bs=check_cover(data['boxes'],root)
    counters=Counter();min_prunes={};used=set();floors=[];vertex_count=0
    for box,b in zip(data['boxes'],bs):
        if 'prune' in box:
            why=box['prune'];counters[why]+=1
            margin=(check_s_prune if kind=='S' else check_d_prune)(name,b,why)
            assert margin>0,(kind,name,box,float(margin))
            min_prunes[why]=min(min_prunes.get(why,margin),margin)
            continue
        if 'row' in box:
            counters['fixed']+=1;ids=[box['row']]
        else:
            assert kind=='D'
            counters['interpolated']+=1;ids=box['vertex_rows']
            assert len(ids)==8
            pts=list(product(*[(b[j],b[j+1]) for j in range(0,len(b),2)]))
            for rid,pt in zip(ids,pts):
                assert tuple(map(Q,rows[rid]['point']))==pt
                assert Q(rows[rid]['vertexFloor'])>0
                vertex_count+=1
        assert all(r in rows for r in ids);used.update(ids)
        assert Q(box['margin_floor_1e9'])>0
        floors.append(Q(box['margin_floor_1e9']))
    expected_len=3*(3 if kind=='S' and not name.startswith('Coincident') else 2)*(2*data['degree']+1)
    if kind=='D' or name.startswith('Coincident'):expected_len*=2
    assert all(len(rows[r]['weights'])==expected_len for r in used)
    return {'boxes':len(bs),'exact_geometry':True,'counts':dict(counters),'used_rows':len(used),
            'used_vertex_occurrences':vertex_count,'reported_comparison_minimum_floor_1e9':str(min(floors)),
            'prunes_recomputed':{k:{'lower_margin_rational_floor56':str(Q((v*2**56).__floor__(),2**56)),'approx':float(v)} for k,v in min_prunes.items()},
            'row_comparisons_recomputed':False}

def main():
    start=time.monotonic();s=json.loads((ANC/'S-peaks.json').read_text());d={}
    for path in sorted(ANC.glob('D-equal-gaps-*.json')):
        for name,model in json.loads(path.read_text()).items():
            if name not in d:d[name]=model
            else:
                assert model['degree']==d[name]['degree'] and model['grid']==d[name]['grid'] and not model['boxes']
                d[name]['rows']+=model['rows']
    results={}
    for kind,table in [('S',s),('D',d)]:
        results[kind]={}
        for name,data in table.items():
            out=model_audit(kind,name,data);results[kind][name]=out
            print(kind,name,out['boxes'],out['counts'],'passed','seconds',time.monotonic()-start,flush=True)
    bootstrap=[]
    assert T0**23<Q('.15177')
    for y,b,c,next_y,floor in [('.15177','.27','.915','.0228',162141),('.0228','.425','.95','.00101',309529),('.00101','.46','.955','.00038',169068)]:
        y,b,c,next_y=map(Q,(y,b,c,next_y))
        margin=2*c-BB(y,c,T0)-BW(b,c)-C0
        assert margin*10**9>=floor and (T0-b*b)**23<next_y
        bootstrap.append({'excess_rational':str(margin),'excess_approx':float(margin),'paper_floor_1e9':floor})
    results['bootstrap']=bootstrap
    results['_metadata']={'seconds':time.monotonic()-start,'scope':'Exact cover geometry, row/vertex references, and all non-row prunes. Angular row comparisons NOT replayed.'}
    (HERE/'sd_geometry_prunes_result.json').write_text(json.dumps(results,indent=2)+'\n')
    print('ALL GEOMETRY AND PRUNE CHECKS PASSED',flush=True)

if __name__=='__main__':main()
