#!/usr/bin/env python3
"""Generate kernel-checkable actual-row A5 data with small compilation batches."""
from pathlib import Path
from fractions import Fraction as Q
import importlib.util
import json
import hashlib
import math

ROOT=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('a1_endpoint',Path(__file__).with_name('generate_arithmetic_a1.py'))
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
OUT=ROOT/'lean/Erdos513/Certificates';DATA=ROOT/'data/arithmetic_a5'
CAP=Q(85459,50000)

def div(x,y):
    assert y[0]>0
    return a.mul(x,(a.S*a.S//y[1],a.cd(a.S*a.S,y[0])))
def moment(rows,g,n):
    total=sum(r[1] for r in rows);z=a.CZ
    for group,w,v,e in rows:
        if group==g:
            z=a.cadd(z,a.smul(a.rat(w,total),a.cmul(a.conj(a.sample(e)),a.cpow(a.sample(v),n))))
    return z
R=Q(8,25)
def zpow(z,n):
    out=(Q(1),Q(0))
    for _ in range(n):out=(out[0]*z[0]-out[1]*z[1],out[0]*z[1]+out[1]*z[0])
    return out
def cross(z,w):return z[0]*w[1]-z[1]*w[0]
def dot(z,w):return z[0]*w[0]+z[1]*w[1]
def support_corner(l,r,re,im):
    u=(Q(re,a.S),Q(im,a.S))
    if cross(l,u)>=0 and cross(u,r)>=0:
        nn=re*re+im*im;q=math.isqrt(nn)
        return q+(q*q<nn)
    p=max(dot(u,l),dot(u,r),0)
    return a.cd(p.numerator*a.S,p.denominator)
def evaluate(M,sigma,box):
    xl,xh,tl,th=box;X=(a.rational(xl)[0],a.rational(xh)[1]);RI=a.rational(R);phase=a.phase_box(tl,th)
    def factor(n):
        if n==1:
            powers=[0,0,0,2,1,5];d=0
        else:
            powers=[2*n-3,2*n-3,n-2,3*n-2,0,4*n];d=(n-2)*(n-3)//2
        v=a.CZ
        for g in range(3):
            p=a.smul(a.powi(RI,powers[2*g]),M[g,-n])
            q=a.smul(a.powi(X,n),a.smul(a.powi(RI,powers[2*g+1]),M[g,n]))
            v=a.cadd(a.cadd(v,p),q)
        return v if n==1 else a.smul(a.powi(RI,d),v)
    mean=a.cadd(a.cadd(M[0,0],a.smul(RI,M[1,0])),a.smul(a.powi(RI,3),M[2,0]))
    known=a.cadd(mean,a.cmul(phase,factor(1)))[0]
    known=a.add(known,a.rational(CAP*(1-Q(3,400))*sigma))
    qs=[];ss=a.rat(0)
    for n in range(2,7):
        f=factor(n)
        if n<=3:
            z=a.cmul(a.cpow(phase,n),f)
            if n==2:
                cor=a.smul(a.rational(CAP*sigma),(a.rat(-1),a.rational(Q(-8,15))))
                z=a.cadd(z,(a.neg(cor[0]),a.neg(cor[1])))
            u=(a.neg(z[0]),z[1])
            l=zpow(a.chiq(Q(3,5)),n*(n-1));r=zpow(a.chiq(Q(1)),n*(n-1))
            q=max(support_corner(l,r,re,im) for re in u[0] for im in u[1])
        else:q=a.sqrt_witness(a.nsq(f))
        qs.append(q);ss=a.add(ss,(0,q))
    tail=a.rational((1+R**35)*R**10/(1-R**5))
    return a.sub(a.sub(a.sub(known,ss),tail),a.rational(CAP))[0],qs

def rowstr(r):return f'⟨{r[0]},{r[1]},{a.opt(r[2])},{a.opt(r[3])}⟩'
def header(imports):
    return '\n'.join('import '+i for i in imports)+'''

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

'''
def table(items):
    if len(items)==1:return f'(.leaf {items[0]})'
    k=len(items)//2
    return f'(.branch {k}\n {table(items[:k])}\n {table(items[k:])})'

def main():
    source=ROOT/'references/original/source/anc/A-arithmetic-windows.json'
    parts=json.loads(source.read_text())['A5'];rows=[];moments=[];masses=[];leaves=[]
    source_count=0
    def append_leaf(box,idx,depth=0):
        lower,roots=evaluate(moments[idx],masses[idx][2],box)
        if lower>0:
            leaves.append({'box':box,'rows':idx,'roots':roots,'lower':lower});return
        assert depth<12,(box,lower)
        xl,xh,tl,th=box;tm=(tl+th)/2
        append_leaf((xl,xh,tl,tm),idx,depth+1)
        append_leaf((xl,xh,tm,th),idx,depth+1)
    for part in parts:
        off=len(rows)
        for rr in part['weights']:
            rows.append(rr);moments.append({(g,n):moment(rr,g,n) for g in range(3) for n in range(-9,10)})
            masses.append([Q(sum(r[1] for r in rr if r[0]==g),sum(r[1] for r in rr)) for g in range(3)])
        for record in part['covers']:
            box=tuple(Q(x) for x in record[:4]);idx=off+record[4]
            source_count+=1
            append_leaf(box,idx)
    radial_ids=[i for i,l in enumerate(leaves) if l['box'][1]<=Q(3,20)]
    phase_ids=[i for i,l in enumerate(leaves) if l['box'][0]>=Q(3,20)]
    treeR=a.cover_tree((Q(1,10),Q(3,20),Q(3,5),Q(1)),radial_ids,[l['box'] for l in leaves])
    treeP=a.cover_tree((Q(3,20),Q(8,25),Q(19,25),Q(1)),phase_ids,[l['box'] for l in leaves])
    DATA.mkdir(parents=True,exist_ok=True)
    meta={'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'scale_exponent':a.E,
          'row_tables':len(rows),'source_leaves':source_count,'leaves':len(leaves),'minimum_margin_lower_numerator':min(l['lower'] for l in leaves),
          'minimum_margin_lower':str(Q(min(l['lower'] for l in leaves),a.S))}
    (DATA/'manifest.json').write_text(json.dumps(meta,indent=2)+'\n')
    moment_modules=[]
    for batch,start in enumerate(range(0,len(rows),16)):
        name=f'ArithmeticA5Moments{batch:02d}'
        imports=['Erdos513.Certificates.ArithmeticA5Certificate'] if batch==0 else ['Erdos513.Certificates.'+moment_modules[-1]]
        s=header(imports)
        for i in range(start,min(start+16,len(rows))):
            s+=f'def momentData{i:04d} : MomentData {a.E} 3 where\n'
            s+='  rows := ['+','.join(rowstr(r) for r in rows[i])+']\n'
            s+='  intervals := ['+','.join(a.cstr(moments[i][g,n]) for g in range(3) for n in range(-9,10))+']\n'
            s+='  masses := ['+','.join(a.qstr(q) for q in masses[i])+']\n'
            s+='  valid := by unfold ArithmeticGroupedMoments.Valid; decide +kernel\n'
            s+='  exact_moments := by decide +kernel\n'
            s+='  exact_masses := by decide +kernel\n\n'
        s+='end Erdos513.Certificates.ArithmeticA5Data\n'
        (OUT/(name+'.lean')).write_text(s);moment_modules.append(name)
    leaf_modules=[]
    for batch,start in enumerate(range(0,len(leaves),64)):
        name=f'ArithmeticA5Leaves{batch:02d}'
        relevant=sorted({leaves[i]['rows']//16 for i in range(start,min(start+64,len(leaves)))})
        s=header(['Erdos513.Certificates.'+moment_modules[k] for k in relevant])
        for i in range(start,min(start+64,len(leaves))):
            l=leaves[i]
            s+=f'def leaf{i:04d} : Leaf {a.E} where\n'
            s+='  rectangle := '+a.rectstr(l['box'])+'\n'
            s+=f"  data := momentData{l['rows']:04d}\n"
            s+='  roots := !['+','.join(map(str,l['roots']))+']\n'
            s+='  phase_lower := by decide +kernel\n  phase_upper := by decide +kernel\n'
            s+='  accepted := by decide +kernel\n\n'
        s+='end Erdos513.Certificates.ArithmeticA5Data\n'
        (OUT/(name+'.lean')).write_text(s);leaf_modules.append(name)
    s=header(['Erdos513.Certificates.'+n for n in leaf_modules])
    s+='open IntervalKernel.Annotated\n\n'
    s+=f'def leafTable : Table (Leaf {a.E}) :=\n'+table([f'leaf{i:04d}' for i in range(len(leaves))])+'\n\n'
    s+=f'def leaves (i : Fin {len(leaves)}) : Leaf {a.E} := leafTable.get leaf0000 i.val\n\n'
    s+=f'def rectangles (i : Fin {len(leaves)}) : ArithmeticA1Checker.Rectangle := (leaves i).rectangle\n\n'
    s+=f'def radialCover : ArithmeticRectangleCover.Tree {len(leaves)} :=\n'+a.emit_tree(treeR)+'\n\n'
    s+=f'def phaseCover : ArithmeticRectangleCover.Tree {len(leaves)} :=\n'+a.emit_tree(treeP)+'\n\n'
    s+='def radialRectangle : ArithmeticA1Checker.Rectangle := ⟨1/10,3/20,3/5,1⟩\n\n'
    s+='def phaseRectangle : ArithmeticA1Checker.Rectangle := ⟨3/20,8/25,19/25,1⟩\n\n'
    s+='theorem radial_cover_checked : radialCover.check rectangles radialRectangle=true := by decide +kernel\n\n'
    s+='theorem phase_cover_checked : phaseCover.check rectangles phaseRectangle=true := by decide +kernel\n\n'
    s+='end Erdos513.Certificates.ArithmeticA5Data\n'
    (OUT/'ArithmeticA5Data.lean').write_text(s)
    (DATA/'build_modules.json').write_text(json.dumps(moment_modules+leaf_modules+['ArithmeticA5Data'],indent=2)+'\n')
    print(json.dumps(meta,indent=2))

if __name__=='__main__':main()
