#!/usr/bin/env python3
"""Generate exact endpoint and upper-root witnesses for the original A1 rows.

This is an untrusted certificate generator. Lean recomputes every moment,
checks every root witness and lower bound, and checks full domain coverage.
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import json
import math

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/Erdos513/Certificates"
DATA = ROOT / "data/arithmetic_a1"
E = 80
S = 1 << E

def cd(a, b): return -((-a)//b)
def rat(a, b=1): return (a*S//b, cd(a*S,b))
def rational(q): return rat(q.numerator,q.denominator)
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[1],-a[0])
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    t=[x*y for x in a for y in b]
    return (min(t)//S,cd(max(t),S))
def sq(a):
    t=[a[0]*a[0],a[1]*a[1]]
    return (0 if a[0]<=0<=a[1] else min(t)//S,cd(max(t),S))
def powi(a,n):
    p=rat(1)
    for _ in range(n):p=mul(p,a)
    return p
CZ=(rat(0),rat(0))
def cadd(a,b):return(add(a[0],b[0]),add(a[1],b[1]))
def conj(a):return(a[0],neg(a[1]))
def cmul(a,b):return(sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0])))
def smul(a,b):return(mul(a,b[0]),mul(a,b[1]))
def cpow(a,n):
    z=(rat(1),rat(0))
    for _ in range(abs(n)):z=cmul(z,a)
    return conj(z) if n<0 else z
def nsq(a):return add(sq(a[0]),sq(a[1]))
def sqrt_witness(a):
    v=max(a[1],0)*S
    q=math.isqrt(v)
    if q*q<v:q+=1
    assert q>=0 and a[1]*S<=q*q
    return q
def sample(v):
    if v is None:return(rat(-1),rat(0))
    d=262144**2+v*v
    return(rat(262144**2-v*v,d),rat(2*v*262144,d))
def moment(rows,n):
    total=sum(r[0] for r in rows)
    z=CZ
    for w,v,e in rows:
        z=cadd(z,smul(rat(w,total),cmul(conj(sample(e)),cpow(sample(v),n))))
    return z
def chiq(t):return((1-t*t)/(1+t*t),2*t/(1+t*t))
def phase_box(tl,th):
    l,h=chiq(tl),chiq(th)
    return((rational(h[0])[0],rational(l[0])[1]),(rational(l[1])[0],rational(h[1])[1]))
CAP=Q(171,100); ENERGY=CAP**2-2; P=ENERGY/2; TAIL=2*P**9/(1-P**3)
def evaluate(mm,b):
    xl,xh,tl,th=b
    x=(rational(xl)[0],rational(xh)[1])
    pair=lambda n:cadd(mm[-n],smul(powi(x,n),mm[n]))
    rho_in=sub(rational(ENERGY),sq(x))
    roots=[sqrt_witness(rho_in)]+[sqrt_witness(nsq(pair(n))) for n in range(2,7)]
    rho=(0,roots[0]);normsum=rat(0)
    for k in range(5):normsum=add(normsum,mul(rational(P**((k+1)**2//4)),(0,roots[k+1])))
    known=cadd(mm[0],cmul(phase_box(tl,th),pair(1)))[0]
    result=sub(sub(sub(known,mul(rho,normsum)),mul(rho,rational(TAIL))),rational(CAP))
    assert result[0]>0,(b,result)
    return roots,result

def qstr(q):return str(q.numerator) if q.denominator==1 else f'({q.numerator}/{q.denominator})'
def istr(a):return f'⟨{a[0]},{a[1]}⟩'
def cstr(a):return f'⟨{istr(a[0])},{istr(a[1])}⟩'
def rectstr(b):return '⟨'+','.join(qstr(q) for q in b)+'⟩'
def opt(v):return 'none' if v is None else f'(some ({v}))'
def rowstr(r):return f'⟨0,{r[0]},{opt(r[1])},{opt(r[2])}⟩'

def contains(a,b):return a[0]<=b[0] and b[1]<=a[1] and a[2]<=b[2] and b[3]<=a[3]
def cover_tree(bounds,ids,rects):
    for i in ids:
        if contains(rects[i],bounds):return ("leaf",i)
    for ax in [0,2]:
        cuts=sorted({rects[i][ax] for i in ids}|{rects[i][ax+1] for i in ids})
        for cut in cuts:
            if not bounds[ax]<cut<bounds[ax+1]:continue
            left=[i for i in ids if rects[i][ax+1]<=cut]
            right=[i for i in ids if cut<=rects[i][ax]]
            if left and right and len(left)+len(right)==len(ids):
                a=list(bounds);b=list(bounds);a[ax+1]=cut;b[ax]=cut
                return("radial" if ax==0 else "phase",cut,
                       cover_tree(tuple(a),left,rects),cover_tree(tuple(b),right,rects))
    raise RuntimeError(f"No slicing cover for {bounds}")
def emit_tree(tree):
    if tree[0]=='leaf':return f'(.leaf {tree[1]})'
    return f'(.{tree[0]} {qstr(tree[1])}\n {emit_tree(tree[2])}\n {emit_tree(tree[3])})'

def main():
    source=ROOT/'references/original/source/anc/A-arithmetic-windows.json'
    parts=json.loads(source.read_text())['A1']
    rows=[];moments=[];leaves=[]
    for part in parts:
        off=len(rows)
        for rowset in part['weights']:
            rows.append(rowset);moments.append({n:moment(rowset,n) for n in range(-6,7)})
        for rec in part['covers']:
            b=tuple(Q(s) for s in rec[:4]);idx=off+rec[4]
            roots,res=evaluate(moments[idx],b)
            leaves.append({'box':b,'rows':idx,'roots':roots,'lower':res[0]})
    rects=[r['box'] for r in leaves]
    root=(Q(17,25),Q(481,500),Q(0),Q(1))
    tree=cover_tree(root,list(range(len(leaves))),rects)
    DATA.mkdir(parents=True,exist_ok=True)
    meta={'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
          'scale_exponent':E,'row_tables':len(rows),'leaves':len(leaves),
          'minimum_margin_lower_numerator':min(r['lower'] for r in leaves),
          'minimum_margin_lower':str(Q(min(r['lower'] for r in leaves),S))}
    (DATA/'manifest.json').write_text(json.dumps(meta,indent=2)+'\n')
    header='''/- Exact generated A1 data; all numerical and geometric claims are checked separately. -/
import Erdos513.Certificates.ArithmeticRectangleCover

set_option maxHeartbeats 0
set_option maxRecDepth 300000

namespace Erdos513.Certificates.ArithmeticA1Data
open ArithmeticRows EndpointInterval ArithmeticA1Checker

'''
    s=header+f'def exponent : ℕ := {E}\n\n'
    s+=f'def rows : Fin {len(rows)} → List Row := ![\n'+',\n'.join('['+','.join(map(rowstr,r))+']' for r in rows)+']\n\n'
    s+=f'def momentIntervals : Fin {len(rows)} → List ComplexBox := ![\n'+',\n'.join('['+','.join(cstr(mm[n]) for n in range(-6,7))+']' for mm in moments)+']\n\n'
    s+='def readMoment (i : Fin 49) (n : ℤ) : ComplexBox :=\n  (momentIntervals i).getD (n+6).toNat (ComplexBox.ofInt exponent 0)\n\n'
    s+=f'def rectangles : Fin {len(leaves)} → Rectangle := ![\n'+',\n'.join(map(rectstr,rects))+']\n\n'
    s+=f'def rowFor : Fin {len(leaves)} → Fin {len(rows)} := !['+','.join(str(l['rows']) for l in leaves)+']\n\n'
    s+=f'def roots : Fin {len(leaves)} → Fin 6 → ℤ := ![\n'+',\n'.join('!['+','.join(map(str,l['roots']))+']' for l in leaves)+']\n\n'
    s+=f'def coverTree : ArithmeticRectangleCover.Tree {len(leaves)} :=\n'+emit_tree(tree)+'\n\n'
    s+='def rootRectangle : Rectangle := '+rectstr(root)+'\n\nend Erdos513.Certificates.ArithmeticA1Data\n'
    (OUT/'ArithmeticA1Data.lean').write_text(s)
    s='''import Erdos513.Certificates.ArithmeticA1Data

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA1Data
open ArithmeticRowsIntervals EndpointInterval ArithmeticRows

def expectedMoments (i : Fin 49) : List ComplexBox :=
  (List.range 13).map (fun j : ℕ => momentBox exponent (rows i) 0 ((j:ℤ)-6))

'''
    for i in range(len(rows)):
        s+=f'theorem moments{i:02d}_checked : expectedMoments {i}=momentIntervals {i} := by decide +kernel\n'
    s+='\ntheorem all_moments_checked (i : Fin 49) : expectedMoments i=momentIntervals i := by\n  fin_cases i\n'
    for i in range(len(rows)):s+=f'  · exact moments{i:02d}_checked\n'
    s+='\nend Erdos513.Certificates.ArithmeticA1Data\n'
    (OUT/'ArithmeticA1MomentChecks.lean').write_text(s)
    s='''import Erdos513.Certificates.ArithmeticA1Data

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA1Data
open ArithmeticRows ArithmeticA1Checker

theorem valid_rows (i : Fin 49) : ArithmeticA1.Valid (rows i) := by
  unfold ArithmeticA1.Valid
  fin_cases i <;> decide +kernel

theorem phase_domains (i : Fin 69) : 0 ≤ (rectangles i).tl ∧ (rectangles i).th ≤ 1 := by
  fin_cases i <;> decide +kernel

theorem all_lower_checks (i : Fin 69) :
    check exponent (readMoment (rowFor i)) (rectangles i) (roots i)=true := by
  fin_cases i <;> decide +kernel

theorem cover_checked : coverTree.check rectangles rootRectangle=true := by decide +kernel

end Erdos513.Certificates.ArithmeticA1Data
'''
    (OUT/'ArithmeticA1Checks.lean').write_text(s)
    print(json.dumps(meta,indent=2))

if __name__=='__main__':main()
