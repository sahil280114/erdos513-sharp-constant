#!/usr/bin/env python3
"""Generate transparent Section3 integer data, subsequently checked by Lean.

This generator is outside the trusted proof boundary. The Lean file checks
the construction identities and Bernstein inequalities by kernel reduction.
"""
from pathlib import Path
from math import comb

ROOT=Path(__file__).resolve().parents[2]
DEST=ROOT/'lean/Erdos513/Certificates/Section3Data.lean'


def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def powg(a,n):
    out=(1,0)
    for _ in range(n):out=mul(out,a)
    return out

a,b,u,v=200000000000000,713637088446737,4346017547,10000000000
D=b*(u*u+v*v)
W=(a*(u*u-v*v),2*a*u*v)
S=[[1],[-3,4]]
for n in range(1,8):
    z=[0]*(n+2)
    for i,c in enumerate(S[n]):z[i]-=2*c;z[i+1]+=4*c
    for i,c in enumerate(S[n-1]):z[i]-=c
    S.append(z)
L=[(0,0)]*9
for n,s in enumerate(S):
    T=n*(n+1)//2
    x,y=powg(W,T)
    scale=D**(36-T)
    for i,c in enumerate(s):L[i]=(L[i][0]+x*scale*c,L[i][1]+y*scale*c)
C=[0]*18
for i,(x,y) in enumerate(L):
    for j,(z,w) in enumerate(L):C[i+j+1]+=4*(x*z+y*w)

source='''import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Exact finite certificate from Section3 of Howe–Huffman–Kohlmeyer–Kruer,
Hexagon2611.00583v1. Numerical data are generated independently from the
printed formulas; all facts below are checked by Lean's kernel via `decide`.
No native_decide, sorry, admit, or additional axiom is used. -/

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos513.Certificates.Section3

def intSum (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  (List.range n).foldl (fun s i => s + f i) 0

def gaussianMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def gaussianPow (a : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => gaussianMul (gaussianPow a n) a

def D : ℤ := 713637088446737 * (4346017547^2 + 10000000000^2)
def W : ℤ × ℤ :=
  (200000000000000 * (4346017547^2 - 10000000000^2),
   2 * 200000000000000 * 4346017547 * 10000000000)

def sCoeffs : List (List ℤ) := S_DATA
def sCoeff (n i : ℕ) : ℤ := (sCoeffs.getD n []).getD i 0
def lCoeffs : List (ℤ × ℤ) := L_DATA
def lCoeff (i : ℕ) : ℤ × ℤ := lCoeffs.getD i (0,0)
def cCoeffs : List ℤ := C_DATA
def cCoeff (i : ℕ) : ℤ := cCoeffs.getD i 0

def constructedL (i : ℕ) : ℤ × ℤ :=
  (intSum 9 (fun n => (gaussianPow W (n*(n+1)/2)).1 * D^(36-n*(n+1)/2) * sCoeff n i),
   intSum 9 (fun n => (gaussianPow W (n*(n+1)/2)).2 * D^(36-n*(n+1)/2) * sCoeff n i))

def constructedC (i : ℕ) : ℤ :=
  4 * intSum 9 (fun j => intSum 9 (fun k =>
    if j+k+1=i then (lCoeff j).1*(lCoeff k).1 + (lCoeff j).2*(lCoeff k).2 else 0))

theorem s_initial : sCoeffs.getD 0 [] = [1] ∧ sCoeffs.getD 1 [] = [-3,4] := by decide

theorem s_recurrence : ∀ n : Fin 7, ∀ i : Fin 10,
    sCoeff (n.val+2) i.val =
      (if i.val = 0 then 0 else 4*sCoeff (n.val+1) (i.val-1))
      - 2*sCoeff (n.val+1) i.val - sCoeff n.val i.val := by decide

theorem l_construction : ∀ i : Fin 9, lCoeff i.val = constructedL i.val := by decide
theorem c_construction : ∀ i : Fin 18, cCoeff i.val = constructedC i.val := by decide

def commonFactor : ℕ := 680680

theorem choose_divides_common : ∀ m : Fin 18,
    (commonFactor / Nat.choose 17 m.val) * Nat.choose 17 m.val = commonFactor := by decide

def scaledBernstein (d j k : ℕ) : ℤ :=
  intSum (k+1) (fun m =>
    (Nat.choose k m : ℤ) * (commonFactor / Nat.choose 17 m : ℕ) *
    intSum 18 (fun i => cCoeff i * (Nat.choose i m : ℤ) *
      (j : ℤ)^(i-m) * (2 : ℤ)^(d*(17-i))))

def BernsteinCellCertificate (d j : ℕ) : Prop :=
  ∀ k : Fin 18, (10^20 : ℤ) * scaledBernstein d j k.val ≤
    (commonFactor : ℤ) * 2^(17*d) * D^72 * 17091714299^2

instance (d j : ℕ) : Decidable (BernsteinCellCertificate d j) :=
  inferInstanceAs (Decidable (∀ k : Fin 18, (10^20 : ℤ) * scaledBernstein d j k.val ≤
    (commonFactor : ℤ) * 2^(17*d) * D^72 * 17091714299^2))

CELL_THEOREMS

end Erdos513.Certificates.Section3
'''
def lst(x):return '['+', '.join(map(str,x))+']'
source=source.replace('S_DATA','['+',\n  '.join(lst(s) for s in S)+']')
source=source.replace('L_DATA','['+',\n  '.join(f'({x}, {y})' for x,y in L)+']')
source=source.replace('C_DATA','['+',\n  '.join(map(str,C))+']')
cells=[(1,0),(2,3),(3,4),(4,11),(5,21),(6,41),(7,80),(8,162),(9,327),(10,652),(11,1306),(11,1307)]
source=source.replace('CELL_THEOREMS','\n'.join(f'theorem cell_{d}_{j} : BernsteinCellCertificate {d} {j} := by decide' for d,j in cells))
DEST.write_text(source)
print(DEST,len(source))
