/- The kernel-computable interpolation allowance of a four-parameter box
`(a,b,u,t)` for one fixed raw row of the ninth Table S model (coincident
classes, order at least four), and the Boolean sixteen-corner box check.
Second-derivative factors as in the audit `check_s_peaks_exact.py:
factor_bounds`: `max|p(p-1)|` over the exponent interval, the remaining power
at the lower exponent (lower base endpoint when that exponent is below two),
`(|p'|Λ_a+|q'|Λ_b)²·a_hi^{p_min}·b_hi^{q_min}` in `u`, `(22/7)²` for the phase.
Coordinate errors are summed before the Euclidean coefficient bound.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Sections 8 and 9. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateSBoxRoots
import Erdos513.SurrogateSBox
import Erdos513.SurrogateS9Model

namespace Erdos513.SurrogateSBox9
open SurrogateS9Model SurrogateSBoxRoots Certificates.IntervalKernel
open SurrogateBox (upperRoot)
open SurrogateSBox (magQ reQ)
open scoped BigOperators

/-- Lower and upper endpoint of the exponent `c+d·u` for `u∈[u0,u1]`. -/
def eLo (c d : ℤ) (u0 u1 : ℚ) : ℚ := (c:ℚ)+(d:ℚ)*(if 0≤d then u0 else u1)
def eHi (c d : ℤ) (u0 u1 : ℚ) : ℚ := (c:ℚ)+(d:ℚ)*(if 0≤d then u1 else u0)

/-- Upper bound of the fractional power `x^(fract (d·u_d))`; the two slopes
`8,-8` of the model are listed first so that their values are shared. -/
def frac (x u0 u1 : ℚ) (d : ℤ) : ℚ :=
  if d=0 then 1 else if d=8 then rootPow 12 x (Int.fract (8*u0))
  else if d=-8 then rootPow 12 x (Int.fract (-8*u1))
  else rootPow 12 x (Int.fract ((d:ℚ)*(if 0≤d then u0 else u1)))

/-- Upper bound of `x^(c+d·u_d)` (the lower exponent endpoint), `0<x≤1`. -/
def powUp (x u0 u1 : ℚ) (c d : ℤ) : ℚ := x^(⌊eLo c d u0 u1⌋.toNat)*frac x u0 u1 d

/-- Upper bound of `y^(p-2)` for `y∈[x0,x1]` and `p` at least the lower endpoint. -/
def powM2 (x0 x1 u0 u1 : ℚ) (c d : ℤ) : ℚ :=
  if 2≤eLo c d u0 u1 then powUp x1 u0 u1 (c-2) d else powUp x0 u0 u1 c d/x0^2

def secA (lo hi : Fin 4 → ℚ) (e : Exps) : ℚ :=
  if scalarSecond (eLo e.p e.dp (lo 2) (hi 2)) (eHi e.p e.dp (lo 2) (hi 2))=0 then 0
  else scalarSecond (eLo e.p e.dp (lo 2) (hi 2)) (eHi e.p e.dp (lo 2) (hi 2))*
    powM2 (lo 0) (hi 0) (lo 2) (hi 2) e.p e.dp*powUp (hi 1) (lo 2) (hi 2) e.q e.dq

def secB (lo hi : Fin 4 → ℚ) (e : Exps) : ℚ :=
  if scalarSecond (eLo e.q e.dq (lo 2) (hi 2)) (eHi e.q e.dq (lo 2) (hi 2))=0 then 0
  else scalarSecond (eLo e.q e.dq (lo 2) (hi 2)) (eHi e.q e.dq (lo 2) (hi 2))*
    powUp (hi 0) (lo 2) (hi 2) e.p e.dp*powM2 (lo 1) (hi 1) (lo 2) (hi 2) e.q e.dq

def secU (lo hi : Fin 4 → ℚ) (e : Exps) : ℚ :=
  if e.dp=0 ∧ e.dq=0 then 0
  else powUp (hi 0) (lo 2) (hi 2) e.p e.dp*powUp (hi 1) (lo 2) (hi 2) e.q e.dq*
    (((|e.dp|:ℤ):ℚ)*logUp 12 (lo 0)+((|e.dq|:ℤ):ℚ)*logUp 12 (lo 1))^2

/-- Bound of the pure second derivative in coordinate `i` (`a,b,u,t`) of the
factor `a^(p+dp·u)·b^(q+dq·u)` on the box. -/
def d2Q9 (lo hi : Fin 4 → ℚ) (e : Exps) (i : Fin 4) : ℚ :=
  if i=0 then secA lo hi e else if i=1 then secB lo hi e else if i=2 then secU lo hi e else 0

/-- `w²·M·b/8`; the factor bound is not evaluated for a vanishing raw entry. -/
def entry9 (w M b : ℚ) : ℚ := if M=0 then 0 else w*w*M*b/8

def colErr9 (c : Column) (lo hi : Fin 4 → ℚ) (M : Fin 3 → ℚ) (i : Fin 4) (k : Fin 3) : ℚ :=
  if c.known then
    (if c.phase then (if i=3 then entry9 (hi 3-lo 3) (M k) ((22/7)^2) else 0) else 0)
  else if k=c.pivot then
    ∑ j,(if j=c.pivot then 0 else entry9 (hi i-lo i) (M j) (d2Q9 lo hi (c.exps j) i))
  else 0

def numErr9 (c : Column) (lo hi : Fin 4 → ℚ) (M : Fin 3 → ℚ) (i : Fin 4) : ℚ :=
  if c.known then ∑ k,entry9 (hi i-lo i) (M k) (d2Q9 lo hi (c.exps k) i) else 0

def coefErr9 (lo hi : Fin 4 → ℚ) (row : Raw) (k : Fin 3) (col : Index) : ℚ :=
  ∑ i,colErr9 (columns col) lo hi (fun j => magQ (row j col)) i k

def numErrT (lo hi : Fin 4 → ℚ) (row : Raw) (col : Index) : ℚ :=
  ∑ i,numErr9 (columns col) lo hi (fun j => reQ (row j col)) i

/-- The interpolation allowance of the box `[lo,hi]` for one fixed raw row. -/
def allowance9 (lo hi : Fin 4 → ℚ) (row : Raw) : ℚ :=
  (∑ a : Fin 2,∑ n : Fin 19,numErrT lo hi row (a,n))+
    (171/100)*∑ k : Fin 3,upperRoot (∑ a : Fin 2,∑ n : Fin 19,(coefErr9 lo hi row k (a,n))^2)

def cornerQ4 (lo hi : Fin 4 → ℚ) (v : Fin 4 → Bool) : Fin 4 → ℚ :=
  fun i => if v i then hi i else lo i

def pointEq4 (p q : Fin 4 → ℚ) : Bool :=
  decide (p 0=q 0) && decide (p 1=q 1) && decide (p 2=q 2) && decide (p 3=q 3)

/-- `0<a_lo≤a_hi≤1`, `0<b_lo≤b_hi≤1`, `0≤u_lo≤u_hi≤1`, `t_lo≤t_hi`. -/
def boxOK (lo hi : Fin 4 → ℚ) : Bool :=
  decide (0<lo 0) && decide (lo 0≤hi 0) && decide (hi 0≤1) &&
  decide (0<lo 1) && decide (lo 1≤hi 1) && decide (hi 1≤1) &&
  decide (0≤lo 2) && decide (lo 2≤hi 2) && decide (hi 2≤1) && decide (lo 3≤hi 3)

def minL (base : ℚ) : List ℚ → ℚ
  | [] => base
  | a :: l => min a (minL base l)

/-- One Boolean for a whole box: the sixteen supplied points are the corners
of `[lo,hi]` in the order `8*v0+4*v1+2*v2+v3` (`v_i=1` the upper endpoint of
coordinate `i`), the box satisfies `boxOK`, and every corner lower bound
exceeds the interpolation allowance of the row. -/
def boxCheck16 (lo hi : Fin 4 → ℚ) (r : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Fin 4 → ℚ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : ℚ) : Bool :=
  pointEq4 p0 (cornerQ4 lo hi ![false,false,false,false]) &&
  pointEq4 p1 (cornerQ4 lo hi ![false,false,false,true]) &&
  pointEq4 p2 (cornerQ4 lo hi ![false,false,true,false]) &&
  pointEq4 p3 (cornerQ4 lo hi ![false,false,true,true]) &&
  pointEq4 p4 (cornerQ4 lo hi ![false,true,false,false]) &&
  pointEq4 p5 (cornerQ4 lo hi ![false,true,false,true]) &&
  pointEq4 p6 (cornerQ4 lo hi ![false,true,true,false]) &&
  pointEq4 p7 (cornerQ4 lo hi ![false,true,true,true]) &&
  pointEq4 p8 (cornerQ4 lo hi ![true,false,false,false]) &&
  pointEq4 p9 (cornerQ4 lo hi ![true,false,false,true]) &&
  pointEq4 p10 (cornerQ4 lo hi ![true,false,true,false]) &&
  pointEq4 p11 (cornerQ4 lo hi ![true,false,true,true]) &&
  pointEq4 p12 (cornerQ4 lo hi ![true,true,false,false]) &&
  pointEq4 p13 (cornerQ4 lo hi ![true,true,false,true]) &&
  pointEq4 p14 (cornerQ4 lo hi ![true,true,true,false]) &&
  pointEq4 p15 (cornerQ4 lo hi ![true,true,true,true]) &&
  boxOK lo hi &&
  decide (allowance9 lo hi r<
    minL f0 [f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15])

end Erdos513.SurrogateSBox9
