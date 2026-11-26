/- The kernel-computable mixed interpolation allowance of a Table D box and
the Boolean box check. The arithmetic is that of the independent audit
`audit/certificates/verify_d_rows.py` (`interpolation`): exact rationals,
upper roots at scale 2^50, `22/7` for π.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Sections 8 and 10. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateDModels

namespace Erdos513.SurrogateBox
open SurrogateDModels SurrogateMonomialRows Certificates.IntervalKernel
open scoped BigOperators

/-- A corner of a parameter box; `v i=true` selects the upper endpoint of
coordinate `i` (`0,1,2` for `a,b,t`). -/
abbrev Corner := Fin 3 → Bool

def cornerQ (lo hi : Fin 3 → ℚ) (v : Corner) : Fin 3 → ℚ := fun i => if v i then hi i else lo i

/-- The eight corners, in the order `4*v0+2*v1+v2` of the tables. -/
def corners : List Corner :=
  [![false,false,false],![false,false,true],![false,true,false],![false,true,true],
   ![true,false,false],![true,false,true],![true,true,false],![true,true,true]]

/-- The four lower endpoints of the edges in direction `i`. -/
def lowCorners (i : Fin 3) : List Corner := corners.filter (fun v => !v i)

def cornerIndex (v : Corner) : Fin 8 :=
  match v 0,v 1,v 2 with
  | false,false,false => 0
  | false,false,true => 1
  | false,true,false => 2
  | false,true,true => 3
  | true,false,false => 4
  | true,false,true => 5
  | true,true,false => 6
  | true,true,true => 7

/-- Eight rows listed in table order, as a function of the corner. -/
def rowsOf (r : Fin 8 → Raw) : Corner → Raw := fun v => r (cornerIndex v)

def maxOver {α : Type} (f : α → ℤ) : List α → ℤ
  | [] => 0
  | a :: l => max (f a) (maxOver f l)

def minOver (f : Corner → ℚ) (base : ℚ) : List Corner → ℚ
  | [] => base
  | a :: l => min (f a) (minOver f base l)

/-- Upper rational square root at scale `2^50`: `(⌊√⌊x·2^100⌋⌋+1)/2^50`. -/
def upperRoot (x : ℚ) : ℚ := ((sqrtUp (x.num.toNat*2^100/x.den+1):ℕ):ℚ)/2^50

def iabs (x : ℤ) : ℤ := if 0≤x then x else -x
def gnorm2 (z : GI) : ℤ := z.re*z.re+z.im*z.im
def gdiff2 (z w : GI) : ℤ := (w.re-z.re)*(w.re-z.re)+(w.im-z.im)*(w.im-z.im)

/-- Largest squared corner magnitude of a raw entry, in units `2^-60`. -/
def Msq (rows : Corner → Raw) (k : Fin 3) (col : Index) : ℤ :=
  maxOver (fun v => gnorm2 (rows v k col)) corners
/-- Largest squared edge difference in direction `i`, in units `2^-60`. -/
def Dsq (rows : Corner → Raw) (i k : Fin 3) (col : Index) : ℤ :=
  maxOver (fun u => gdiff2 (rows u k col) (rows (Function.update u i true) k col))
    (lowCorners i)
def Mq (rows : Corner → Raw) (k : Fin 3) (col : Index) : ℚ :=
  upperRoot ((Msq rows k col:ℚ)/2^60)
def Dq (rows : Corner → Raw) (i k : Fin 3) (col : Index) : ℚ :=
  upperRoot ((Dsq rows i k col:ℚ)/2^60)
/-- Real-part versions, used by the numerator; no roots are needed. -/
def Mre (rows : Corner → Raw) (k : Fin 3) (col : Index) : ℚ :=
  (maxOver (fun v => iabs (rows v k col).re) corners:ℚ)/2^30
def Dre (rows : Corner → Raw) (i k : Fin 3) (col : Index) : ℚ :=
  (maxOver (fun u => iabs ((rows (Function.update u i true) k col).re-(rows u k col).re))
    (lowCorners i):ℚ)/2^30

/-- `w²MB₂/8+wDB₁/4`; the magnitudes are not evaluated when both derivative
bounds vanish. -/
def entryQ (w M D b1 b2 : ℚ) : ℚ := if b1=0 ∧ b2=0 then 0 else w*w*M*b2/8+w*D*b1/4

/-- First-derivative bound of `a^p b^q` in coordinate `i` at the upper endpoints. -/
def d1Q (pq : ℕ × ℕ) (hi : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  if i=0 then (pq.1:ℚ)*(hi 0)^(pq.1-1)*(hi 1)^pq.2
  else if i=1 then (pq.2:ℚ)*(hi 1)^(pq.2-1)*(hi 0)^pq.1
  else 0
/-- Second-derivative bound of `a^p b^q` in coordinate `i` at the upper endpoints. -/
def d2Q (pq : ℕ × ℕ) (hi : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  if i=0 then (pq.1:ℚ)*((pq.1-1:ℕ):ℚ)*(hi 0)^(pq.1-1-1)*(hi 1)^pq.2
  else if i=1 then (pq.2:ℚ)*((pq.2-1:ℕ):ℚ)*(hi 1)^(pq.2-1-1)*(hi 0)^pq.1
  else 0
def ph1Q (i : Fin 3) : ℚ := if i=2 then 22/7 else 0
def ph2Q (i : Fin 3) : ℚ := if i=2 then (22/7)^2 else 0

/-- Interpolation error in coordinate `i` of the coefficient of one column at
knot `k`: the phase factor on the phase anchor, the transport monomials at the
replaced pivot of an unknown column, nothing elsewhere. -/
def columnErrorQ (c : Column) (lo hi : Fin 3 → ℚ) (M : Fin 3 → ℚ) (D : Fin 3 → Fin 3 → ℚ)
    (i k : Fin 3) : ℚ :=
  if c.known then
    (if c.phase then entryQ (hi i-lo i) (M k) (D i k) (ph1Q i) (ph2Q i) else 0)
  else if k=c.pivot then
    ∑ j,(if j=c.pivot then 0
      else entryQ (hi i-lo i) (M j) (D i j) (d1Q (c.powers j) hi i) (d2Q (c.powers j) hi i))
  else 0

/-- Interpolation error in coordinate `i` of the numerator part of one column. -/
def numErrorQ (c : Column) (lo hi : Fin 3 → ℚ) (M : Fin 3 → ℚ) (D : Fin 3 → Fin 3 → ℚ)
    (i : Fin 3) : ℚ :=
  if c.known then
    ∑ k,entryQ (hi i-lo i) (M k) (D i k) (d1Q (c.powers k) hi i) (d2Q (c.powers k) hi i)
  else 0

/-- Complete (all coordinates) interpolation error of one coefficient. -/
def coefficientErrorQ (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (k : Fin 3)
    (col : Index) : ℚ :=
  ∑ i,columnErrorQ (columns m col) lo hi (fun j => Mq rows j col)
    (fun i j => Dq rows i j col) i k

def numeratorErrorQ (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (col : Index) : ℚ :=
  ∑ i,numErrorQ (columns m col) lo hi (fun j => Mre rows j col)
    (fun i j => Dre rows i j col) i

/-- The mixed interpolation allowance of the box `[lo,hi]` for the eight
vertex rows `rows` (all equal for a fixed row). -/
def allowance (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) : ℚ :=
  (∑ a : Fin 2,∑ n : Fin 19,numeratorErrorQ m lo hi rows (a,n))+
    (85459/50000)*∑ k : Fin 3,
      upperRoot (∑ a : Fin 2,∑ n : Fin 19,(coefficientErrorQ m lo hi rows k (a,n))^2)

/-- The box is ordered and nonnegative, and every corner lower bound exceeds
the interpolation allowance. -/
def boxCheck (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (Lv : Corner → ℚ) : Bool :=
  decide (0≤lo 0) && decide (lo 0≤hi 0) && decide (0≤lo 1) && decide (lo 1≤hi 1) &&
    decide (0≤lo 2) && decide (lo 2≤hi 2) &&
    decide (allowance m lo hi rows<minOver Lv (Lv ![false,false,false]) corners)

end Erdos513.SurrogateBox
