/-
Bisection trees of the equal-gap certificate (Theorem 5.3) and of the tail certificate (Lemma 5.2).

Initial cells (equal gaps): `σ ∈ [k, k+1]` (`k < 4`), `x, y ∈ [0, 1/2]` or `[1/2, 1]`, `φ_{-2}, φ_2 ∈ P·[-1 + j/2, -1/2 + j/2]`
(`j < 4`), `φ_{-1} ∈ P·[j/2, (j+1)/2]` (`j < 2`), with `P = 314159265358980/10^14 > π`. A node bisects one axis
(0 σ, 1 x, 2 y, 3 φ_{-2}, 4 φ_{-1}, 5 φ_2) at the midpoint. Endpoint enclosures of `e^{-σ}` and `e^{iφ}` are carried
along: the midpoint enclosure is the left one times the factor `e^{-2^{-(d+1)}}` (σ, depth `d`) or `e^{i P 2^{-(d+2)}}`
(phases). Tail cells: `x ∈ [0, 1]`, `ψ ∈ P·[-1 + j/4, -1 + (j+1)/4]` (`j < 8`), axes 0 x, 1 ψ.
-/
import Mt51aCert.KLeaf

namespace Mt51aCert

/-- `P = 314159265358980 / 10^14 = PN / PD`. -/
def PN : Nat := 15707963267949
def PD : Nat := 5000000000000

/-- Midpoint of two dyadics. -/
@[inline] def Dy.mid (a b : Dy) : Dy := let s := a.add b; ⟨s.m, s.e + 1⟩

/-- Certificate tree. `leaf i ν t0 … t4`: index `i`, `2^ν` arcs, `t = 2^24 τ`. -/
inductive KT where
  | node (axis : Nat) (l r : KT)
  | skip
  | leaf (i nu : Nat) (t0 t1 t2 t3 t4 : GI)
  deriving Inhabited

/-- Constants of a check. `tabs[p]` is the table for `ν = nu0 + p`. -/
structure KConst where
  E2 : Nat
  k : Nat
  E : Nat
  F : Nat
  rho : Nat
  nu0 : Nat
  tabs : List (List (List GI))
  facS : List RE
  facP : List CE

/-- Walk state: endpoints of `x`, `y`; enclosures at the endpoints of `σ` and the phases; depths. -/
structure KSt where
  x0 : Dy
  x1 : Dy
  y0 : Dy
  y1 : Dy
  es0 : RE
  es1 : RE
  ds : Nat
  ea0 : CE
  ea1 : CE
  da : Nat
  eb0 : CE
  eb1 : CE
  db : Nat
  ec0 : CE
  ec1 : CE
  dc : Nat

/-- The equal-gap leaf test. -/
def kLeafOK (K : KConst) (st : KSt) (i nu : Nat) (t0 t1 t2 t3 t4 : GI) : Bool :=
  (i == 0 || i == 1) && K.nu0 ≤ nu && nu - K.nu0 < K.tabs.length && decide (nu ≤ K.E) &&
    leafOK K.F (l1Upper K.E K.F K.rho nu (K.tabs.getD (nu - K.nu0) []) [t0, t1, t2, t3, t4])
      (kLower K.E2 K.k i ⟨st.x0, st.x1, st.y0, st.y1, st.es0, st.es1, st.ea0, st.ea1, st.eb0, st.eb1,
        st.ec0, st.ec1⟩ t0 t1 t2 t3 t4)

/-- Check a tree: every leaf passes, every skip box has `x_lo > y_hi`. -/
def kWalk (K : KConst) : KSt → KT → Bool
  | st, .node ax l r =>
    if ax = 0 then
      let em := RE.mul K.E2 st.es0 (K.facS.getD st.ds default)
      decide (st.ds < K.facS.length) &&
        kWalk K { st with es1 := em, ds := st.ds + 1 } l && kWalk K { st with es0 := em, ds := st.ds + 1 } r
    else if ax = 1 then
      let m := Dy.mid st.x0 st.x1
      kWalk K { st with x1 := m } l && kWalk K { st with x0 := m } r
    else if ax = 2 then
      let m := Dy.mid st.y0 st.y1
      kWalk K { st with y1 := m } l && kWalk K { st with y0 := m } r
    else if ax = 3 then
      let em := CE.mul K.E2 st.ea0 (K.facP.getD st.da default)
      decide (st.da < K.facP.length) &&
        kWalk K { st with ea1 := em, da := st.da + 1 } l && kWalk K { st with ea0 := em, da := st.da + 1 } r
    else if ax = 4 then
      let em := CE.mul K.E2 st.eb0 (K.facP.getD st.db default)
      decide (st.db < K.facP.length) &&
        kWalk K { st with eb1 := em, db := st.db + 1 } l && kWalk K { st with eb0 := em, db := st.db + 1 } r
    else if ax = 5 then
      let em := CE.mul K.E2 st.ec0 (K.facP.getD st.dc default)
      decide (st.dc < K.facP.length) &&
        kWalk K { st with ec1 := em, dc := st.dc + 1 } l && kWalk K { st with ec0 := em, dc := st.dc + 1 } r
    else false
  | st, .skip => Dy.lt st.y1 st.x0
  | st, .leaf i nu t0 t1 t2 t3 t4 => kLeafOK K st i nu t0 t1 t2 t3 t4

/-- Taylor degrees and the enclosure scale used for the corner and factor enclosures. -/
def nCorner : Nat := 64
def nFactor : Nat := 40

/-- `e^{-k}` for `k = 0, …, 4`. -/
def cornersS (E2 : Nat) : List RE := (List.range 5).map fun (k : Nat) => expTaylor E2 (-(k : Int)) 1 nCorner
/-- `e^{i P u}` for `u = -1, -1/2, 0, 1/2, 1` (index `0 … 4`). -/
def cornersP (E2 : Nat) : List CE :=
  (List.range 5).map fun (j : Nat) => cisTaylor E2 (((j : Int) - 2) * (PN : Int)) (2 * PD) nCorner
/-- `facS[d] = e^{-2^{-(d+1)}}`, `facP[d] = e^{i P 2^{-(d+2)}}` for `d < D`. -/
def facSList (E2 D : Nat) : List RE := (List.range D).map fun d => expTaylor E2 (-1) (2 ^ (d + 1)) nFactor
def facPList (E2 D : Nat) : List CE := (List.range D).map fun d => cisTaylor E2 (PN : Int) (PD * 2 ^ (d + 2)) nFactor

/-- Initial state of the equal-gap cell with indices `(is, ix, iy, ia, ib, ic)`. -/
def kCellSt (E2 : Nat) (is ix iy ia ib ic : Nat) : KSt :=
  let cS := cornersS E2
  let cP := cornersP E2
  { x0 := ⟨ix, 1⟩, x1 := ⟨ix + 1, 1⟩, y0 := ⟨iy, 1⟩, y1 := ⟨iy + 1, 1⟩,
    es0 := cS.getD is default, es1 := cS.getD (is + 1) default, ds := 0,
    ea0 := cP.getD ia default, ea1 := cP.getD (ia + 1) default, da := 0,
    eb0 := cP.getD (ib + 2) default, eb1 := cP.getD (ib + 3) default, db := 0,
    ec0 := cP.getD ic default, ec1 := cP.getD (ic + 1) default, dc := 0 }

/-- Index `n < 512` of an equal-gap cell: `n = ((((is·2 + ix)·2 + iy)·4 + ia)·2 + ib)·4 + ic`. -/
def kCellOf (E2 n : Nat) : KSt :=
  kCellSt E2 (n / 128) (n / 64 % 2) (n / 32 % 2) (n / 8 % 4) (n / 4 % 2) (n % 4)

/-- Check the trees of the consecutive cells `n, n+1, …`. -/
def kCellsFrom (K : KConst) : Nat → List KT → Bool
  | _, [] => true
  | n, tr :: rest => decide (n < 512) && kWalk K (kCellOf K.E2 n) tr && kCellsFrom K (n + 1) rest

/-- The constants of the equal-gap check: enclosures at scale `2^-96`, arcs tables for `ν = 4, …`, scale `2^-128`,
table error `2^64`, leaf scale `2^-64`, factor tables of depth 48. -/
def kConst (tabs : List (List (List GI))) : KConst :=
  ⟨96, 200, 128, 64, 2 ^ 64, 4, tabs, facSList 96 48, facPList 96 48⟩

end Mt51aCert
