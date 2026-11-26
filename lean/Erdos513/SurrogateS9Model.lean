/- The ninth Table S model (Section 9.3): coincident classes `F,J` (`d+D=E`)
of order at least four, before its connection to actual knots. With `h=8` the
scaled frequencies are `8n` on `F` and `8(n-u)` on `J`, `u=d/E`, so the
transport factors are monomials `a^(p+dp·u)·b^(q+dq·u)` with affine real
exponents. Columns are those of `make_columns('Coincident-4')` in
`audit/analytic_reduction/check_s_peaks.py`; the mode index is the 19-mode
index of Table D, `n = v.2.val - 9`; raw rows are Gaussian integers at scale
`2^30`; parameters are `p=(a,b,u,t)`; the cap is `C₁ = 171/100`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8 and 9. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.SurrogateMonomialCorners

namespace Erdos513.SurrogateS9Model
open SurrogateNorms SurrogateSamples SurrogateCoefficientMean SurrogateParameter
open SurrogateTransport SurrogateIntegerQuadrature
open Certificates.IntervalKernel
open scoped BigOperators

/-- Affine exponents `(p,dp,q,dq)` of one factor `a^(p+dp·u)·b^(q+dq·u)`. -/
structure Exps where
  p : ℤ
  dp : ℤ
  q : ℤ
  dq : ℤ
  deriving DecidableEq, Repr

structure Column where
  pivot : Fin 3
  exps : Fin 3 → Exps
  known : Bool
  phase : Bool

/-- The transport factor at knot `k`, with real powers (`Real.rpow`). -/
noncomputable def factors (c : Column) (a b u : ℝ) (k : Fin 3) : ℝ :=
  a^(((c.exps k).p:ℝ)+((c.exps k).dp:ℝ)*u)*b^(((c.exps k).q:ℝ)+((c.exps k).dq:ℝ)*u)

/-- One transported test column; a phase column carries `exp(iπt)`. -/
noncomputable def column (c : Column) (a b u t : ℝ) (raw : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  testColumn (factors c a b u) c.pivot c.known
    (if c.phase then SurrogateMonomialRows.phase t else 1) raw k

/-- The model denominator `h`. -/
def height : ℕ := 8

abbrev Index := Fin 2 × Fin 19
abbrev Raw := Fin 3 → Index → GI

/-- Constant part `c=8n` of the scaled frequency `m=c+d·u`, `n = v.2.val - 9`. -/
def modeConst (v : Index) : ℤ := 8*((v.2.val:ℤ)-9)
/-- Slope `d` of the scaled frequency: `0` on `F` (coordinate 0), `-8` on `J`. -/
def modeSlope (v : Index) : ℤ := if v.1=0 then 0 else -8

/-- The pivot of frequency `m=c+d·u`, decided at `u=1/4`: `m≤0`, `0<m≤8`, `8<m`. -/
def pivot (c d : ℤ) : Fin 3 := if 4*c+d≤0 then 0 else if 4*c+d≤32 then 1 else 2

/-- The three factor exponents of frequency `m=c+d·u` relative to its pivot. -/
def exponents (c d : ℤ) : Fin 3 → Exps :=
  if 4*c+d≤0 then ![⟨0,0,0,0⟩,⟨-c,-d,0,0⟩,⟨-c,-d,8-c,-d⟩]
  else if 4*c+d≤32 then ![⟨c,d,0,0⟩,⟨0,0,0,0⟩,⟨0,0,8-c,-d⟩]
  else ![⟨c,d,c-8,d⟩,⟨0,0,c-8,d⟩,⟨0,0,0,0⟩]

/-- Anchors `F₀,F₁,J₀,J₂`; only `J₂` carries the phase `exp(iπt)`. -/
def columns (v : Index) : Column where
  pivot := pivot (modeConst v) (modeSlope v)
  exps := exponents (modeConst v) (modeSlope v)
  known := decide ((v.1=0 ∧ (v.2.val=9 ∨ v.2.val=10)) ∨
    (v.1=1 ∧ (v.2.val=9 ∨ v.2.val=11)))
  phase := decide (v.1=1 ∧ v.2.val=11)

theorem exponents_pivot (c d : ℤ) : exponents c d (pivot c d)=⟨0,0,0,0⟩ := by
  unfold exponents pivot
  split_ifs <;> rfl

/-- Every column has the unit factor at its pivot. -/
theorem factors_pivot (v : Index) (a b u : ℝ) :
    factors (columns v) a b u (columns v).pivot=1 := by
  simp [factors,columns,exponents_pivot]

/-- Coefficient vector of knot `k` for a complex raw row. -/
noncomputable def coefficients (a b u t : ℝ) (raw : Fin 3 → Index → ℂ) (k : Fin 3) :
    Coefficients (Fin 2) 19 :=
  WithLp.toLp 2 (fun v => column (columns v) a b u t (fun l => raw l v) k)

/-- The entries are the transported test rows of `SurrogateTransport`. -/
theorem coefficients_apply (a b u t : ℝ) (raw : Fin 3 → Index → ℂ) (k : Fin 3) (v : Index) :
    coefficients a b u t raw k v=
      testRows (fun v => factors (columns v) a b u) (fun v => (columns v).pivot)
        (fun v => (columns v).known)
        (fun v => if (columns v).phase then SurrogateMonomialRows.phase t else 1) raw k v := rfl

noncomputable def numerator (a b u : ℝ) (raw : Fin 3 → Index → ℂ) : ℝ :=
  SurrogateTransport.numerator (fun v => factors (columns v) a b u)
    (fun v => (columns v).known) raw

/-- `Ψ^{(2)}` with `(η,ζ)=(1/4,0)`: the two-component complete graph of weight `1/4`. -/
noncomputable def sampleNorm : MagnitudeNorm (Fin 2) :=
  graphMagnitudeNorm admissible_completeKernel
    (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1/4)

def rawPoints (raw : Raw) (k : Fin 3) (v : Index) : QPoint := point 30 (raw k v)

/-- Margin of an arbitrary complex raw row at real parameters `p=(a,b,u,t)`. -/
noncomputable def complexMargin9 (raw : Fin 3 → Index → ℂ) (p : Fin 4 → ℝ) : ℝ :=
  numerator (p 0) (p 1) (p 2) raw-
    (171/100)*∑ k,value sampleNorm (coefficients (p 0) (p 1) (p 2) (p 3) raw k)

/-- Margin of a Gaussian-integer raw row (scale `2^30`) at `p=(a,b,u,t)`. -/
noncomputable def margin9 (raw : Raw) (p : Fin 4 → ℝ) : ℝ :=
  coefficientMargin sampleNorm (171/100)
    (numerator (p 0) (p 1) (p 2) (fun k v => pointValue (rawPoints raw k v)))
    (coefficients (p 0) (p 1) (p 2) (p 3) (fun k v => pointValue (rawPoints raw k v)))

theorem margin9_eq_complexMargin9 (raw : Raw) (p : Fin 4 → ℝ) :
    margin9 raw p=complexMargin9 (fun k v => pointValue (rawPoints raw k v)) p := rfl

end Erdos513.SurrogateS9Model
