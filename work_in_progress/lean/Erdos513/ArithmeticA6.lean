/- Shared annular-sector comparison for Tables A6, A7, and A8. -/
import Erdos513.ArithmeticA5

namespace Erdos513.ArithmeticA6
open ArithmeticRows ArithmeticSectorSupport
open scoped BigOperators
noncomputable section

def radius : ℝ := ArithmeticA5.radius
def cap : ℝ := ArithmeticA5.cap

def collapse (M : ℕ → ℤ → ℂ) (g : ℕ) (n : ℤ) : ℂ :=
  if g=2 then M 2 n+M 3 n else M g n

def factor (M : ℕ → ℤ → ℂ) (x : ℝ) (n : ℕ) : ℂ := ArithmeticA5.factor (collapse M) x n
def mean (M : ℕ → ℤ → ℂ) : ℂ := ArithmeticA5.mean (collapse M)

def leftRay (n : ℕ) : ℂ := chi (3/5)^(n*(n-1))
def rightRay (n : ℕ) : ℂ := chi (19/25)^(n*(n-1))
def innerRadius (n : ℕ) : ℝ := (15/32)^(ArithmeticA5.triangular (n-1))

def correctionDirection : ℂ := star (leftRay 2+rightRay 2)/(1+dot (leftRay 2) (rightRay 2):ℝ)

def correctedFactor (M : ℕ → ℤ → ℂ) (σ x t : ℝ) (n : ℕ) : ℂ :=
  chi t^n*factor M x n-if n=2 then (cap*σ:ℂ)*correctionDirection else 0

def adverse (M : ℕ → ℤ → ℂ) (σ x t : ℝ) (n : ℕ) : ℝ :=
  if n≤4 then support (innerRadius n) (leftRay n) (rightRay n)
    (-star (correctedFactor M σ x t n)) else ‖factor M x n‖

def tail : ℝ := ArithmeticA5.tail

def lower (M : ℕ → ℤ → ℂ) (σ x t : ℝ) : ℝ :=
  (mean M+chi t*factor M x 1).re+cap*σ-
    (∑ k : Fin 5, adverse M σ x t (k.val+2))-tail

def rowLower (rows : List Row) (x t : ℝ) : ℝ := lower (moment rows) (mass rows 3) x t
def Valid (rows : List Row) : Prop := 0<total rows ∧ ∀ r∈rows, r.group≤3

end
end Erdos513.ArithmeticA6
