/- Exact two-circle comparison at an attained maximum, Section11/Table A2. -/
import Erdos513.ArithmeticRows

namespace Erdos513.ArithmeticA2
open ArithmeticRows
open scoped BigOperators
noncomputable section

def cap : ℝ := 85459/50000

def factor (M : ℕ → ℤ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  (x^(n-1):ℂ)*M 0 (-(n:ℤ))+(x^(2*n-1):ℂ)*M 0 n+
    M 1 (-(n:ℤ))+(x^(3*n):ℂ)*M 1 n

def tail (x : ℝ) : ℝ := (1+x^21)*x^15/(1-x^6)

def lower (M : ℕ → ℤ → ℂ) (x t : ℝ) : ℝ :=
  (M 0 0+(x:ℂ)*M 1 0+chi t*factor M x 1).re-
    (∑ k : Fin 5, x^((k.val+1)*k.val/2)*‖factor M x (k.val+2)‖)-tail x

def rowLower (rows : List Row) (x t : ℝ) : ℝ := lower (moment rows) x t

def Valid (rows : List Row) : Prop := 0<total rows ∧ ∀ r ∈ rows, r.group ≤ 1

end
end Erdos513.ArithmeticA2
