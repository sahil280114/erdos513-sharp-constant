/- Exact fixed-radius two-circle comparison in Section11/Table A3. -/
import Erdos513.ArithmeticA2

namespace Erdos513.ArithmeticA3
open ArithmeticRows
open scoped BigOperators
noncomputable section

def radius : ℝ := 8/25
def cap : ℝ := 85459/50000

def factor (M : ℕ → ℤ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  (radius^(n-1):ℂ)*M 0 (-(n:ℤ))+
    (x^n:ℂ)*((radius^(n-1):ℂ)*M 0 n)+M 1 (-(n:ℤ))+
      (x^n:ℂ)*((radius^(2*n):ℂ)*M 1 n)

def tail : ℝ := (1+radius^21)*radius^15/(1-radius^6)

def lower (M : ℕ → ℤ → ℂ) (x t : ℝ) : ℝ :=
  (M 0 0+(radius:ℂ)*M 1 0+chi t*factor M x 1).re-
    (∑ k : Fin 5, radius^((k.val+1)*k.val/2)*‖factor M x (k.val+2)‖)-tail

def rowLower (rows : List Row) (x t : ℝ) : ℝ := lower (moment rows) x t

def Valid (rows : List Row) : Prop := ArithmeticA2.Valid rows

end
end Erdos513.ArithmeticA3
