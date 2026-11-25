/- Fixed-radius two-circle comparison with the first two product sectors. -/
import Erdos513.ArithmeticA3
import Erdos513.ArithmeticSectorSupportBasic

namespace Erdos513.ArithmeticA4
open ArithmeticRows ArithmeticSectorSupport
open scoped BigOperators
noncomputable section

def radius : ℝ := ArithmeticA3.radius
def cap : ℝ := ArithmeticA3.cap

def leftRay (n : ℕ) : ℂ := chi (3/5)^(n*(n-1))
def rightRay (n : ℕ) : ℂ := chi 1^(n*(n-1))

def adverse (M : ℕ → ℤ → ℂ) (x t : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 3 then
    support 0 (leftRay n) (rightRay n) (-star (chi t^n*ArithmeticA3.factor M x n))
  else ‖ArithmeticA3.factor M x n‖

def lower (M : ℕ → ℤ → ℂ) (x t : ℝ) : ℝ :=
  (M 0 0+(radius:ℂ)*M 1 0+chi t*ArithmeticA3.factor M x 1).re-
    (∑ k : Fin 5, radius^((k.val+1)*k.val/2)*adverse M x t (k.val+2))-
      ArithmeticA3.tail

def rowLower (rows : List Row) (x t : ℝ) : ℝ := lower (moment rows) x t

def Valid (rows : List Row) : Prop := ArithmeticA2.Valid rows

end
end Erdos513.ArithmeticA4
