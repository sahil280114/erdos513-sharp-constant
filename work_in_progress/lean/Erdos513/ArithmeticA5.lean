/- Three-circle comparison with the corrected depth-two group (Table A5). -/
import Erdos513.ArithmeticA4

namespace Erdos513.ArithmeticA5
open ArithmeticRows ArithmeticSectorSupport
open scoped BigOperators
noncomputable section

def radius : ℝ := ArithmeticA3.radius
def cap : ℝ := ArithmeticA3.cap
def slack : ℝ := 3/400
def triangular (n : ℕ) : ℕ := n*(n+1)/2

def factor (M : ℕ → ℤ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  (radius^(triangular (n-1)):ℂ)*M 0 (-(n:ℤ))+
    (x^n:ℂ)*((radius^(triangular (n-1)):ℂ)*M 0 n)+
  (radius^(triangular (n-1)+1-n):ℂ)*M 1 (-(n:ℤ))+
    (x^n:ℂ)*((radius^(triangular (n-1)+1+n):ℂ)*M 1 n)+
  (radius^(triangular (n-1)+3-2*n):ℂ)*M 2 (-(n:ℤ))+
    (x^n:ℂ)*((radius^(triangular (n-1)+3+2*n):ℂ)*M 2 n)

def mean (M : ℕ → ℤ → ℂ) : ℂ := M 0 0+(radius:ℂ)*M 1 0+(radius^3:ℂ)*M 2 0

def correctionDirection : ℂ :=
  star (ArithmeticA4.leftRay 2+ArithmeticA4.rightRay 2)/
    (1+dot (ArithmeticA4.leftRay 2) (ArithmeticA4.rightRay 2):ℝ)

def correctedFactor (M : ℕ → ℤ → ℂ) (σ x t : ℝ) (n : ℕ) : ℂ :=
  chi t^n*factor M x n-
    if n=2 then (cap*σ:ℂ)*correctionDirection else 0

def adverse (M : ℕ → ℤ → ℂ) (σ x t : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 3 then
    support 0 (ArithmeticA4.leftRay n) (ArithmeticA4.rightRay n)
      (-star (correctedFactor M σ x t n))
  else ‖factor M x n‖

def tail : ℝ := (1+radius^35)*radius^10/(1-radius^5)

def lower (M : ℕ → ℤ → ℂ) (σ x t : ℝ) : ℝ :=
  (mean M+chi t*factor M x 1).re+cap*(1-slack)*σ-
    (∑ k : Fin 5, adverse M σ x t (k.val+2))-tail

def rowLower (rows : List Row) (x t : ℝ) : ℝ := lower (moment rows) (mass rows 2) x t

def Valid (rows : List Row) : Prop := 0<total rows ∧ ∀ r∈rows, r.group≤2

end
end Erdos513.ArithmeticA5
