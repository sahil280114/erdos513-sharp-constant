/- The exact first arithmetic-window comparison from Section11, Table A1. -/
import Erdos513.ArithmeticRows

namespace Erdos513.ArithmeticA1
open ArithmeticRows
open scoped BigOperators

noncomputable section

def cap : ℝ := 171/100
def energy : ℝ := cap^2-2
def pairCap : ℝ := energy/2
def rho (x : ℝ) : ℝ := Real.sqrt (energy-x^2)

def pair (M : ℤ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  M (-(n:ℤ))+(x^n:ℂ)*M n

def lower (M : ℤ → ℂ) (x t : ℝ) : ℝ :=
  (M 0+chi t*pair M x 1).re-
    rho x*(∑ k : Fin 5, pairCap^((k.val+1)^2/4)*‖pair M x (k.val+2)‖)-
      2*rho x*pairCap^9/(1-pairCap^3)

def rowLower (rows : List Row) (x t : ℝ) : ℝ :=
  lower (moment rows 0) x t

def Valid (rows : List Row) : Prop := 0<total rows ∧ ∀ r ∈ rows, r.group=0

theorem cap_pos : 0<cap := by norm_num [cap]
theorem pairCap_pos : 0<pairCap := by norm_num [pairCap,energy,cap]
theorem pairCap_lt_one : pairCap<1 := by norm_num [pairCap,energy,cap]

end
end Erdos513.ArithmeticA1
