/- Fixed-radius two-circle positive angular moment algebra, Section 11.
Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticGroupedRows

namespace Erdos513.ArithmeticFixedRows
open ArithmeticRows ArithmeticGroupedRows
open scoped BigOperators
noncomputable section

def factor (M : ℕ → ℤ → ℂ) (R x : ℝ) (n : ℕ) : ℂ :=
  (R:ℂ)^(n-1)*(M 0 (-(n:ℤ))+(x:ℂ)^n*M 0 n)+
    M 1 (-(n:ℤ))+(R:ℂ)^(2*n)*(x:ℂ)^n*M 1 n

def basis (R x : ℝ) (n g : ℕ) (z : ℂ) : ℂ :=
  (R:ℂ)^(n-1)*((if g=0 then z^(-(n:ℤ)) else 0)+
    (x:ℂ)^n*(if g=0 then z^(n:ℤ) else 0))+
  (if g=1 then z^(-(n:ℤ)) else 0)+
  ((R:ℂ)^(2*n)*(x:ℂ)^n)*(if g=1 then z^(n:ℤ) else 0)

def polynomial (a : ℕ → ℂ) (R x : ℝ) (N g : ℕ) (z : ℂ) : ℂ :=
  constant R g+∑ n ∈ Finset.range N,a n*basis R x (n+1) g z

theorem average_basis (rows : List Row) (R x : ℝ) (n : ℕ) :
    ArithmeticGroupedRows.average rows (basis R x n)=factor (moment rows) R x n := by
  unfold ArithmeticGroupedRows.average basis
  simp only [averageAt_add,averageAt_const_mul,averageAt_power,factor,moment]

theorem average_polynomial (rows : List Row) (a : ℕ → ℂ) (R x : ℝ) (N : ℕ) :
    ArithmeticGroupedRows.average rows (polynomial a R x N)=
      moment rows 0 0+(R:ℂ)*moment rows 1 0+
      ∑ n ∈ Finset.range N,a n*factor (moment rows) R x (n+1) := by
  unfold polynomial ArithmeticGroupedRows.average
  rw [averageAt_add,averageAt_finsetSum]
  rw [show averageAt (total rows) rows (fun g _ => constant R g)=
    moment rows 0 0+(R:ℂ)*moment rows 1 0 from average_constant rows R]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [averageAt_const_mul]
  rw [show averageAt (total rows) rows (basis R x (n+1))=
    factor (moment rows) R x (n+1) from average_basis rows R x (n+1)]

end
end Erdos513.ArithmeticFixedRows
