/- Exact positive-row algebra for the three-circle A5 comparison.
Section 11 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticA5
import Erdos513.ArithmeticGroupedRows
import Erdos513.CurvatureProductSectors

namespace Erdos513.ArithmeticA5Rows
open ArithmeticRows ArithmeticGroupedRows ArithmeticA5
open CurvatureProfiles CurvatureSymmetric CurvatureProductSectors
open scoped BigOperators
noncomputable section

def basis (x : ℝ) (n g : ℕ) (z : ℂ) : ℂ :=
  (radius^(triangular (n-1)):ℂ)*(if g=0 then z^(-(n:ℤ)) else 0)+
    (x^n:ℂ)*((radius^(triangular (n-1)):ℂ)*(if g=0 then z^(n:ℤ) else 0))+
  (radius^(triangular (n-1)+1-n):ℂ)*(if g=1 then z^(-(n:ℤ)) else 0)+
    (x^n:ℂ)*((radius^(triangular (n-1)+1+n):ℂ)*(if g=1 then z^(n:ℤ) else 0))+
  (radius^(triangular (n-1)+3-2*n):ℂ)*(if g=2 then z^(-(n:ℤ)) else 0)+
    (x^n:ℂ)*((radius^(triangular (n-1)+3+2*n):ℂ)*(if g=2 then z^(n:ℤ) else 0))

def constant (g : ℕ) : ℂ :=
  (if g=0 then 1 else 0)+(radius:ℂ)*(if g=1 then 1 else 0)+
    (radius^3:ℂ)*(if g=2 then 1 else 0)

def polynomial (a : ℕ → ℂ) (x : ℝ) (N g : ℕ) (z : ℂ) : ℂ :=
  constant g+∑ n∈Finset.range N,a n*basis x (n+1) g z

theorem average_basis (rows : List Row) (x : ℝ) (n : ℕ) :
    ArithmeticGroupedRows.average rows (basis x n)=factor (moment rows) x n := by
  unfold ArithmeticGroupedRows.average basis
  simp only [averageAt_add,averageAt_const_mul,averageAt_power,factor,moment]

theorem average_constant (rows : List Row) :
    ArithmeticGroupedRows.average rows (fun g _ => constant g)=mean (moment rows) := by
  unfold ArithmeticGroupedRows.average constant
  simp only [averageAt_add,averageAt_const_mul]
  have h (g : ℕ) : averageAt (total rows) rows (fun h _ => if h=g then (1:ℂ) else 0)=
      moment rows g 0 := by simpa only [zpow_zero,moment] using averageAt_power (total rows) g rows 0
  rw [h,h,h]
  rfl

theorem average_polynomial (rows : List Row) (a : ℕ → ℂ) (x : ℝ) (N : ℕ) :
    ArithmeticGroupedRows.average rows (polynomial a x N)=
      mean (moment rows)+∑ n∈Finset.range N,a n*factor (moment rows) x (n+1) := by
  unfold polynomial ArithmeticGroupedRows.average
  rw [averageAt_add,averageAt_finsetSum]
  rw [show averageAt (total rows) rows (fun g _ => constant g)=
    mean (moment rows) from average_constant rows]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [averageAt_const_mul]
  rw [show averageAt (total rows) rows (basis x (n+1))=
    factor (moment rows) x (n+1) from average_basis rows x (n+1)]

def actualCoefficients (w : Curvatures) (k : ℤ) (ξ : ℂ) (n : ℕ) : ℂ :=
  normalizedOutward w k radius n*ξ^(n+1)

@[simp] theorem actualCoefficients_zero (w : Curvatures) (k : ℤ) (ξ : ℂ) :
    actualCoefficients w k ξ 0=ξ := by
  simp [actualCoefficients,normalizedOutward,scale,outwardMean_zero]

theorem average_polynomial_six (rows : List Row) (w : Curvatures) (k : ℤ)
    (x : ℝ) (ξ : ℂ) :
    ArithmeticGroupedRows.average rows (polynomial (actualCoefficients w k ξ) x 6)=
      (mean (moment rows)+ξ*factor (moment rows) x 1)+
        ∑ i : Fin 5,actualCoefficients w k ξ (i.val+1)*factor (moment rows) x (i.val+2) := by
  rw [average_polynomial,show (6:ℕ)=5+1 by omega,Finset.sum_range_succ']
  simp only [actualCoefficients_zero,zero_add,Nat.add_assoc,Nat.reduceAdd]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    actualCoefficients w k ξ (n+1)*factor (moment rows) x (n+2)) 5]
  ring

theorem average_corrected (rows : List Row) (F : ℕ → ℂ → ℂ) (C J : ℝ) :
    ArithmeticRows.average rows (fun r =>
      (star (sample r.direction)*F r.group (sample r.point)).re-
        (if r.group=2 then C*J-C*(1-slack) else 0))=
    (ArithmeticGroupedRows.average rows F).re-C*mass rows 2*J+C*(1-slack)*mass rows 2 := by
  rw [average_re]
  unfold ArithmeticRows.average mass
  generalize total rows=d
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> ring

theorem corrected_average_le (rows : List Row) (hr : 0<total rows)
    (F : ℕ → ℂ → ℂ) (C J ε : ℝ)
    (h : ∀ r∈rows,(star (sample r.direction)*F r.group (sample r.point)).re-
      (if r.group=2 then C*J-C*(1-slack) else 0)≤C+ε) :
    (ArithmeticGroupedRows.average rows F).re-C*mass rows 2*J+
      C*(1-slack)*mass rows 2≤C+ε := by
  rw [←average_corrected]
  exact ArithmeticRows.average_le rows hr _ _ h

end
end Erdos513.ArithmeticA5Rows
