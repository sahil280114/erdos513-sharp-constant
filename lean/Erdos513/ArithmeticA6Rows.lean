/- Four positive row groups at three depths, including the exact correction.
Sections 11/A6--A8, Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticA6
import Erdos513.ArithmeticA5Rows

namespace Erdos513.ArithmeticA6Rows
open ArithmeticRows ArithmeticGroupedRows ArithmeticA6
open CurvatureProfiles CurvatureProductSectors
open ArithmeticA5Rows (actualCoefficients actualCoefficients_zero)
open scoped BigOperators
noncomputable section

def depth (g : ℕ) : ℕ := if g=3 then 2 else g

theorem depth_le_two {g : ℕ} (hg : g≤3) : depth g≤2 := by
  unfold depth
  split <;> omega

def basis (x : ℝ) (n g : ℕ) (z : ℂ) : ℂ := ArithmeticA5Rows.basis x n (depth g) z
def constant (g : ℕ) : ℂ := ArithmeticA5Rows.constant (depth g)
def polynomial (a : ℕ → ℂ) (x : ℝ) (N g : ℕ) (z : ℂ) : ℂ :=
  constant g+∑ n∈Finset.range N,a n*basis x (n+1) g z

theorem polynomial_eq (a : ℕ → ℂ) (x : ℝ) (N g : ℕ) (z : ℂ) :
    polynomial a x N g z=ArithmeticA5Rows.polynomial a x N (depth g) z := rfl

theorem averageAt_power_depth (rows : List Row) (g : ℕ) (hg : g≤2) (n : ℤ) :
    averageAt (total rows) rows (fun h z => if depth h=g then z^n else 0)=
      collapse (moment rows) g n := by
  have he : (fun (h : ℕ) (z : ℂ) => if depth h=g then z^n else 0)=
      (fun h z => (if h=g then z^n else 0)+(if g=2 then (if h=3 then z^n else 0) else 0)) := by
    funext h z
    interval_cases g <;> by_cases hh : h=3 <;> simp [depth,hh]
  rw [he,averageAt_add]
  by_cases hg2 : g=2
  · simp only [hg2,ite_true,averageAt_power,collapse,moment]
  · simp only [hg2,ite_false,averageAt_zero,add_zero,averageAt_power,collapse,moment]

theorem average_basis (rows : List Row) (x : ℝ) (n : ℕ) :
    ArithmeticGroupedRows.average rows (basis x n)=factor (moment rows) x n := by
  unfold ArithmeticGroupedRows.average basis ArithmeticA5Rows.basis
  simp only [averageAt_add,averageAt_const_mul,
    averageAt_power_depth rows 0 (by omega),averageAt_power_depth rows 1 (by omega),
    averageAt_power_depth rows 2 (by omega),factor,ArithmeticA5.factor]

theorem average_constant (rows : List Row) :
    ArithmeticGroupedRows.average rows (fun g _ => constant g)=mean (moment rows) := by
  unfold ArithmeticGroupedRows.average constant ArithmeticA5Rows.constant
  simp only [averageAt_add,averageAt_const_mul]
  have h (g : ℕ) (hg : g≤2) :
      averageAt (total rows) rows (fun h _ => if depth h=g then (1:ℂ) else 0)=
      collapse (moment rows) g 0 := by
    simpa only [zpow_zero] using averageAt_power_depth rows g hg 0
  rw [h 0 (by omega),h 1 (by omega),h 2 (by omega)]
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
  exact congrArg (a n*·) (average_basis rows x (n+1))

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
        (if r.group=3 then C*J-C else 0))=
    (ArithmeticGroupedRows.average rows F).re-C*mass rows 3*J+C*mass rows 3 := by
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
      (if r.group=3 then C*J-C else 0)≤C+ε) :
    (ArithmeticGroupedRows.average rows F).re-C*mass rows 3*J+C*mass rows 3≤C+ε := by
  rw [←average_corrected]
  exact ArithmeticRows.average_le rows hr _ _ h

end
end Erdos513.ArithmeticA6Rows
