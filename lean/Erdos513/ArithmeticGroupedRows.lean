/- Actual positive weighted angular averaging with several circle groups.
Section 11, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticRowsAlgebra
import Erdos513.ArithmeticA2

namespace Erdos513.ArithmeticGroupedRows

open ArithmeticRows
open scoped BigOperators
noncomputable section

def averageAt (d : ℕ) (rows : List Row) (F : ℕ → ℂ → ℂ) : ℂ :=
  (rows.map fun r => (normalizedWeight d r:ℂ)*star (sample r.direction)*
    F r.group (sample r.point)).sum

def average (rows : List Row) (F : ℕ → ℂ → ℂ) : ℂ := averageAt (total rows) rows F

theorem averageAt_add (d : ℕ) (rows : List Row) (F G : ℕ → ℂ → ℂ) :
    averageAt d rows (fun g z => F g z+G g z)=averageAt d rows F+averageAt d rows G := by
  induction rows with
  | nil => simp [averageAt]
  | cons r rows ih => simp only [averageAt,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem averageAt_const_mul (d : ℕ) (rows : List Row) (c : ℂ) (F : ℕ → ℂ → ℂ) :
    averageAt d rows (fun g z => c*F g z)=c*averageAt d rows F := by
  induction rows with
  | nil => simp [averageAt]
  | cons r rows ih => simp only [averageAt,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem averageAt_zero (d : ℕ) (rows : List Row) :
    averageAt d rows (fun _ _ => 0)=0 := by simp [averageAt]

theorem averageAt_finsetSum {ι : Type*} (d : ℕ) (rows : List Row)
    (s : Finset ι) (F : ι → ℕ → ℂ → ℂ) :
    averageAt d rows (fun g z => ∑ i ∈ s,F i g z)=
      ∑ i ∈ s,averageAt d rows (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [averageAt_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,averageAt_add,ih]

theorem averageAt_power (d g : ℕ) (rows : List Row) (n : ℤ) :
    averageAt d rows (fun h z => if h=g then z^n else 0)=momentAt d g n rows := by
  unfold averageAt momentAt
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  split <;> simp_all

theorem average_congr (rows : List Row) (F G : ℕ → ℂ → ℂ)
    (h : ∀ r ∈ rows, F r.group (sample r.point)=G r.group (sample r.point)) :
    average rows F=average rows G := by
  unfold average averageAt
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  rw [h r hr]

theorem average_re (rows : List Row) (F : ℕ → ℂ → ℂ) :
    (average rows F).re=ArithmeticRows.average rows
      (fun r => (star (sample r.direction)*F r.group (sample r.point)).re) := by
  have hh (d : ℕ) (rs : List Row) :
      (averageAt d rs F).re=(rs.map fun r => normalizedWeight d r*
        (star (sample r.direction)*F r.group (sample r.point)).re).sum := by
    induction rs with
    | nil => simp [averageAt]
    | cons r rs ih =>
      simp only [averageAt,List.map_cons,List.sum_cons,Complex.add_re] at ih ⊢
      rw [ih]
      simp [mul_assoc,Complex.mul_re]
  exact hh (total rows) rows

theorem average_re_le (rows : List Row) (hr : 0<total rows) (F : ℕ → ℂ → ℂ)
    {C : ℝ} (hc : ∀ r ∈ rows, ‖F r.group (sample r.point)‖ ≤ C) :
    (average rows F).re ≤ C := by
  rw [average_re]
  apply ArithmeticRows.average_le rows hr _ C
  intro r hmem
  calc
    _ ≤ ‖star (sample r.direction)*F r.group (sample r.point)‖ := Complex.re_le_norm _
    _ = ‖F r.group (sample r.point)‖ := by simp [norm_mul]
    _ ≤ C := hc r hmem

def basis (x : ℝ) (n g : ℕ) (z : ℂ) : ℂ :=
  (x^(n-1):ℂ)*(if g=0 then z^(-(n:ℤ)) else 0)+
  (x^(2*n-1):ℂ)*(if g=0 then z^(n:ℤ) else 0)+
  (if g=1 then z^(-(n:ℤ)) else 0)+
  (x^(3*n):ℂ)*(if g=1 then z^(n:ℤ) else 0)

def constant (x : ℝ) (g : ℕ) : ℂ :=
  (if g=0 then 1 else 0)+(x:ℂ)*(if g=1 then 1 else 0)

def polynomial (a : ℕ → ℂ) (x : ℝ) (N g : ℕ) (z : ℂ) : ℂ :=
  constant x g+∑ n ∈ Finset.range N,a n*basis x (n+1) g z

theorem average_basis (rows : List Row) (x : ℝ) (n : ℕ) :
    average rows (basis x n)=ArithmeticA2.factor (moment rows) x n := by
  unfold average basis
  simp only [averageAt_add,averageAt_const_mul,averageAt_power,
    ArithmeticA2.factor,moment]

theorem average_constant (rows : List Row) (x : ℝ) :
    average rows (fun g _ => constant x g)=moment rows 0 0+(x:ℂ)*moment rows 1 0 := by
  unfold average constant
  rw [averageAt_add,averageAt_const_mul]
  have h (g : ℕ) : averageAt (total rows) rows (fun h _ => if h=g then (1:ℂ) else 0)=
      moment rows g 0 := by simpa only [zpow_zero,moment] using averageAt_power (total rows) g rows 0
  rw [h,h]

theorem average_polynomial (rows : List Row) (a : ℕ → ℂ) (x : ℝ) (N : ℕ) :
    average rows (polynomial a x N)=moment rows 0 0+(x:ℂ)*moment rows 1 0+
      ∑ n ∈ Finset.range N,a n*ArithmeticA2.factor (moment rows) x (n+1) := by
  unfold polynomial average
  rw [averageAt_add,averageAt_finsetSum]
  rw [show averageAt (total rows) rows (fun g _ => constant x g)=
    moment rows 0 0+(x:ℂ)*moment rows 1 0 from average_constant rows x]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [averageAt_const_mul]
  rw [show averageAt (total rows) rows (basis x (n+1))=
    ArithmeticA2.factor (moment rows) x (n+1) from average_basis rows x (n+1)]

end
end Erdos513.ArithmeticGroupedRows
