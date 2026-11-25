/-
Exact finite Laurent-polynomial pairing with the production angular row
moments. Positive row weights are normalized only by their actual total.
Section11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.ArithmeticA1

namespace Erdos513.ArithmeticRowsAlgebra

open ArithmeticRows
open scoped BigOperators

noncomputable section

def complexAverageAt (d : ℕ) (rows : List Row) (F : ℂ → ℂ) : ℂ :=
  (rows.map fun r => (normalizedWeight d r:ℂ)*star (sample r.direction)*F (sample r.point)).sum

def complexAverage (rows : List Row) (F : ℂ → ℂ) : ℂ :=
  complexAverageAt (total rows) rows F

theorem complexAverageAt_add (d : ℕ) (rows : List Row) (F G : ℂ → ℂ) :
    complexAverageAt d rows (fun z => F z+G z)=
      complexAverageAt d rows F+complexAverageAt d rows G := by
  induction rows with
  | nil => simp [complexAverageAt]
  | cons r rows ih => simp only [complexAverageAt,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem complexAverageAt_const_mul (d : ℕ) (rows : List Row) (c : ℂ) (F : ℂ → ℂ) :
    complexAverageAt d rows (fun z => c*F z)=c*complexAverageAt d rows F := by
  induction rows with
  | nil => simp [complexAverageAt]
  | cons r rows ih => simp only [complexAverageAt,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem complexAverageAt_zero (d : ℕ) (rows : List Row) :
    complexAverageAt d rows (fun _ => 0)=0 := by simp [complexAverageAt]

theorem complexAverageAt_finsetSum {ι : Type*} (d : ℕ) (rows : List Row)
    (s : Finset ι) (F : ι → ℂ → ℂ) :
    complexAverageAt d rows (fun z => ∑ i ∈ s,F i z)=
      ∑ i ∈ s,complexAverageAt d rows (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexAverageAt_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,complexAverageAt_add,ih]

theorem complexAverageAt_power (d g : ℕ) (rows : List Row)
    (hr : ∀ r ∈ rows,r.group=g) (n : ℤ) :
    complexAverageAt d rows (fun z => z^n)=momentAt d g n rows := by
  induction rows with
  | nil => simp [complexAverageAt,momentAt]
  | cons r rows ih =>
    have h0 := hr r (by simp)
    have h1 : ∀ r ∈ rows,r.group=g := fun s hs => hr s (by simp [hs])
    simp only [complexAverageAt,momentAt,List.map_cons,List.sum_cons,h0,ite_true]
    rw [show (rows.map fun r => (normalizedWeight d r:ℂ)*star (sample r.direction)*
        (sample r.point)^n).sum=momentAt d g n rows from ih h1]
    rfl

theorem complexAverage_re (rows : List Row) (F : ℂ → ℂ) :
    (complexAverage rows F).re=average rows (fun r => (star (sample r.direction)*F (sample r.point)).re) := by
  have hh (d : ℕ) (rs : List Row) :
      (complexAverageAt d rs F).re=
        (rs.map fun r => normalizedWeight d r*(star (sample r.direction)*F (sample r.point)).re).sum := by
    induction rs with
    | nil => simp [complexAverageAt]
    | cons r rs ih =>
      simp only [complexAverageAt,List.map_cons,List.sum_cons,Complex.add_re] at ih ⊢
      rw [ih]
      simp [mul_assoc,Complex.mul_re]
  exact hh (total rows) rows

theorem complexAverage_re_le (rows : List Row) (hr : 0<total rows) (F : ℂ → ℂ)
    {C : ℝ} (hc : ∀ z : ℂ, ‖z‖=1 → ‖F z‖ ≤ C) :
    (complexAverage rows F).re ≤ C := by
  rw [complexAverage_re]
  apply average_le rows hr _ C
  intro r hmem
  calc
    _ ≤ ‖star (sample r.direction)*F (sample r.point)‖ := Complex.re_le_norm _
    _ = ‖F (sample r.point)‖ := by simp [norm_mul]
    _ ≤ C := hc _ (norm_sample _)

def laurentPolynomial (a : ℕ → ℂ) (x : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  1+∑ n ∈ Finset.range N,a n*((z⁻¹)^(n+1)+(x:ℂ)^(n+1)*z^(n+1))

theorem pair_laurentPolynomial (rows : List Row) (hr : ∀ r ∈ rows,r.group=0)
    (a : ℕ → ℂ) (x : ℝ) (N : ℕ) :
    complexAverage rows (laurentPolynomial a x N)=moment rows 0 0+
      ∑ n ∈ Finset.range N,a n*ArithmeticA1.pair (moment rows 0) x (n+1) := by
  let d := total rows
  change complexAverageAt d rows (laurentPolynomial a x N)=_
  unfold laurentPolynomial
  rw [complexAverageAt_add,complexAverageAt_finsetSum]
  have h0 : complexAverageAt d rows (fun _ => (1:ℂ))=moment rows 0 0 := by
    simpa [moment,d] using complexAverageAt_power d 0 rows hr 0
  rw [h0]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [complexAverageAt_const_mul,complexAverageAt_add,complexAverageAt_const_mul]
  have hp : complexAverageAt d rows (fun z => z^(n+1))=moment rows 0 ((n+1:ℕ):ℤ) := by
    simpa only [zpow_natCast,moment,d] using complexAverageAt_power d 0 rows hr ((n+1:ℕ):ℤ)
  have hm : complexAverageAt d rows (fun z => (z⁻¹)^(n+1))=moment rows 0 (-((n+1:ℕ):ℤ)) := by
    simpa only [moment,d,zpow_neg,zpow_natCast,inv_pow] using
      complexAverageAt_power d 0 rows hr (-((n+1:ℕ):ℤ))
  rw [hp,hm]
  simp [ArithmeticA1.pair]

end
end Erdos513.ArithmeticRowsAlgebra
