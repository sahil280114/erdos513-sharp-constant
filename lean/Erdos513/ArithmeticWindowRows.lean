/- Exact grouped-row algebra for the deeper arithmetic windows.
Section 11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticWindow
import Erdos513.ArithmeticGroupedRows

namespace Erdos513.ArithmeticWindowRows
open ArithmeticRows ArithmeticGroupedRows ArithmeticWindow
open ArithmeticWindow.Window
open CurvatureProfiles CurvatureSymmetric CurvatureProductSectors CurvatureSymmetricSeries
open scoped BigOperators
noncomputable section

def basis (p : Window) (x : ℝ) (n g : ℕ) (z : ℂ) : ℂ :=
  ∑ j∈Finset.range p.groups,
    ((p.negativeScale j n:ℂ)*(if g=j then z^(-(n:ℤ)) else 0)+
      (x^n:ℂ)*((p.positiveScale j n:ℂ)*(if g=j then z^(n:ℤ) else 0)))
def constant (p : Window) (g : ℕ) : ℂ :=
  ∑ j∈Finset.range p.groups,(p.radius^Theta.triangular (groupDepth j):ℂ)*(if g=j then 1 else 0)
def polynomial (p : Window) (a : ℕ → ℂ) (x : ℝ) (g : ℕ) (z : ℂ) : ℂ :=
  constant p g+∑ n∈Finset.range p.length,a n*basis p x (n+1) g z
def actualCoefficients (p : Window) (w : Curvatures) (k : ℤ) (ξ : ℂ) (n : ℕ) : ℂ :=
  normalizedOutward w k (p.radius:ℝ) n*ξ^(n+1)

@[simp] theorem actualCoefficients_zero (p : Window) (w : Curvatures) (k : ℤ) (ξ : ℂ) :
    actualCoefficients p w k ξ 0=ξ := by
  simp [actualCoefficients,normalizedOutward,scale,outwardMean_zero]

theorem average_basis (p : Window) (rows : List Row) (x : ℝ) (n : ℕ) :
    ArithmeticGroupedRows.average rows (basis p x n)=factor p (moment rows) x n := by
  unfold ArithmeticGroupedRows.average basis factor
  rw [averageAt_finsetSum]
  apply Finset.sum_congr rfl
  intro g hg
  simp only [averageAt_add,averageAt_const_mul,averageAt_power,moment]

theorem average_constant (p : Window) (rows : List Row) :
    ArithmeticGroupedRows.average rows (fun g _ => constant p g)=mean p (moment rows) := by
  unfold ArithmeticGroupedRows.average constant mean
  rw [averageAt_finsetSum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [averageAt_const_mul]
  congr 1
  simpa only [zpow_zero,moment] using averageAt_power (total rows) g rows 0

theorem average_polynomial (p : Window) (rows : List Row) (a : ℕ → ℂ) (x : ℝ) :
    ArithmeticGroupedRows.average rows (polynomial p a x)=
      mean p (moment rows)+∑ n∈Finset.range p.length,a n*factor p (moment rows) x (n+1) := by
  unfold polynomial ArithmeticGroupedRows.average
  rw [averageAt_add,averageAt_finsetSum]
  rw [show averageAt (total rows) rows (fun g _ => constant p g)=
    mean p (moment rows) from average_constant p rows]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [averageAt_const_mul]
  exact congrArg (a n*·) (average_basis p rows x (n+1))

theorem average_polynomial_split (p : Window) (rows : List Row) (w : Curvatures)
    (k : ℤ) (x : ℝ) (ξ : ℂ) :
    ArithmeticGroupedRows.average rows (polynomial p (actualCoefficients p w k ξ) x)=
      (mean p (moment rows)+ξ*factor p (moment rows) x 1)+
        ∑ i∈Finset.range (p.length-1),
          actualCoefficients p w k ξ (i+1)*factor p (moment rows) x (i+2) := by
  rw [average_polynomial,show p.length=(p.length-1)+1 by simp [length],Finset.sum_range_succ']
  simp only [actualCoefficients_zero,zero_add,Nat.add_assoc,Nat.reduceAdd,Nat.add_sub_cancel]
  ring

theorem constant_eq (p : Window) (g : ℕ) (hg : g<p.groups) :
    constant p g=(p.radius:ℂ)^Theta.triangular (groupDepth g) := by
  rw [constant,Finset.sum_eq_single g]
  · simp
  · intro j hj hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hg)).elim

theorem basis_eq (p : Window) (x : ℝ) (n g : ℕ) (z : ℂ) (hg : g<p.groups) :
    basis p x n g z=(p.negativeScale g n:ℂ)*z^(-(n:ℤ))+
      (x^n:ℂ)*((p.positiveScale g n:ℂ)*z^(n:ℤ)) := by
  rw [basis,Finset.sum_eq_single g]
  · simp
  · intro j hj hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hg)).elim

theorem finite_term (p : Window) (w : Curvatures) (k : ℤ) (x : ℝ) (ξ z : ℂ)
    (hR : (p.radius:ℂ)≠0) (hz : z≠0) (n g : ℕ) (hg : g<p.groups) :
    actualCoefficients p w k ξ n*basis p x (n+1) g z=
      (p.radius:ℂ)^Theta.triangular (groupDepth g)*
        term w k x ξ ((p.radius:ℂ)^groupDepth g*z) n := by
  rw [basis_eq p x (n+1) g z hg]
  simp only [actualCoefficients,normalizedOutward,scale,negativeScale,positiveScale,
    Nat.add_sub_cancel,term]
  simp only [zpow_neg,zpow_natCast]
  push_cast
  simp only [pow_add,pow_mul,mul_pow,inv_pow,mul_inv_rev]
  field_simp
  <;> ring

theorem polynomial_eq_truncation (p : Window) (w : Curvatures) (k : ℤ)
    (x : ℝ) (ξ z : ℂ) (hR : (p.radius:ℂ)≠0) (hz : z≠0) (g : ℕ) (hg : g<p.groups) :
    polynomial p (actualCoefficients p w k ξ) x g z=
      (p.radius:ℂ)^Theta.triangular (groupDepth g)*
        truncation w k x ξ ((p.radius:ℂ)^groupDepth g*z) p.length := by
  rw [polynomial,truncation,mul_add,mul_one,Finset.mul_sum,constant_eq p g hg]
  congr 1
  exact Finset.sum_congr rfl (fun n hn => finite_term p w k x ξ z hR hz n g hg)

end
end Erdos513.ArithmeticWindowRows
