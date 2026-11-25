/-
The exact Cesaro identity for the positive kernels of FejerBasic, and its
consequence for convergent bilateral Fourier series. Prepared with AI assistance
for the Section11 limiting-profile step of Hexagon2611.00583v1.
-/
import Erdos513.FejerBasic

namespace Erdos513.Fejer

open Filter
open scoped Topology

noncomputable section

def symmetricPartial (h : ℤ → ℂ) (N : ℕ) : ℂ :=
  h 0+∑ j ∈ Finset.range N, (h ((j:ℤ)+1)+h (-(j:ℤ)-1))

def doubleSum (h : ℤ → ℂ) (N : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, h ((i:ℤ)-j)

theorem sum_positive_reverse (h : ℤ → ℂ) (N : ℕ) :
    (∑ i ∈ Finset.range N, h ((N:ℤ)-i))=
      ∑ i ∈ Finset.range N, h ((i:ℤ)+1) := by
  rw [← Finset.sum_range_reflect (fun i : ℕ => h ((i:ℤ)+1)) N]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have hi' := Finset.mem_range.mp hi
  omega

theorem sum_negative_reverse (h : ℤ → ℂ) (N : ℕ) :
    (∑ i ∈ Finset.range N, h ((i:ℤ)-N))=
      ∑ i ∈ Finset.range N, h (-(i:ℤ)-1) := by
  rw [← Finset.sum_range_reflect (fun i : ℕ => h (-(i:ℤ)-1)) N]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have hi' := Finset.mem_range.mp hi
  omega

theorem doubleSum_succ (h : ℤ → ℂ) (N : ℕ) :
    doubleSum h (N+1)=doubleSum h N+symmetricPartial h N := by
  simp only [doubleSum,Finset.sum_range_succ,Finset.sum_add_distrib]
  rw [sum_positive_reverse,sum_negative_reverse]
  simp only [symmetricPartial,Finset.sum_add_distrib,sub_self]
  ring

/-- Exact algebraic identity; repeated frequencies are counted with their
proper triangular multiplicity by the original double sum. -/
theorem doubleSum_eq_sum_partial (h : ℤ → ℂ) (N : ℕ) :
    doubleSum h N=∑ j ∈ Finset.range N, symmetricPartial h j := by
  induction N with
  | zero => simp [doubleSum]
  | succ N ih => rw [doubleSum_succ,Finset.sum_range_succ,ih]

def mean (a : ℤ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  (N:ℂ)⁻¹*doubleSum (fun k => a k*character k x) N

/-- Convergence follows from actual convergence of the paired bilateral
series, using the proved finite identity and the Cesaro limit theorem. -/
theorem tendsto_mean_of_hasSum {a : ℤ → ℂ} {x : ℝ} {L : ℂ}
    (h : HasSum (fun j : ℕ => a ((j:ℤ)+1)*character ((j:ℤ)+1) x+
      a (-(j:ℤ)-1)*character (-(j:ℤ)-1) x) L) :
    Tendsto (fun N => mean a N x) atTop (𝓝 (a 0+L)) := by
  have ht : Tendsto (symmetricPartial (fun k => a k*character k x)) atTop
      (𝓝 (a 0+L)) := by
    unfold symmetricPartial
    simpa only [character_zero,mul_one] using
      (show Tendsto (fun _ : ℕ => a 0) atTop (𝓝 (a 0)) from tendsto_const_nhds).add
        h.tendsto_sum_nat
  convert ht.cesaro_smul using 1
  ext N
  simp only [mean,doubleSum_eq_sum_partial,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast]

end
end Erdos513.Fejer
