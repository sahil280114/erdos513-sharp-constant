/-
The proved cyclic scalar tests are bounded by the exact Section8 surrogate
norms. These identifications connect the moment estimates to the norm and
quadrature interfaces; coefficient normalization is not an extra hypothesis.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsMeanCertificates
import Erdos513.CyclicTwoBounds
import Erdos513.CyclicAPMoments
import Erdos513.CyclicSparseMoments

namespace Erdos513.SurrogateCyclicCaps

open Complex SurrogateNorms SurrogateGrid
open scoped BigOperators

noncomputable section

variable {N : ℕ} [NeZero N]
variable {ι : Type*} [Fintype ι]

/-- The Euclidean scalar-test bound for arbitrary distinct cyclic residues. -/
theorem euclidean_cap (z : ι → ℂ) (r : ι → ZMod N) (hr : Function.Injective r) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*‖discretePolynomial z r j‖) ≤ euclidean z := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ZMod N => (1:ℝ))
    (fun j => ‖discretePolynomial z r j‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    discretePolynomial_energy z r hr] at h
  rw [Real.sqrt_mul (Nat.cast_nonneg N),← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg N)] at h
  have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul] at h'
  simpa only [euclidean,Finset.mul_sum] using h'

theorem two_fifth_cap (r0 r1 : ZMod N) (hr : 3 ≤ addOrderOf (r1-r0)) (z : Fin 2 → ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖z 0*ZMod.stdAddChar (r0*j)+z 1*ZMod.stdAddChar (r1*j)‖) ≤
        complexSurrogate completeKernel (1/5) z := by
  have h := CyclicTwoBounds.cyclic_two_residue_fifth_bound r0 r1 hr (z 0) (z 1)
  rw [completeGraph_two_formula]
  simp only [euclidean,Fin.sum_univ_two] at ⊢
  simp only [Complex.normSq_eq_norm_sq] at h
  convert h using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

theorem two_quarter_cap (r0 r1 : ZMod N) (hr : 4 ≤ addOrderOf (r1-r0)) (z : Fin 2 → ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖z 0*ZMod.stdAddChar (r0*j)+z 1*ZMod.stdAddChar (r1*j)‖) ≤
        complexSurrogate completeKernel (1/4) z := by
  have h := CyclicTwoBounds.cyclic_two_residue_quarter_bound r0 r1 hr (z 0) (z 1)
  rw [completeGraph_two_formula]
  simp only [euclidean,Fin.sum_univ_two] at ⊢
  simp only [Complex.normSq_eq_norm_sq] at h
  convert h using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

theorem two_extra_cap (r0 r1 : ZMod N) (hr : 6 ≤ addOrderOf (r1-r0)) (z : Fin 2 → ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖z 0*ZMod.stdAddChar (r0*j)+z 1*ZMod.stdAddChar (r1*j)‖) ≤ complexExtra z := by
  rw [complexExtra_formula]
  simpa only [Complex.normSq_eq_norm_sq] using
    CyclicMoments.cyclic_two_residue_extra_bound r0 r1 hr (z 0) (z 1)

/-- Coordinate zero is the AP middle; the endpoint coordinates are one and two. -/
theorem ap_cap (s r : ZMod N) (hr : 7 ≤ addOrderOf r) (z : Fin 3 → ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖z 1*ZMod.stdAddChar (s*j)+z 0*ZMod.stdAddChar ((s+r)*j)+
        z 2*ZMod.stdAddChar ((s+2 • r)*j)‖) ≤ complexAP z := by
  have h := CyclicAPMoments.cyclic_translated_ap_residue_bound s r hr (z 1) (z 0) (z 2)
  rw [complexAP_formula]
  simpa only [Complex.normSq_eq_norm_sq,add_comm (‖z 1‖^2) (‖z 0‖^2)] using h

theorem sparse_all_pairs_cap (r : ZMod N) (hr : 10 ≤ addOrderOf r) (z : Fin 3 → ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖z 0+z 1*ZMod.stdAddChar (r*j)+z 2*ZMod.stdAddChar ((3 • r)*j)‖) ≤
        complexSurrogate completeKernel (21/125) z := by
  have h := CyclicSparseMoments.cyclic_sparse_residue_bound r hr (z 0) (z 1) (z 2)
  rw [completeGraph_three_formula]
  simpa [Complex.normSq_eq_norm_sq,euclidean,Fin.sum_univ_succ,add_assoc] using h

/-- The corrected same-sign residue branch uses the very same all-pairs norm. -/
theorem corrected_all_pairs_cap (u v : ZMod N) (hrel : u+2 • v=0)
    (hr : 10 ≤ max (addOrderOf u) (addOrderOf v)) (z : Fin 3 → ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖z 0+z 1*ZMod.stdAddChar (u*j)+z 2*ZMod.stdAddChar (v*j)‖) ≤
        complexSurrogate completeKernel (21/125) z := by
  have h := CyclicSparseMoments.corrected_same_sign_residue_bound u v hrel hr (z 0) (z 1) (z 2)
  rw [completeGraph_three_formula]
  simpa [Complex.normSq_eq_norm_sq,euclidean,Fin.sum_univ_succ,add_assoc] using h

end
end Erdos513.SurrogateCyclicCaps
