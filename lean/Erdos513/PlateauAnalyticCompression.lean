/-
The actual bounded vector boundary function implies the seven Section6
principal-minor inequalities, via Fourier multiplication and Bessel projection.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
-/
import Erdos513.PlateauFourier
import Erdos513.PlateauGram

namespace Erdos513.PlateauAnalyticCompression

noncomputable section

open PlateauFourier PlateauGram
open scoped Matrix BigOperators

def first (r : Row) : Fin 4 → ℝ := ![0,r.a0,r.b0,r.f0]
def second (r : Row) : Fin 4 → ℝ := ![r.g,r.a1,r.b1,r.f1]

/-- Only the two negative frequencies encountered by this finite compression
are needed. Analyticity of the original vector supplies these vanishings. -/
structure Coefficients (f g : ℝ → ℂ) (r : Row) : Prop where
  first_nonnegative : ∀ k : Fin 4, coeff f (k:ℤ) = (first r k:ℂ)
  second_nonnegative : ∀ k : Fin 4, coeff g (k:ℤ) = (second r k:ℂ)
  first_neg_one : coeff f (-1) = 0
  first_neg_two : coeff f (-2) = 0
  second_neg_one : coeff g (-1) = 0
  second_neg_two : coeff g (-2) = 0

theorem compressionBound_of_boundary_cap {f g : ℝ → ℂ} {C : ℝ} {r : Row}
    (hf : Continuous f) (hg : Continuous g)
    (hcap : ∀ θ, ‖f θ‖^2+‖g θ‖^2 ≤ C^2)
    (hc : Coefficients f g r) : CompressionBound C r := by
  intro u
  have h := convolution_energy_le hf hg hcap (fun j : Fin 3 => (u j:ℂ)) 4
  have hf0 := hc.first_nonnegative 0
  have hf1 := hc.first_nonnegative 1
  have hf2 := hc.first_nonnegative 2
  have hf3 := hc.first_nonnegative 3
  have hg0 := hc.second_nonnegative 0
  have hg1 := hc.second_nonnegative 1
  have hg2 := hc.second_nonnegative 2
  have hg3 := hc.second_nonnegative 3
  norm_num [first,second] at hf0 hf1 hf2 hf3 hg0 hg1 hg2 hg3
  norm_num only [Fin.sum_univ_four,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,
    Fin.val_two,Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.cast_zero,Nat.cast_one,Int.reduceSub,
    hc.first_neg_one,hc.first_neg_two,hc.second_neg_one,hc.second_neg_two,
    hf0,hf1,hf2,hf3,hg0,hg1,hg2,hg3,zero_mul,mul_zero,add_zero,zero_add,
    ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_zero,
    zero_pow] at h
  convert h using 1
  · simp [compression,Matrix.mulVec,dotProduct,Fin.sum_univ_eight,Fin.sum_univ_three,
      Matrix.vecHead,Matrix.vecTail]
    ring
  · simp [Fin.sum_univ_three]

theorem capMatrix_posSemidef_of_boundary_cap {f g : ℝ → ℂ} {C : ℝ} {r : Row}
    (hf : Continuous f) (hg : Continuous g)
    (hcap : ∀ θ, ‖f θ‖^2+‖g θ‖^2 ≤ C^2)
    (hc : Coefficients f g r) : (capMatrix C r).PosSemidef :=
  capMatrix_posSemidef (compressionBound_of_boundary_cap hf hg hcap hc)

/-- All seven source inequalities follow from actual boundary-function data.
No positivity of a matrix or its minors is assumed. -/
theorem necessary_of_boundary_cap {f g : ℝ → ℂ} {C : ℝ} {r : Row}
    (hf : Continuous f) (hg : Continuous g)
    (hcap : ∀ θ, ‖f θ‖^2+‖g θ‖^2 ≤ C^2)
    (hc : Coefficients f g r) : Necessary C r :=
  necessary_of_compressionBound (compressionBound_of_boundary_cap hf hg hcap hc)

end
end Erdos513.PlateauAnalyticCompression
