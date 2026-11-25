/- The genuine arithmetic-residue mixed test as a two-circle polynomial.
Section 7, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedSeparatedFiber

namespace Erdos513.MixedArithmeticPolynomial
open Complex MixedTest MixedSeparatedFiber
open scoped BigOperators
noncomputable section

def polynomial (x : ℝ) (γ z w : ℂ) : ℂ :=
  central z+(x:ℂ)*(star w-w)/3+(γ*z^3*star w-star γ*star z*w)/3
def phase (y : ℝ) (A B C : ℂ) : ℂ := (y:ℂ)*B*C*(star A)^2

theorem norm_phase (y : ℝ) (A B C : ℂ) (hy : 0≤y)
    (hA : ‖A‖=1) (hB : ‖B‖=1) (hC : ‖C‖=1) : ‖phase y A B C‖=y := by
  simp [phase,norm_mul,norm_pow,norm_star,hA,hB,hC,abs_of_nonneg hy]

theorem character_three (D : ℤ) (θ : ℝ) :
    Fejer.character (3*D) θ=Fejer.character D θ^3 := by
  rw [show 3*D=D+D+D by ring,Fejer.character_add,Fejer.character_add]
  ring

theorem test_identity (P D R : ℕ) (h : P+R=2*D)
    (x y : ℝ) (A B C : ℂ) (hA : ‖A‖=1) (hB : ‖B‖=1) (θ : ℝ) :
    test P D R x y A B C θ=
      polynomial x (phase y A B C) (A*Fejer.character (D:ℤ) θ) (B*Fejer.character (P:ℤ) θ) := by
  have he : (D:ℤ)+R=3*(D:ℤ)-(P:ℤ) := by omega
  have hf : (D:ℤ)-R=(P:ℤ)-(D:ℤ) := by omega
  have hd : Fejer.character ((D:ℤ)+(R:ℤ)) θ=
      Fejer.character (D:ℤ) θ^3*star (Fejer.character (P:ℤ) θ) := by
    rw [he,sub_eq_add_neg,Fejer.character_add,character_three,←MixedFourier.star_character]
  have hr : Fejer.character ((D:ℤ)-(R:ℤ)) θ=
      Fejer.character (P:ℤ) θ*star (Fejer.character (D:ℤ) θ) := by
    rw [hf,sub_eq_add_neg,Fejer.character_add,←MixedFourier.star_character]
  have hAn : A≠0 := norm_ne_zero_iff.mp (by rw [hA]; norm_num)
  have hBn : B≠0 := norm_ne_zero_iff.mp (by rw [hB]; norm_num)
  have hAs : star A=A⁻¹ := (Complex.inv_eq_conj hA).symm
  have hBs : star B=B⁻¹ := (Complex.inv_eq_conj hB).symm
  simp only [test,MixedFourier.polynomial,frequencies,weights,Fin.sum_univ_succ]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
    Fin.sum_univ_zero,add_zero,Fin.reduceFinMk]
  rw [hd,hr,character_double,←MixedFourier.star_character,←MixedFourier.star_character]
  simp only [polynomial,central,phase,Fejer.character_zero,mul_one,star_mul,
    star_pow,star_star,Complex.star_def,Complex.conj_ofReal]
  change _ = _
  simp only [←Complex.star_def,hAs,hBs,star_inv₀,inv_inv]
  field_simp
  ring

theorem polynomial_conjugate (x : ℝ) (γ z w : ℂ) :
    polynomial x (star γ) (star z) (star w)=star (polynomial x γ z w) := by
  simp only [polynomial,central,star_add,star_sub,star_mul,star_div₀,star_pow,
    star_star,star_ofNat,star_one,Complex.star_def,Complex.conj_ofReal]
  ring

end
end Erdos513.MixedArithmeticPolynomial
