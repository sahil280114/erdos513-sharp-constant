/- Actual separated root-of-unity fibers for the Section 7 mixed test.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedCyclicSynthesis
import Erdos513.MixedGapResidues
import Erdos513.MixedTest
import Erdos513.PlateauGauges

namespace Erdos513.MixedSeparatedFiber

open Complex MixedCyclicSynthesis MixedGapResidues MixedTest
open scoped Real BigOperators
noncomputable section

variable {D : ℕ} [NeZero D]

def central (z : ℂ) : ℂ := star z/3+1+z+z^2/3

def fiberFrequencies (P D R : ℕ) : Fin 5 → ZMod D := Fin.cons 0 (residues P D R)

def fiberCoefficients (P D R : ℕ) (x y : ℝ) (A B C : ℂ) (θ : ℝ) : Fin 5 → ℂ :=
  ![central (A*Fejer.character (D:ℤ) θ),
    -(x:ℂ)*B*Fejer.character (P:ℤ) θ/3,
    (x:ℂ)*star B*Fejer.character (-(P:ℤ)) θ/3,
    (y:ℂ)*A*C*Fejer.character ((D:ℤ)+(R:ℤ)) θ/3,
    -(y:ℂ)*A*star C*Fejer.character ((D:ℤ)-(R:ℤ)) θ/3]

def fiberShift (j : ZMod D) : ℝ := 2*π*(j.val:ℝ)/D

theorem character_shift (k : ℤ) (θ : ℝ) (j : ZMod D) :
    Fejer.character k (θ+fiberShift j)=
      Fejer.character k θ*ZMod.stdAddChar ((k:ZMod D)*j) := by
  have he : (k:ZMod D)*j=((k*(j.val:ℤ):ℤ):ZMod D) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [he,ZMod.stdAddChar_coe]
  unfold Fejer.character fiberShift
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem character_double (k : ℤ) (θ : ℝ) :
    Fejer.character (2*k) θ=(Fejer.character k θ)^2 := by
  rw [two_mul,Fejer.character_add,pow_two]

theorem fiber_identity (P R : ℕ) (x y : ℝ) (A B C : ℂ) (θ : ℝ) (j : ZMod D) :
    test P D R x y A B C (θ+fiberShift j)=
      synthesis (fiberFrequencies P D R) (fiberCoefficients P D R x y A B C θ) j := by
  simp only [test,MixedFourier.polynomial,frequencies,weights,Fin.sum_univ_succ,
    synthesis,fiberFrequencies,fiberCoefficients,residues]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
    Fin.sum_univ_zero,add_zero,Fin.reduceFinMk,Fin.cons_zero,Fin.cons_succ]
  simp only [character_shift,Int.cast_neg,Int.cast_zero,Int.cast_natCast,Int.cast_mul,
    Int.cast_add,Int.cast_sub,ZMod.natCast_self,mul_zero,zero_mul,neg_zero,zero_add,
    zero_sub,AddChar.map_zero_eq_one,Fejer.character_zero,mul_one,
    central,star_mul,MixedFourier.star_character,character_double]
  ring

theorem fiber_energy (P R : ℕ) (x y : ℝ) (A B C : ℂ) (θ : ℝ)
    (hA : ‖A‖=1) (hB : ‖B‖=1) (hC : ‖C‖=1) :
    (∑ i, ‖fiberCoefficients P D R x y A B C θ i‖^2)=
      ‖central (A*Fejer.character (D:ℤ) θ)‖^2+2*(x^2+y^2)/9 := by
  simp only [fiberCoefficients,Fin.sum_univ_succ]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
    Fin.sum_univ_zero,add_zero,Fin.reduceFinMk]
  simp only [norm_div,norm_mul,norm_neg,norm_star,Fejer.norm_character,hA,hB,hC,
    Complex.norm_real,Real.norm_eq_abs,mul_one,norm_ofNat,div_pow,sq_abs]
  ring

/-- The four separated nonzero residues give the stated scalar square-root
majorant on every actual root-of-unity fiber. -/
theorem fiber_mean_le (P R : ℕ) (x y : ℝ) (A B C : ℂ) (θ : ℝ)
    (hsep : Separated P D R) (hA : ‖A‖=1) (hB : ‖B‖=1) (hC : ‖C‖=1) :
    MixedCyclicSynthesis.meanAbs (fun j : ZMod D => test P D R x y A B C (θ+fiberShift j))≤
      Real.sqrt (‖central (A*Fejer.character (D:ℤ) θ)‖^2+2*(x^2+y^2)/9) := by
  simp only [fiber_identity]
  have hi : Function.Injective (fiberFrequencies P D R) := cons_injective _ hsep.2 hsep.1
  have h := meanAbs_synthesis_le (fiberFrequencies P D R) hi (fiberCoefficients P D R x y A B C θ)
  rwa [fiber_energy P R x y A B C θ hA hB hC] at h

end
end Erdos513.MixedSeparatedFiber
