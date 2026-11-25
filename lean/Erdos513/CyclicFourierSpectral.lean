/-
Actual cyclic characters and the polynomial spectral symbols in Section 12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicFourierQuadratic
import Erdos513.SpectralPolynomials

namespace Erdos513.CyclicFourier

open Complex
open scoped BigOperators

variable {N : ℕ} [NeZero N]

noncomputable def frequencyAngle (ω : ZMod N) : ℝ := 2*Real.pi*((ω.val:ℝ)/(N:ℝ))

theorem character_eq_phase (ω : ZMod N) :
    ZMod.stdAddChar ω = Complex.exp ((frequencyAngle ω:ℂ)*Complex.I) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp]
  rfl

theorem character_re_eq_cos (ω : ZMod N) :
    (ZMod.stdAddChar ω).re = Real.cos (frequencyAngle ω) := by
  rw [character_eq_phase,Complex.exp_ofReal_mul_I_re]

theorem character_im_eq_sin (ω : ZMod N) :
    (ZMod.stdAddChar ω).im = Real.sin (frequencyAngle ω) := by
  rw [character_eq_phase,Complex.exp_ofReal_mul_I_im]

theorem frequencyCoordinate_mem (ω : ZMod N) :
    (ZMod.stdAddChar ω).re ∈ Set.Icc (-1:ℝ) 1 := by
  rw [character_re_eq_cos]
  exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

theorem character_nat_mul (n : ℕ) (ω : ZMod N) :
    ZMod.stdAddChar ((n:ZMod N)*ω) =
      Complex.exp ((((n:ℝ)*frequencyAngle ω:ℝ):ℂ)*Complex.I) := by
  rw [← nsmul_eq_mul,AddChar.map_nsmul_eq_pow,character_eq_phase,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem character_neg_succ_mul (n : ℕ) (ω : ZMod N) :
    ZMod.stdAddChar ((-1-(n:ZMod N))*ω) =
      Complex.exp (((-((n:ℝ)+1)*frequencyAngle ω:ℝ):ℂ)*Complex.I) := by
  have he : (-1-(n:ZMod N))*ω = -(((n+1:ℕ):ZMod N)*ω) := by push_cast; ring
  rw [he,AddChar.map_neg_eq_conj,character_nat_mul,← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem chebyshev_character (n : ℕ) (ω : ZMod N) :
    SpectralPolynomials.chebyshev n (ZMod.stdAddChar ω).re =
      (ZMod.stdAddChar ((n:ZMod N)*ω)).re := by
  rw [character_re_eq_cos,SpectralPolynomials.chebyshev_cos,
    character_nat_mul,Complex.exp_ofReal_mul_I_re]

/-- Exact phase factorization, before the half-angle polynomial substitution. -/
theorem phase_pair_factor (n : ℕ) (x θ : ℝ) :
    Complex.exp ((((x+(n:ℝ)*θ):ℝ):ℂ)*Complex.I)+
        Complex.exp ((((-x-((n:ℝ)+1)*θ):ℝ):ℂ)*Complex.I) =
      Complex.exp (((-θ/2:ℝ):ℂ)*Complex.I)*
        ((2*Real.cos (x+((n:ℝ)+1/2)*θ):ℝ):ℂ) := by
  rw [ofReal_mul,ofReal_ofNat,Complex.ofReal_cos,Complex.two_cos,mul_add,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- The positive shift `r` and negative shift `-1-r` have precisely the
half-angle factor and the polynomial cosine/sine symbols used in the paper.
No division by a half-angle sine or cosine is used. -/
theorem paired_shift_symbol (r : ℕ) (ω : ZMod N) (x : ℝ) :
    Complex.exp ((x:ℂ)*Complex.I)*ZMod.stdAddChar ((r:ZMod N)*ω)+
        Complex.exp (((-x:ℝ):ℂ)*Complex.I)*ZMod.stdAddChar ((-1-(r:ZMod N))*ω) =
      Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        ((2*Real.cos (frequencyAngle ω/2)*Real.cos x*
          SpectralPolynomials.frequencyCos r (ZMod.stdAddChar ω).re-
          2*Real.sin (frequencyAngle ω/2)*Real.sin x*
          SpectralPolynomials.frequencySin r (ZMod.stdAddChar ω).re:ℝ):ℂ) := by
  rw [character_nat_mul,character_neg_succ_mul,← Complex.exp_add,← Complex.exp_add]
  have he1 : (x:ℂ)*Complex.I+
      (((r:ℝ)*frequencyAngle ω:ℝ):ℂ)*Complex.I =
      (((x+(r:ℝ)*frequencyAngle ω:ℝ):ℂ))*Complex.I := by push_cast; ring
  have he2 : (((-x:ℝ):ℂ))*Complex.I+
      (((-((r:ℝ)+1)*frequencyAngle ω:ℝ):ℂ))*Complex.I =
      (((-x-((r:ℝ)+1)*frequencyAngle ω:ℝ):ℂ))*Complex.I := by push_cast; ring
  rw [he1,he2,phase_pair_factor,character_re_eq_cos]
  congr 1
  rw [Real.cos_add,← SpectralPolynomials.frequencyCos_half_angle,
    ← SpectralPolynomials.frequencySin_half_angle]
  push_cast
  ring

/-- Summing the actual paired shifts with their multiplicities gives the
named `P_n` and `S_n` frequency polynomials. Repeated cyclic shifts are valid. -/
theorem weighted_paired_shift_symbol (n : ℕ) (ω : ZMod N) (x : ℝ) :
    (∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*
      (Complex.exp ((x:ℂ)*Complex.I)*ZMod.stdAddChar ((r:ZMod N)*ω)+
        Complex.exp (((-x:ℝ):ℂ)*Complex.I)*ZMod.stdAddChar ((-1-(r:ZMod N))*ω))) =
      Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        ((2*Real.cos (frequencyAngle ω/2)*Real.cos x*
          SpectralPolynomials.pCoeff n (ZMod.stdAddChar ω).re-
          2*Real.sin (frequencyAngle ω/2)*Real.sin x*
          SpectralPolynomials.sCoeff n (ZMod.stdAddChar ω).re:ℝ):ℂ) := by
  simp_rw [paired_shift_symbol]
  simp only [SpectralPolynomials.pCoeff,SpectralPolynomials.sCoeff]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  push_cast
  ring

end Erdos513.CyclicFourier
