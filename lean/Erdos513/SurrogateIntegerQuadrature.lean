/- Integer Fourier samples connected to the true Section 8 angular means.
The coefficient and root scales are explicit, including their product scale.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateComputedSamples
import Erdos513.SurrogateNormsRationalGrid

namespace Erdos513.SurrogateIntegerQuadrature
open Complex SurrogateNorms SurrogateSamples SurrogateCoefficientMean
open Certificates.IntervalKernel
open scoped BigOperators

def point (E : ℕ) (z : GI) : QPoint := ((z.re:ℚ)/(2:ℚ)^E,(z.im:ℚ)/(2:ℚ)^E)

theorem point_value (E : ℕ) (z : GI) : pointValue (point E z)=z.toC/(2:ℂ)^E := by
  rw [show (2:ℂ)^E=(((2:ℝ)^E:ℝ):ℂ) by push_cast; rfl]
  apply Complex.ext <;>
    simp only [point,pointValue,GI.toC,Complex.div_ofReal_re,Complex.div_ofReal_im,
      Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]

variable {ι : Type*} [Fintype ι] {M J : ℕ} [NeZero J]

def sample (p : ι → Fin M → GI) (roots : ZMod J → GI) (j : ZMod J) (i : ι) : GI :=
  ⟨∑ n,((p i n).mul (roots ((n:ZMod J)*j))).re,
    ∑ n,((p i n).mul (roots ((n:ZMod J)*j))).im⟩

theorem sample_value (p : ι → Fin M → GI) (roots : ZMod J → GI) (j : ZMod J) (i : ι) :
    (sample p roots j i).toC=∑ n,(p i n).toC*(roots ((n:ZMod J)*j)).toC := by
  simp only [←GI.toC_mul]
  apply Complex.ext <;> simp [sample,GI.toC]

theorem rational_sample_value (E : ℕ) (p : ι → Fin M → GI) (roots : ZMod J → GI)
    (j : ZMod J) (i : ι) :
    pointValue (sampleFromRoots (fun i n => point E (p i n)) (fun j => point E (roots j)) j i)=
      (sample p roots j i).toC/(2:ℂ)^(2*E) := by
  simp only [sampleFromRoots,pointValue_sum,pointValue_mul,point_value,sample_value,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  rw [show 2*E=E+E by omega,pow_add]
  ring

theorem complex_div (F : MagnitudeNorm ι) (z : ι → ℂ) {s : ℝ} (hs : 0<s) :
    F.complex (fun i => z i/(s:ℂ))=F.complex z/s := by
  have he : (fun i => z i/(s:ℂ))=(s:ℂ)⁻¹ • z := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he,F.complex_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  ring

def upper (E : ℕ) (p : ι → Fin M → GI) (roots : ZMod J → GI)
    (bound : (ι → GI) → ℤ) (rootError R : ℚ) : ℚ :=
  meanBoundFromRoots (fun i n => point E (p i n)) (fun _ => rootError)
    (fun j => (bound (sample p roots j):ℚ)/(2:ℚ)^(2*E)) R

def sampleSum (p : ι → Fin M → GI) (roots : ZMod J → GI) (bound : (ι → GI) → ℤ) : ℤ :=
  ∑ j,bound (sample p roots j)

def fastUpper (E : ℕ) (p : ι → Fin M → GI) (total : ℤ) (rootError R : ℚ) : ℚ :=
  (total:ℚ)/((J:ℚ)*(2:ℚ)^(2*E))+
    (∑ i,∑ n,pointL1 (point E (p i n)))*rootError+((44/7:ℚ)/(J:ℚ))^2*R/12

theorem upper_eq_fast (E : ℕ) (p : ι → Fin M → GI) (roots : ZMod J → GI)
    (bound : (ι → GI) → ℤ) (rootError R : ℚ) :
    upper E p roots bound rootError R=
      fastUpper (J:=J) E p (sampleSum p roots bound) rootError R := by
  have hJ : (J:ℚ)≠0 := by exact_mod_cast NeZero.ne J
  simp only [upper,meanBoundFromRoots,sampleErrorFromRoots,fastUpper,sampleSum,
    Int.cast_sum,←Finset.sum_mul,Finset.sum_add_distrib,←Finset.sum_div,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  field_simp

theorem upper_le_fast {E : ℕ} {p : ι → Fin M → GI} {roots : ZMod J → GI}
    {bound : (ι → GI) → ℤ} {total : ℤ} (h : sampleSum p roots bound≤total)
    (rootError R : ℚ) : upper E p roots bound rootError R≤fastUpper (J:=J) E p total rootError R := by
  rw [upper_eq_fast]
  unfold fastUpper
  gcongr

/-- Any sound integer sample bound gives a genuine angular integral bound,
with the existing Taylor, root, and curvature allowances all retained. -/
theorem mean_le_upper (F : MagnitudeNorm ι) (E degree : ℕ)
    (p : ι → Fin M → GI) (roots : ZMod J → GI) (bound : (ι → GI) → ℤ)
    (hbound : ∀ z,F.complex (fun i => (z i).toC)≤(bound z:ℝ))
    (hM : M<J) (hphase : gridPhaseCheck degree J=true)
    (hroots : ∀ j,gridRoot E degree j=point E (roots j))
    (rootError R : ℚ) (herrors : ∀ j : ZMod J,gridRootError E degree j≤rootError)
    (shift : ι → ℤ) (hR : 0≤R)
    (hmoment : rationalMoment (fun i n => point E (p i n)) shift≤R^2) :
    value F (coefficientVector (fun i n => point E (p i n)))≤
      (upper E p roots bound rootError R:ℝ) := by
  apply rational_mean_bound_from_roots F (fun i n => point E (p i n)) E degree hM hphase
    (fun j => point E (roots j)) (fun _ => rootError)
    (fun j => (bound (sample p roots j):ℚ)/(2:ℚ)^(2*E)) shift R hroots herrors
  · intro j
    simp only [rational_sample_value,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
    have he : (fun i => (sample p roots j i).toC/(2:ℂ)^(2*E))=
        fun i => (sample p roots j i).toC/(((2:ℝ)^(2*E):ℝ):ℂ) := by push_cast; rfl
    rw [he,complex_div F _ (by positivity)]
    exact div_le_div_of_nonneg_right (hbound _) (by positivity)
  · exact hR
  · exact hmoment

end Erdos513.SurrogateIntegerQuadrature
