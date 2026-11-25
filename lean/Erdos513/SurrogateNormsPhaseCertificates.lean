/-
Directed complex phases at rational turns, using the existing exact Taylor
enclosure kernel and mathlib's proved 20-digit bounds for pi. The Taylor
degree and scale are certificate inputs; no trigonometric oracle is assumed.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsRationalSamples
import Erdos513.Certificates.IntervalEnclSound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Erdos513.SurrogateSamples

open Complex Erdos513.Certificates.IntervalKernel
open scoped Real

noncomputable section

theorem norm_phase_sub_le (x y : ℝ) :
    ‖exp ((x:ℂ)*I)-exp ((y:ℂ)*I)‖ ≤ |x-y| := by
  have he : exp ((x:ℂ)*I)-exp ((y:ℂ)*I)=
      exp ((y:ℂ)*I)*(exp (((x-y:ℝ):ℂ)*I)-1) := by
    rw [mul_sub,← exp_add,mul_one]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,norm_exp_ofReal_mul_I,one_mul]
  simpa only [mul_comm (I:ℂ),Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y))

def piApprox : ℚ := 314159265358979323846/100000000000000000000
def piError : ℚ := 1/100000000000000000000

theorem piApprox_error : |π-(piApprox:ℝ)| ≤ (piError:ℝ) := by
  have hl := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  norm_num only [piApprox,piError,Rat.cast_div,Rat.cast_ofNat] at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def enclosurePoint (E : ℕ) (e : CE) : QPoint :=
  ((e.c.re:ℚ)/(2:ℚ)^E,(e.c.im:ℚ)/(2:ℚ)^E)

theorem enclosurePoint_error {E : ℕ} {e : CE} {z : ℂ} (he : e.Encl E z) :
    ‖z-pointValue (enclosurePoint E e)‖ ≤ 2*(e.r:ℝ)/(2:ℝ)^E := by
  have h := Complex.norm_le_abs_re_add_abs_im (z-pointValue (enclosurePoint E e))
  simp only [sub_re,sub_im,pointValue,enclosurePoint,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_pow,Rat.cast_ofNat] at h
  simp only [pointValue,enclosurePoint,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_pow,Rat.cast_ofNat]
  calc
    _ ≤ |z.re-(e.c.re:ℝ)/(2:ℝ)^E|+|z.im-(e.c.im:ℝ)/(2:ℝ)^E| := h
    _ ≤ (e.r:ℝ)/(2:ℝ)^E+(e.r:ℝ)/(2:ℝ)^E := add_le_add he.1 he.2
    _ = _ := by ring

def phaseEnclosure (E n : ℕ) (t : ℚ) : CE :=
  cisTaylor E (piApprox*t).num (piApprox*t).den n

def phasePoint (E n : ℕ) (t : ℚ) : QPoint := enclosurePoint E (phaseEnclosure E n t)

def phaseError (E n : ℕ) (t : ℚ) : ℚ :=
  2*((phaseEnclosure E n t).r:ℚ)/(2:ℚ)^E+piError*|t|

/-- Every accepted Taylor phase encloses the genuine exp(i pi t), including
the error in pi itself. The bound is a computable exact rational number. -/
theorem phasePoint_error (E n : ℕ) (t : ℚ) (hn : 1 ≤ n)
    (ht : 2*|(piApprox*t).num| ≤ ((n+1:ℕ):ℤ)*(piApprox*t).den) :
    ‖exp (((π*(t:ℝ)):ℝ)*I)-pointValue (phasePoint E n t)‖ ≤ (phaseError E n t:ℝ) := by
  have he := cisTaylor_encl E (piApprox*t).num (piApprox*t).den n
    (Rat.den_pos _) hn ht
  have hrat : ((piApprox*t).num:ℝ)/((piApprox*t).den:ℝ)=((piApprox*t:ℚ):ℝ) := by
    exact (Rat.cast_def _).symm
  rw [hrat] at he
  have hTaylor := enclosurePoint_error he
  have hpi := norm_phase_sub_le (π*(t:ℝ)) ((piApprox*t:ℚ):ℝ)
  have hdiff : |π*(t:ℝ)-((piApprox*t:ℚ):ℝ)| ≤ (piError:ℝ)*|(t:ℝ)| := by
    rw [Rat.cast_mul,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right piApprox_error (abs_nonneg _)
  calc
    _ ≤ ‖exp ((π*(t:ℝ):ℝ)*I)-exp (((piApprox*t:ℚ):ℝ)*I)‖+
        ‖exp (((piApprox*t:ℚ):ℝ)*I)-pointValue (phasePoint E n t)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (piError:ℝ)*|(t:ℝ)|+2*((phaseEnclosure E n t).r:ℝ)/(2:ℝ)^E :=
      add_le_add (hpi.trans hdiff) hTaylor
    _ = _ := by
      simp only [phaseError,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,
        Rat.cast_pow,Rat.cast_ofNat,Rat.cast_abs]
      ring

end
end Erdos513.SurrogateSamples
