/-
Fixed-precision integer sample verifiers. All divisions are eliminated from
the acceptance tests. A general soundness proof converts their integer energy,
root and correction comparisons into bounds on the actual surrogate norm.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsSampleBounds
import Erdos513.Certificates.IntervalBasic

namespace Erdos513.SurrogateIntegerSamples

open SurrogateNorms SurrogateSamples Certificates.IntervalKernel
open scoped BigOperators

def componentEnergy (z : GI) : ℤ := z.re^2+z.im^2

theorem componentEnergy_cast (z : GI) : (componentEnergy z:ℝ)=‖z.toC‖^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [componentEnergy,GI.toC,Complex.normSq_apply,pow_two]

variable {ι : Type*} [Fintype ι]

def totalEnergy (z : ι → GI) : ℤ := ∑ i, componentEnergy (z i)
def graphSum (mask : ι → ι → Bool) (z : ι → GI) : ℤ :=
  ∑ i, ∑ j, if mask i j then componentEnergy (z i)*componentEnergy (z j) else 0
def kernel (mask : ι → ι → Bool) (i j : ι) : ℝ := if mask i j then 1 else 0

theorem totalEnergy_cast (z : ι → GI) :
    (totalEnergy z:ℝ)=∑ i, ‖(z i).toC‖^2 := by
  simp only [totalEnergy,Int.cast_sum,componentEnergy_cast]

theorem graphSum_cast (mask : ι → ι → Bool) (z : ι → GI) :
    (graphSum mask z:ℝ)=2*quartic (kernel mask) (fun i => ‖(z i).toC‖) := by
  unfold graphSum quartic kernel
  simp only [Int.cast_sum,apply_ite,Int.cast_mul,Int.cast_zero,componentEnergy_cast,
    ite_mul,one_mul,zero_mul]
  ring

theorem values_zero_of_energy_zero (z : ι → GI) (h : totalEnergy z=0) :
    (fun i => (z i).toC)=0 := by
  have he : energy (fun i => ‖(z i).toC‖)=0 := by
    rw [energy,← totalEnergy_cast,h,Int.cast_zero]
  have hz := (energy_eq_zero_iff _).mp he
  funext i
  exact norm_eq_zero.mp (congrFun hz i)

/-- The requested bound B is in the same integer sample units as z. R is an
upper root of the total energy and L/F a lower normalized correction. -/
def graphCheck (mask : ι → ι → Bool) (num den : ℤ) (z : ι → GI)
    (R L F B : ℤ) : Bool :=
  let S := totalEnergy z
  decide (0<den ∧ 0<F ∧ 0 ≤ R ∧ 0 ≤ B ∧ L ≤ F ∧ S ≤ R^2 ∧
    2*den*L*S^2 ≤ num*F*graphSum mask z ∧ R*(F-L) ≤ F*B)

theorem correction_lower {S Q num den L F : ℝ} (hd : 0<den) (hF : 0<F)
    (h : 2*den*L*S^2 ≤ num*F*(2*Q)) :
    L/F*S^2 ≤ num/den*Q := by
  have he : L*S^2/F ≤ num*(2*Q)/(2*den) := by
    apply (div_le_div_iff₀ hF (by positivity)).mpr
    nlinarith only [h]
  convert he using 1 <;> field_simp <;> ring

theorem corrected_upper {R L F B : ℝ} (hF : 0<F) (h : R*(F-L) ≤ F*B) :
    R*(1-L/F) ≤ B := by
  apply (mul_le_mul_iff_of_pos_right hF).mp
  have he : R*(1-L/F)*F=R*(F-L) := by field_simp
  rw [he]
  nlinarith only [h]

theorem graphCheck_sound (mask : ι → ι → Bool) (num den : ℤ) (z : ι → GI)
    (R L F B : ℤ) (h : graphCheck mask num den z R L F B=true) :
    complexSurrogate (kernel mask) ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC) ≤ (B:ℝ) := by
  simp only [graphCheck,decide_eq_true_eq] at h
  obtain ⟨hd,hF,hR,hB,hL,hroot,hcorrection,hbound⟩ := h
  by_cases hz : totalEnergy z=0
  · rw [values_zero_of_energy_zero z hz]
    simp only [complexSurrogate,surrogate,energy,quartic,Pi.zero_apply,norm_zero,
      zero_pow (by decide : 2≠0),mul_zero,Finset.sum_const_zero,zero_div,
      Real.sqrt_zero,zero_pow (by decide : 3≠0),sub_zero]
    exact_mod_cast hB
  · have hS0 : (0:ℝ) ≤ ∑ i, ‖(z i).toC‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hS : (0:ℝ)<∑ i, ‖(z i).toC‖^2 := by
      apply lt_of_le_of_ne hS0
      intro he
      apply hz
      have he' : (totalEnergy z:ℝ)=0 := by rw [totalEnergy_cast]; exact he.symm
      exact_mod_cast he'
    have hd' : (0:ℝ)<den := by exact_mod_cast hd
    have hF' : (0:ℝ)<F := by exact_mod_cast hF
    have hR' : (0:ℝ) ≤ R := by exact_mod_cast hR
    have hroot' : (∑ i, ‖(z i).toC‖^2) ≤ (R:ℝ)^2 := by
      rw [← totalEnergy_cast]; exact_mod_cast hroot
    have hL' : (L:ℝ)/(F:ℝ) ≤ 1 := (div_le_one hF').mpr (by exact_mod_cast hL)
    have hc : 2*(den:ℝ)*(L:ℝ)*(∑ i, ‖(z i).toC‖^2)^2 ≤
        (num:ℝ)*(F:ℝ)*(2*quartic (kernel mask) (fun i => ‖(z i).toC‖)) := by
      rw [← totalEnergy_cast,← graphSum_cast]; exact_mod_cast hcorrection
    have hh := graph_sample_le (kernel mask) ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)
      hS hR' hroot' hL' (correction_lower hd' hF' hc)
    exact hh.trans (corrected_upper hF' (by exact_mod_cast hbound))

def extraCheck (z : Fin 2 → GI) (R L F B : ℤ) : Bool :=
  let S := componentEnergy (z 0)+componentEnergy (z 1)
  let P := componentEnergy (z 0)*componentEnergy (z 1)
  decide (0<F ∧ 0 ≤ R ∧ 0 ≤ B ∧ L ≤ F ∧ S ≤ R^2 ∧
    64*L*S^4 ≤ F*(16*P*S^2+15*P^2) ∧ R*(F-L) ≤ F*B)

theorem extraCheck_sound (z : Fin 2 → GI) (R L F B : ℤ)
    (h : extraCheck z R L F B=true) : complexExtra (fun i => (z i).toC) ≤ (B:ℝ) := by
  simp only [extraCheck,decide_eq_true_eq] at h
  obtain ⟨hF,hR,hB,hL,hroot,hcorrection,hbound⟩ := h
  by_cases hz : totalEnergy z=0
  · rw [values_zero_of_energy_zero z hz,(complexExtra_eq_zero_iff _).mpr rfl]
    exact_mod_cast hB
  · have hs : (0:ℝ)<‖(z 0).toC‖^2+‖(z 1).toC‖^2 := by
      have hS0 : (0:ℝ) ≤ ‖(z 0).toC‖^2+‖(z 1).toC‖^2 := by positivity
      apply lt_of_le_of_ne hS0
      intro he
      apply hz
      have he' : (totalEnergy z:ℝ)=0 := by
        rw [totalEnergy_cast,Fin.sum_univ_two]; exact he.symm
      exact_mod_cast he'
    have hF' : (0:ℝ)<F := by exact_mod_cast hF
    have hR' : (0:ℝ) ≤ R := by exact_mod_cast hR
    have hroot' : ‖(z 0).toC‖^2+‖(z 1).toC‖^2 ≤ (R:ℝ)^2 := by
      rw [← componentEnergy_cast,← componentEnergy_cast]; exact_mod_cast hroot
    have hL' : (L:ℝ)/(F:ℝ) ≤ 1 := (div_le_one hF').mpr (by exact_mod_cast hL)
    have hc : (L:ℝ)/(F:ℝ)*(‖(z 0).toC‖^2+‖(z 1).toC‖^2)^4 ≤
      (1/4:ℝ)*(‖(z 0).toC‖^2*‖(z 1).toC‖^2)*(‖(z 0).toC‖^2+‖(z 1).toC‖^2)^2+
        (15/64:ℝ)*(‖(z 0).toC‖^2*‖(z 1).toC‖^2)^2 := by
      rw [← componentEnergy_cast,← componentEnergy_cast]
      have hi : (64:ℝ)*(L:ℝ)*((componentEnergy (z 0):ℝ)+(componentEnergy (z 1):ℝ))^4 ≤
        (F:ℝ)*(16*((componentEnergy (z 0):ℝ)*(componentEnergy (z 1):ℝ))*
          ((componentEnergy (z 0):ℝ)+(componentEnergy (z 1):ℝ))^2+
            15*((componentEnergy (z 0):ℝ)*(componentEnergy (z 1):ℝ))^2) := by exact_mod_cast hcorrection
      apply (mul_le_mul_iff_of_pos_right hF').mp
      field_simp
      nlinarith only [hi]
    have hh := extra_sample_le (fun i => (z i).toC) hs hR' hroot' hL' hc
    exact hh.trans (corrected_upper hF' (by exact_mod_cast hbound))

def apCheck (z : Fin 3 → GI) (R L U F B : ℤ) : Bool :=
  let X := componentEnergy (z 0)
  let Y := componentEnergy (z 1)
  let Z := componentEnergy (z 2)
  let S := X+Y+Z
  decide (0<F ∧ 0 ≤ R ∧ 0 ≤ B ∧ L ≤ F ∧ S ≤ R^2 ∧ 0 ≤ U ∧ Y*Z ≤ U^2 ∧
    16*L*S^2 ≤ F*(4*Y*Z+X*max 0 (Y+Z-2*U)) ∧ R*(F-L) ≤ F*B)

theorem apCheck_sound (z : Fin 3 → GI) (R L U F B : ℤ)
    (h : apCheck z R L U F B=true) : complexAP (fun i => (z i).toC) ≤ (B:ℝ) := by
  simp only [apCheck,decide_eq_true_eq] at h
  obtain ⟨hF,hR,hB,hL,hroot,hU,hUroot,hcorrection,hbound⟩ := h
  by_cases hz : totalEnergy z=0
  · rw [values_zero_of_energy_zero z hz,(complexAP_eq_zero_iff _).mpr rfl]
    exact_mod_cast hB
  · have hs : (0:ℝ)<‖(z 0).toC‖^2+‖(z 1).toC‖^2+‖(z 2).toC‖^2 := by
      have hS0 : (0:ℝ) ≤ ‖(z 0).toC‖^2+‖(z 1).toC‖^2+‖(z 2).toC‖^2 := by positivity
      apply lt_of_le_of_ne hS0
      intro he
      apply hz
      have he' : (totalEnergy z:ℝ)=0 := by
        rw [totalEnergy_cast]
        simpa [Fin.sum_univ_succ,add_assoc] using he.symm
      exact_mod_cast he'
    have hF' : (0:ℝ)<F := by exact_mod_cast hF
    have hR' : (0:ℝ) ≤ R := by exact_mod_cast hR
    have hroot' : ‖(z 0).toC‖^2+‖(z 1).toC‖^2+‖(z 2).toC‖^2 ≤ (R:ℝ)^2 := by
      rw [← componentEnergy_cast,← componentEnergy_cast,← componentEnergy_cast]; exact_mod_cast hroot
    have hL' : (L:ℝ)/(F:ℝ) ≤ 1 := (div_le_one hF').mpr (by exact_mod_cast hL)
    have hU' : (0:ℝ) ≤ U := by exact_mod_cast hU
    have hUr : ‖(z 1).toC‖^2*‖(z 2).toC‖^2 ≤ (U:ℝ)^2 := by
      rw [← componentEnergy_cast,← componentEnergy_cast]; exact_mod_cast hUroot
    have hc : (L:ℝ)/(F:ℝ)*(‖(z 0).toC‖^2+‖(z 1).toC‖^2+‖(z 2).toC‖^2)^2 ≤
      ‖(z 1).toC‖^2*‖(z 2).toC‖^2/4+
        ‖(z 0).toC‖^2*max 0 (‖(z 1).toC‖^2+‖(z 2).toC‖^2-2*(U:ℝ))/16 := by
      rw [← componentEnergy_cast,← componentEnergy_cast,← componentEnergy_cast]
      have hi : (16:ℝ)*(L:ℝ)*((componentEnergy (z 0):ℝ)+(componentEnergy (z 1):ℝ)+
          (componentEnergy (z 2):ℝ))^2 ≤
        (F:ℝ)*(4*(componentEnergy (z 1):ℝ)*(componentEnergy (z 2):ℝ)+
          (componentEnergy (z 0):ℝ)*max 0 ((componentEnergy (z 1):ℝ)+(componentEnergy (z 2):ℝ)-2*(U:ℝ))) := by
        exact_mod_cast hcorrection
      apply (mul_le_mul_iff_of_pos_right hF').mp
      field_simp
      nlinarith only [hi]
    have hh := ap_sample_le (fun i => (z i).toC) hs hR' hroot' hL' hU' hUr hc
    exact hh.trans (corrected_upper hF' (by exact_mod_cast hbound))

end Erdos513.SurrogateIntegerSamples
