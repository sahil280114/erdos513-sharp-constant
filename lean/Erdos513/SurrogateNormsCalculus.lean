/-
Actual scalar derivatives and continuity of the Section 8 graph surrogates.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance at the user's request.
-/
import Erdos513.SurrogateNormsAlgebra
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

def surrogate (A : ι → ι → ℝ) (eta : ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt (energy x)-eta*quartic A x/(Real.sqrt (energy x))^3

def line (x v : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => x i+t*v i

def firstValue (A : ι → ι → ℝ) (eta : ℝ) (x v : ι → ℝ) : ℝ :=
  pairing x v/Real.sqrt (energy x)-eta*quarticD A x v/(Real.sqrt (energy x))^3+
    3*eta*quartic A x*pairing x v/(Real.sqrt (energy x))^5

theorem continuous_energy : Continuous (energy : (ι → ℝ) → ℝ) := by
  unfold energy
  fun_prop

theorem continuous_quartic (A : ι → ι → ℝ) : Continuous (quartic A) := by
  unfold quartic
  fun_prop

@[simp] theorem surrogate_zero (A : ι → ι → ℝ) (eta : ℝ) : surrogate A eta 0=0 := by
  simp [surrogate,energy,quartic]

theorem surrogate_le {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (x : ι → ℝ) : surrogate A eta x ≤ Real.sqrt (energy x) := by
  have h : 0 ≤ eta*quartic A x/(Real.sqrt (energy x))^3 :=
    div_nonneg (mul_nonneg he0 (quartic_nonneg hA x)) (by positivity)
  unfold surrogate
  linarith

theorem surrogate_lower {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (x : ι → ℝ) :
    (1-eta/2)*Real.sqrt (energy x) ≤ surrogate A eta x := by
  by_cases hzero : energy x=0
  · have hx := (energy_eq_zero_iff x).mp hzero
    subst x
    simp [energy]
  · have hpos : 0 < energy x := lt_of_le_of_ne (energy_nonneg x) (Ne.symm hzero)
    have hr : 0 < Real.sqrt (energy x) := Real.sqrt_pos.mpr hpos
    have hr2 := Real.sq_sqrt (energy_nonneg x)
    have hP := quartic_le hA x
    have hratio : quartic A x/(Real.sqrt (energy x))^3 ≤ Real.sqrt (energy x)/2 := by
      apply (div_le_iff₀ (pow_pos hr 3)).mpr
      rw [← hr2] at hP
      nlinarith only [hP]
    have h := mul_le_mul_of_nonneg_left hratio he0
    simp only [← mul_div_assoc] at h
    dsimp [surrogate]
    nlinarith only [h]

theorem surrogate_nonneg {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) (x : ι → ℝ) : 0 ≤ surrogate A eta x := by
  have h := surrogate_lower hA he0 x
  have hn : 0 ≤ (1-eta/2)*Real.sqrt (energy x) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem continuous_surrogate {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) : Continuous (surrogate A eta) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : energy x=0
  · have hx0 := (energy_eq_zero_iff x).mp hx
    subst x
    change Filter.Tendsto (surrogate A eta) (𝓝 0) (𝓝 (surrogate A eta 0))
    rw [surrogate_zero]
    apply squeeze_zero (fun z => surrogate_nonneg hA he0 he1 z) (fun z => surrogate_le hA he0 z)
    simpa [ContinuousAt,Function.comp_def,energy] using
      (Real.continuous_sqrt.comp continuous_energy).continuousAt (x:= (0:ι→ℝ))
  · have hr : Real.sqrt (energy x) ≠ 0 := (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hx))).ne'
    exact (Real.continuous_sqrt.comp continuous_energy).continuousAt.sub
      ((continuous_const.mul (continuous_quartic A)).continuousAt.div
        ((Real.continuous_sqrt.comp continuous_energy).pow 3).continuousAt (pow_ne_zero 3 hr))

theorem line_coord_hasDerivAt (x v : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => line x v s i) (v i) t := by
  simpa [line] using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)

theorem energy_line_hasDerivAt (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => energy (line x v s)) (2*pairing (line x v t) v) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (line_coord_hasDerivAt x v t i).pow 2)
  convert! h using 1
  dsimp [pairing]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pairing_line_hasDerivAt (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => pairing (line x v s) v) (energy v) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (line_coord_hasDerivAt x v t i).mul_const (v i))
  convert! h using 1
  simp only [energy,pow_two]

theorem quartic_line_hasDerivAt (A : ι → ι → ℝ) (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => quartic A (line x v s)) (quarticD A (line x v t) v) t := by
  have h := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
      (((line_coord_hasDerivAt x v t i).pow 2).const_mul (A i j)).mul
        ((line_coord_hasDerivAt x v t j).pow 2)))).div_const 2
  convert! h using 1
  simp only [quarticD,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.pow_apply]
  ring

theorem quarticD_line_hasDerivAt (A : ι → ι → ℝ) (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => quarticD A (line x v s) v) (quarticD2 A (line x v t) v) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
      ((((line_coord_hasDerivAt x v t i).mul_const (v i)).mul
        ((line_coord_hasDerivAt x v t j).pow 2)).add
        ((((line_coord_hasDerivAt x v t i).pow 2).mul (line_coord_hasDerivAt x v t j)).mul_const (v j))).const_mul (A i j)))
  convert! h using 1
  simp only [quarticD2]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.pow_apply]
  ring

theorem sqrt_energy_line_hasDerivAt (x v : ι → ℝ) (t : ℝ)
    (ht : 0 < energy (line x v t)) :
    HasDerivAt (fun s => Real.sqrt (energy (line x v s)))
      (pairing (line x v t) v/Real.sqrt (energy (line x v t))) t := by
  convert! (energy_line_hasDerivAt x v t).sqrt ht.ne' using 1
  ring

theorem surrogate_line_hasDerivAt (A : ι → ι → ℝ) (eta : ℝ) (x v : ι → ℝ) (t : ℝ)
    (ht : 0 < energy (line x v t)) :
    HasDerivAt (fun s => surrogate A eta (line x v s)) (firstValue A eta (line x v t) v) t := by
  have hr := sqrt_energy_line_hasDerivAt x v t ht
  have hn : Real.sqrt (energy (line x v t)) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h := hr.sub (((quartic_line_hasDerivAt A x v t).const_mul eta).div (hr.pow 3) (pow_ne_zero 3 hn))
  convert! h using 1
  dsimp [firstValue]
  field_simp
  ring

theorem firstValue_line_hasDerivAt (A : ι → ι → ℝ) (eta : ℝ) (x v : ι → ℝ) (t : ℝ)
    (ht : 0 < energy (line x v t)) :
    HasDerivAt (fun s => firstValue A eta (line x v s) v)
      (secondNumerator A eta (line x v t) v/(Real.sqrt (energy (line x v t)))^7) t := by
  have hr := sqrt_energy_line_hasDerivAt x v t ht
  have hn : Real.sqrt (energy (line x v t)) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hb := pairing_line_hasDerivAt x v t
  have hp := quartic_line_hasDerivAt A x v t
  have hq := quarticD_line_hasDerivAt A x v t
  have h := ((hb.div hr hn).sub ((hq.const_mul eta).div (hr.pow 3) (pow_ne_zero 3 hn))).add
    (((hp.const_mul (3*eta)).mul hb).div (hr.pow 5) (pow_ne_zero 5 hn))
  convert! h using 1
  dsimp [secondNumerator]
  rw [← Real.sq_sqrt (energy_nonneg (line x v t))]
  simp only [Real.sqrt_sq_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

end
end Erdos513.SurrogateNorms
