/-
Actual scalar derivatives and continuity of the arithmetic-progression
surrogate. Source formula: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
-/
import Erdos513.SurrogateNormsAPAlgebra

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

def ap (x : Fin 3 → ℝ) : ℝ := Real.sqrt (energy x)-apP x/(Real.sqrt (energy x))^3

def apFirst (x v : Fin 3 → ℝ) : ℝ :=
  pairing x v/Real.sqrt (energy x)-apPD x v/(Real.sqrt (energy x))^3+
    3*apP x*pairing x v/(Real.sqrt (energy x))^5

@[simp] theorem ap_zero : ap 0=0 := by simp [ap,apP,energy]

theorem ap_le (x : Fin 3 → ℝ) : ap x ≤ Real.sqrt (energy x) := by
  have h : 0 ≤ apP x/(Real.sqrt (energy x))^3 := div_nonneg (apP_nonneg x) (by positivity)
  unfold ap
  linarith

theorem ap_lower (x : Fin 3 → ℝ) : (1/2:ℝ)*Real.sqrt (energy x) ≤ ap x := by
  by_cases hzero : energy x=0
  · have hx := (energy_eq_zero_iff x).mp hzero
    subst x
    simp [energy]
  · have hpos : 0<energy x := lt_of_le_of_ne (energy_nonneg x) (Ne.symm hzero)
    have hr : 0<Real.sqrt (energy x) := Real.sqrt_pos.mpr hpos
    have hr2 := Real.sq_sqrt (energy_nonneg x)
    have hP := apP_le x
    have hratio : apP x/(Real.sqrt (energy x))^3 ≤ Real.sqrt (energy x)/2 := by
      apply (div_le_iff₀ (pow_pos hr 3)).mpr
      rw [← hr2] at hP
      nlinarith only [hP]
    dsimp [ap]
    linarith

theorem ap_nonneg (x : Fin 3 → ℝ) : 0 ≤ ap x := by
  have h := ap_lower x
  nlinarith [Real.sqrt_nonneg (energy x)]

theorem ap_eq_zero_iff (x : Fin 3 → ℝ) : ap x=0 ↔ x=0 := by
  constructor
  · intro hx
    have h := ap_lower x
    rw [hx] at h
    have hs : Real.sqrt (energy x)=0 := by nlinarith [Real.sqrt_nonneg (energy x)]
    exact (energy_eq_zero_iff x).mp ((Real.sqrt_eq_zero (energy_nonneg x)).mp hs)
  · rintro rfl
    exact ap_zero

theorem continuous_apP : Continuous apP := by unfold apP; fun_prop

theorem continuous_ap : Continuous ap := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : energy x=0
  · have hx0 := (energy_eq_zero_iff x).mp hx
    subst x
    change Filter.Tendsto ap (𝓝 0) (𝓝 (ap 0))
    rw [ap_zero]
    apply squeeze_zero ap_nonneg ap_le
    simpa [ContinuousAt,Function.comp_def,energy] using
      (Real.continuous_sqrt.comp continuous_energy).continuousAt (x:=(0:Fin 3→ℝ))
  · have hr : Real.sqrt (energy x)≠0 := (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hx))).ne'
    exact (Real.continuous_sqrt.comp continuous_energy).continuousAt.sub
      (continuous_apP.continuousAt.div
        ((Real.continuous_sqrt.comp continuous_energy).pow 3).continuousAt (pow_ne_zero 3 hr))

theorem apP_line_hasDerivAt (x v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => apP (line x v s)) (apPD (line x v t) v) t := by
  have h0 := line_coord_hasDerivAt x v t 0
  have h1 := line_coord_hasDerivAt x v t 1
  have h2 := line_coord_hasDerivAt x v t 2
  have h := (((h1.pow 2).mul (h2.pow 2)).div_const 4).add
    (((h0.pow 2).mul ((h1.sub h2).pow 2)).div_const 16)
  convert! h using 1
  dsimp [apPD]
  ring

theorem apPD_line_hasDerivAt (x v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => apPD (line x v s) v) (apPD2 (line x v t) v) t := by
  have h0 := line_coord_hasDerivAt x v t 0
  have h1 := line_coord_hasDerivAt x v t 1
  have h2 := line_coord_hasDerivAt x v t 2
  have h12 := h1.sub h2
  have h := (((((h1.const_mul 2).mul_const (v 1)).mul (h2.pow 2)).add
    ((((h1.pow 2).const_mul 2).mul h2).mul_const (v 2))).div_const 4).add
    (((((h0.const_mul 2).mul_const (v 0)).mul (h12.pow 2)).add
      ((((h0.pow 2).const_mul 2).mul h12).mul_const (v 1-v 2))).div_const 16)
  convert! h using 1
  dsimp [apPD2,productHessian]
  ring

theorem ap_line_hasDerivAt (x v : Fin 3 → ℝ) (t : ℝ)
    (ht : 0<energy (line x v t)) :
    HasDerivAt (fun s => ap (line x v s)) (apFirst (line x v t) v) t := by
  have hr := sqrt_energy_line_hasDerivAt x v t ht
  have hn : Real.sqrt (energy (line x v t))≠0 := (Real.sqrt_pos.mpr ht).ne'
  have h := hr.sub ((apP_line_hasDerivAt x v t).div (hr.pow 3) (pow_ne_zero 3 hn))
  convert! h using 1
  dsimp [apFirst]
  field_simp
  ring

theorem apFirst_line_hasDerivAt (x v : Fin 3 → ℝ) (t : ℝ)
    (ht : 0<energy (line x v t)) :
    HasDerivAt (fun s => apFirst (line x v s) v)
      (apSecondNumerator (line x v t) v/(Real.sqrt (energy (line x v t)))^7) t := by
  have hr := sqrt_energy_line_hasDerivAt x v t ht
  have hn : Real.sqrt (energy (line x v t))≠0 := (Real.sqrt_pos.mpr ht).ne'
  have hb := pairing_line_hasDerivAt x v t
  have hp := apP_line_hasDerivAt x v t
  have hq := apPD_line_hasDerivAt x v t
  have h := ((hb.div hr hn).sub (hq.div (hr.pow 3) (pow_ne_zero 3 hn))).add
    (((hp.const_mul 3).mul hb).div (hr.pow 5) (pow_ne_zero 5 hn))
  convert! h using 1
  dsimp [apSecondNumerator]
  rw [← Real.sq_sqrt (energy_nonneg (line x v t))]
  simp only [Real.sqrt_sq_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  field_simp
  ring

theorem apFirst_nonneg (x v : Fin 3 → ℝ) (hx : x ∈ orthant) (hv : v ∈ orthant) :
    0 ≤ apFirst x v := by
  by_cases hz : energy x=0
  · simp [apFirst,hz]
  · have hr : 0<Real.sqrt (energy x) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hz))
    have hn : Real.sqrt (energy x)≠0 := hr.ne'
    have hb : 0 ≤ pairing x v := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hv i)
    have hp := apP_nonneg x
    have hq := apPD_le_of_nonneg x v hx hv
    have hq' := mul_le_mul_of_nonneg_left hq (energy_nonneg x)
    have h2 : 0 ≤ 3*apP x*pairing x v := by positivity
    have hnum : 0 ≤ pairing x v*energy x^2-energy x*apPD x v+3*apP x*pairing x v := by
      nlinarith only [h2,hq']
    have heq : apFirst x v =
        (pairing x v*energy x^2-energy x*apPD x v+3*apP x*pairing x v)/
          (Real.sqrt (energy x))^5 := by
      dsimp [apFirst]
      rw [← Real.sq_sqrt (energy_nonneg x)]
      simp only [Real.sqrt_sq_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      field_simp <;> ring
    rw [heq]
    exact div_nonneg hnum (pow_pos hr 5).le

end
end Erdos513.SurrogateNorms
