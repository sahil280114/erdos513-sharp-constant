/-
The exact extra two-component norm used in Section 8, with parameters
eta=1/4 and zeta=15/64. We prove convexity using a positive polynomial
factorization of its actual Hessian instead of the source's equivalent
trigonometric integral representation. The formula and target properties
are due to Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1;
this derivative proof and formalization were prepared with AI assistance.
-/
import Erdos513.SurrogateNormsComplex

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

def extraP (x : Fin 2 → ℝ) : ℝ := x 0^2*x 1^2
def extraPD (x v : Fin 2 → ℝ) : ℝ := 2*x 0*v 0*x 1^2+2*x 0^2*x 1*v 1
def extraPD2 (x v : Fin 2 → ℝ) : ℝ :=
  2*v 0^2*x 1^2+8*x 0*v 0*x 1*v 1+2*x 0^2*v 1^2

def extra (x : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (energy x)-extraP x/(4*(Real.sqrt (energy x))^3)-
    15*(extraP x)^2/(64*(Real.sqrt (energy x))^7)

def extraFirst (x v : Fin 2 → ℝ) : ℝ :=
  pairing x v/Real.sqrt (energy x)-extraPD x v/(4*(Real.sqrt (energy x))^3)+
    3*extraP x*pairing x v/(4*(Real.sqrt (energy x))^5)-
    30*extraP x*extraPD x v/(64*(Real.sqrt (energy x))^7)+
    105*(extraP x)^2*pairing x v/(64*(Real.sqrt (energy x))^9)

def extraHessian (x v : Fin 2 → ℝ) : ℝ :=
  (x 0*v 1-x 1*v 0)^2 *
    (32*x 0^8+188*x 0^6*x 1^2+1257*x 0^4*x 1^4+188*x 0^2*x 1^6+32*x 1^8)/
      (64*(Real.sqrt (energy x))^11)

theorem energy_two (x : Fin 2 → ℝ) : energy x=x 0^2+x 1^2 := by
  simp [energy,Fin.sum_univ_two]

theorem sqrt_energy_two_pow (x : Fin 2 → ℝ) (n : ℕ) :
    (Real.sqrt (x 0^2+x 1^2))^(2*n)=(x 0^2+x 1^2)^n := by
  rw [pow_mul,Real.sq_sqrt (by positivity)]

theorem pairing_two (x v : Fin 2 → ℝ) : pairing x v=x 0*v 0+x 1*v 1 := by
  simp [pairing,Fin.sum_univ_two]

theorem extraP_nonneg (x : Fin 2 → ℝ) : 0 ≤ extraP x := by unfold extraP; positivity

theorem extraP_le (x : Fin 2 → ℝ) : extraP x ≤ energy x^2 := by
  rw [extraP,energy_two]
  nlinarith [sq_nonneg (x 0^2-x 1^2),sq_nonneg (x 0^2+x 1^2)]

@[simp] theorem extra_zero : extra 0=0 := by simp [extra,extraP,energy]

theorem extra_le (x : Fin 2 → ℝ) : extra x ≤ Real.sqrt (energy x) := by
  have h1 : 0 ≤ extraP x/(4*(Real.sqrt (energy x))^3) :=
    div_nonneg (extraP_nonneg x) (by positivity)
  have h2 : 0 ≤ 15*(extraP x)^2/(64*(Real.sqrt (energy x))^7) := by positivity
  unfold extra
  linarith

theorem extra_lower (x : Fin 2 → ℝ) :
    (33/64:ℝ)*Real.sqrt (energy x) ≤ extra x := by
  by_cases hz : energy x=0
  · have hx := (energy_eq_zero_iff x).mp hz
    subst x
    simp [energy]
  · have hr : 0<Real.sqrt (energy x) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hz))
    have hp := extraP_le x
    have hq := sq_le_sq₀ (extraP_nonneg x) (sq_nonneg (energy x)) |>.mpr hp
    have he := Real.sq_sqrt (energy_nonneg x)
    rw [← he] at hp hq
    have h1 : extraP x/(4*(Real.sqrt (energy x))^3) ≤ Real.sqrt (energy x)/4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hp]
    have h2 : 15*(extraP x)^2/(64*(Real.sqrt (energy x))^7) ≤
        15*Real.sqrt (energy x)/64 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hq]
    dsimp [extra]
    linarith

theorem extra_nonneg (x : Fin 2 → ℝ) : 0 ≤ extra x := by
  have h := extra_lower x
  nlinarith [Real.sqrt_nonneg (energy x)]

theorem extra_eq_zero_iff (x : Fin 2 → ℝ) : extra x=0 ↔ x=0 := by
  constructor
  · intro hx
    have h := extra_lower x
    rw [hx] at h
    have hs : Real.sqrt (energy x)=0 := by nlinarith [Real.sqrt_nonneg (energy x)]
    exact (energy_eq_zero_iff x).mp ((Real.sqrt_eq_zero (energy_nonneg x)).mp hs)
  · rintro rfl
    exact extra_zero

theorem continuous_extraP : Continuous extraP := by unfold extraP; fun_prop

theorem continuous_extra : Continuous extra := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : energy x=0
  · have hx0 := (energy_eq_zero_iff x).mp hx
    subst x
    change Filter.Tendsto extra (𝓝 0) (𝓝 (extra 0))
    rw [extra_zero]
    apply squeeze_zero extra_nonneg extra_le
    simpa [ContinuousAt,Function.comp_def,energy] using
      (Real.continuous_sqrt.comp continuous_energy).continuousAt (x:=(0:Fin 2→ℝ))
  · have hr : Real.sqrt (energy x) ≠ 0 := (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hx))).ne'
    have hs := (Real.continuous_sqrt.comp continuous_energy).continuousAt (x:=x)
    have hp := continuous_extraP.continuousAt (x:=x)
    exact (hs.sub (hp.div (hs.pow 3 |>.const_mul 4)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)))).sub
      (((hp.pow 2).const_mul 15).div ((hs.pow 7).const_mul 64)
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)))

theorem extraP_line_hasDerivAt (x v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => extraP (line x v s)) (extraPD (line x v t) v) t := by
  have h := ((line_coord_hasDerivAt x v t 0).pow 2).mul
    ((line_coord_hasDerivAt x v t 1).pow 2)
  convert! h using 1
  simp only [extraPD,Pi.pow_apply]
  ring

theorem extraPD_line_hasDerivAt (x v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => extraPD (line x v s) v) (extraPD2 (line x v t) v) t := by
  have h := ((((line_coord_hasDerivAt x v t 0).const_mul 2).mul_const (v 0)).mul
    ((line_coord_hasDerivAt x v t 1).pow 2)).add
    (((((line_coord_hasDerivAt x v t 0).pow 2).const_mul 2).mul
      (line_coord_hasDerivAt x v t 1)).mul_const (v 1))
  convert! h using 1
  simp only [extraPD2,Pi.pow_apply]
  ring

theorem extra_line_hasDerivAt (x v : Fin 2 → ℝ) (t : ℝ)
    (ht : 0<energy (line x v t)) :
    HasDerivAt (fun s => extra (line x v s)) (extraFirst (line x v t) v) t := by
  have hr := sqrt_energy_line_hasDerivAt x v t ht
  have hp := extraP_line_hasDerivAt x v t
  have hn : Real.sqrt (energy (line x v t))≠0 := (Real.sqrt_pos.mpr ht).ne'
  have h := (hr.sub (hp.div ((hr.pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))).sub
    (((hp.pow 2).const_mul 15).div ((hr.pow 7).const_mul 64) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))
  convert! h using 1
  dsimp [extraFirst]
  field_simp
  ring

/-- Positive polynomial factorization of the actual second directional
 derivative. No trigonometric integration or Hessian oracle is used. -/
theorem extraFirst_line_hasDerivAt (x v : Fin 2 → ℝ) (t : ℝ)
    (ht : 0<energy (line x v t)) :
    HasDerivAt (fun s => extraFirst (line x v s) v) (extraHessian (line x v t) v) t := by
  have hr := sqrt_energy_line_hasDerivAt x v t ht
  have hp := extraP_line_hasDerivAt x v t
  have hd := extraPD_line_hasDerivAt x v t
  have hb := pairing_line_hasDerivAt x v t
  have hn : Real.sqrt (energy (line x v t))≠0 := (Real.sqrt_pos.mpr ht).ne'
  have h := ((((hb.div hr hn).sub (hd.div ((hr.pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))).add
    (((hp.const_mul 3).mul hb).div ((hr.pow 5).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))).sub
    (((hp.const_mul 30).mul hd).div ((hr.pow 7).const_mul 64) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))).add
    ((((hp.pow 2).const_mul 105).mul hb).div ((hr.pow 9).const_mul 64) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))
  convert! h using 1
  dsimp [extraHessian]
  field_simp [hn]
  simp only [energy_two,pairing_two,extraP,extraPD,extraPD2]
  ring_nf
  have h10 := sqrt_energy_two_pow (line x v t) 5
  have h8 := sqrt_energy_two_pow (line x v t) 4
  have h6 := sqrt_energy_two_pow (line x v t) 3
  have h4 := sqrt_energy_two_pow (line x v t) 2
  have h2 := sqrt_energy_two_pow (line x v t) 1
  norm_num only at h10 h8 h6 h4 h2
  simp only [h10,h8,h6,h4,h2]
  ring

theorem extraHessian_nonneg (x v : Fin 2 → ℝ) : 0 ≤ extraHessian x v := by
  unfold extraHessian
  positivity

theorem extraFirst_eq (x v : Fin 2 → ℝ) :
    extraFirst x v =
      (x 0*v 0*(64*x 0^8+272*x 0^6*x 1^2+429*x 0^4*x 1^4+148*x 0^2*x 1^6+32*x 1^8)+
       x 1*v 1*(32*x 0^8+148*x 0^6*x 1^2+429*x 0^4*x 1^4+272*x 0^2*x 1^6+64*x 1^8))/
        (64*(Real.sqrt (energy x))^9) := by
  by_cases hz : energy x=0
  · simp [extraFirst,hz]
  · have hn : Real.sqrt (energy x)≠0 := (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hz))).ne'
    dsimp [extraFirst]
    field_simp [hn]
    simp only [energy_two,pairing_two,extraP,extraPD]
    ring_nf
    have h8 := sqrt_energy_two_pow x 4
    have h6 := sqrt_energy_two_pow x 3
    have h4 := sqrt_energy_two_pow x 2
    have h2 := sqrt_energy_two_pow x 1
    norm_num only at h8 h6 h4 h2
    simp only [h8,h6,h4,h2]
    ring

theorem extraFirst_nonneg (x v : Fin 2 → ℝ)
    (hx : x ∈ orthant) (hv : v ∈ orthant) : 0 ≤ extraFirst x v := by
  rw [extraFirst_eq]
  apply div_nonneg _ (by positivity)
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg (hx 0) (hv 0)) (by positivity)
  · exact mul_nonneg (mul_nonneg (hx 1) (hv 1)) (by positivity)

end
end Erdos513.SurrogateNorms
