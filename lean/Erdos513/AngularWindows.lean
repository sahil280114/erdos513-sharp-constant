/-
Exact angular-window geometry for the Section12 comparison in
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
This connects the y=cos(x)^2 certificate ranges to actual real-angle windows.
-/
import Erdos513.RawSecondDerivative
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Erdos513.AngularWindows

noncomputable section

theorem deriv_at_neg_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ x, f (-x)=f x) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have h := deriv_comp_neg f x
  rw [show (fun x => f (-x))=f from funext hf] at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

theorem second_deriv_at_neg_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ x, f (-x)=f x) (x : ℝ) :
    deriv (deriv f) (-x) = deriv (deriv f) x := by
  have h := deriv_comp_neg (deriv f) x
  have heq : (fun x => deriv f (-x)) = -(deriv f) := funext (deriv_at_neg_of_even hf)
  rw [heq,deriv.neg] at h
  exact neg_injective h.symm

theorem second_deriv_at_abs_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ x, f (-x)=f x) (x : ℝ) :
    deriv (deriv f) |x| = deriv (deriv f) x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),second_deriv_at_neg_of_even hf]

theorem constant_profile_even (w : ℂ) (k : ℤ) (x : ℝ) :
    CurvatureProfiles.profile (fun _ => w) k (-x) = CurvatureProfiles.profile (fun _ => w) k x := by
  rw [CurvatureProfiles.profile_const,CurvatureProfiles.profile_const]
  apply tsum_congr
  intro n
  simp [mul_neg,Real.cos_neg]

theorem arccos_sqrt_cos_sq {x : ℝ} (hx : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    Real.arccos (Real.sqrt (Real.cos x^2)) = |x| := by
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx),← Real.cos_abs x]
  apply Real.arccos_cos (abs_nonneg _)
  have hab : |x| ≤ Real.pi/2 := abs_le.mpr hx
  linarith [Real.pi_pos]

/-- The raw second derivative agrees at every angle in the central half-period,
including negative angles in the zero-centered test window. -/
theorem profile_second_deriv_cos_sq {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius)
    (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    deriv (deriv (CurvatureProfiles.profile (fun _ => w) k)) x =
      RawSecondDerivative.hSecond w (Real.cos x^2) := by
  have h := (RawSecondDerivative.profile_deriv_hasDerivAt hw (Theta.cos_sq_mem x) k).deriv
  rw [arccos_sqrt_cos_sq hx,
    second_deriv_at_abs_of_even (constant_profile_even w k)] at h
  exact h

theorem squared_profile_second_deriv_cos_sq {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius)
    (X : ℝ) (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    deriv (deriv (fun z => Complex.normSq (CurvatureProfiles.profile (fun _ => w) k z))) x =
      2*(star (RawSpectral.full .H w X (Real.cos x^2))*RawSecondDerivative.hSecond w (Real.cos x^2)).re+
        2*Complex.normSq (RawSpectral.full .Hp w X (Real.cos x^2)) := by
  have h := RawSecondDerivative.squared_profile_second_derivative hw X (Theta.cos_sq_mem x) k
  have he : ∀ z, Complex.normSq (CurvatureProfiles.profile (fun _ => w) k (-z)) =
      Complex.normSq (CurvatureProfiles.profile (fun _ => w) k z) := by
    intro z
    rw [constant_profile_even]
  rw [arccos_sqrt_cos_sq hx,second_deriv_at_abs_of_even he] at h
  exact h

theorem cos_sq_sub_identity (x a : ℝ) :
    Real.cos x^2-Real.cos a^2 = -Real.sin (x+a)*Real.sin (x-a) := by
  rw [Real.sin_add,Real.sin_sub]
  linear_combination (Real.cos a)^2*(Real.sin_sq_add_cos_sq x) -
    (Real.cos x)^2*(Real.sin_sq_add_cos_sq a)

/-- Squared cosine is globally 1-Lipschitz, proved directly from sine bounds. -/
theorem abs_cos_sq_sub_le (x a : ℝ) : |Real.cos x^2-Real.cos a^2| ≤ |x-a| := by
  rw [cos_sq_sub_identity,abs_mul,abs_neg]
  calc
    _ ≤ 1*|x-a| := mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs
      (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _

theorem zero_window_y {x : ℝ} (hx : |x| ≤ (3/20:ℝ)) :
    Real.cos x^2 ∈ Set.Icc (391/400:ℝ) 1 := by
  have hxx : x^2 ≤ (3/20:ℝ)^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hs := Real.sin_sq_le_sq (x:=x)
  have hid := Real.sin_sq_add_cos_sq x
  constructor
  · nlinarith
  · exact (Theta.cos_sq_mem x).2

theorem interior_window_y {x a : ℝ}
    (ha : Real.cos a^2 ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ))
    (hx : |x-a| ≤ (7/100:ℝ)) :
    Real.cos x^2 ∈ Set.Icc (563/1000:ℝ) (713/1000:ℝ) := by
  have h := (abs_cos_sq_sub_le x a).trans hx
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  constructor <;> linarith [ha.1,ha.2]

theorem zero_window_central {x : ℝ} (hx : |x| ≤ (3/20:ℝ)) :
    x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hx
  constructor <;> linarith [Real.pi_gt_three]

theorem active_angle_bounds {y : ℝ}
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ)) :
    Real.arccos (Real.sqrt y) ∈ Set.Icc (0:ℝ) (Real.pi/4) := by
  constructor
  · exact Real.arccos_nonneg _
  · apply Real.arccos_le_pi_div_four.mpr
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hsy := Real.sq_sqrt hy0
    have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    nlinarith [Real.sqrt_nonneg y,Real.sqrt_nonneg (2:ℝ),hy.1]

theorem interior_window_central {x y : ℝ}
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ))
    (hx : |x-Real.arccos (Real.sqrt y)| ≤ (7/100:ℝ)) :
    x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
  obtain ⟨ha0,ha1⟩ := active_angle_bounds hy
  obtain ⟨hlo,hhi⟩ := abs_le.mp hx
  constructor <;> linarith [Real.pi_gt_three]

end
end Erdos513.AngularWindows
