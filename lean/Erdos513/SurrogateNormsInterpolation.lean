/-
Actual affine interpolation error for Section 8's directed quadrature.
This vector-valued Green identity supplies the sharp s(1-s)/2 factor.
Prepared with AI assistance. Source application: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1, Section 8.
-/
import Erdos513.SurrogateNorms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos513.SurrogateInterpolation

open Set MeasureTheory
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def affine (f : ℝ → E) (s : ℝ) : E := (1-s) • f 0+s • f 1

theorem uIcc_zero_subset {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    uIcc 0 s ⊆ Icc (0:ℝ) 1 := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2

theorem uIcc_one_subset {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    uIcc s 1 ⊆ Icc (0:ℝ) 1 := by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1

/-- The exact left half of the affine interpolation Green identity. -/
theorem integral_left_deriv2 {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0:ℝ) 1)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in 0..s, t • f'' t)=s • f' s-(f s-f 0) := by
  have hi1 : IntervalIntegrable f' volume 0 s :=
    (HasDerivAt.continuousOn fun t ht => hf' t (uIcc_zero_subset hs ht)).intervalIntegrable
  have hi2 : IntervalIntegrable f'' volume 0 s := (hc.mono (uIcc_zero_subset hs)).intervalIntegrable
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (u:=fun t : ℝ => t) (u':=fun _ => (1:ℝ)) (v:=f') (v':=f'')
    (fun t _ => hasDerivAt_id t) (fun t ht => hf' t (uIcc_zero_subset hs ht))
    intervalIntegrable_const hi2
  simp only [zero_smul,sub_zero,one_smul] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (uIcc_zero_subset hs ht)) hi1] at h
  exact h

/-- The exact right half of the affine interpolation Green identity. -/
theorem integral_right_deriv2 {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0:ℝ) 1)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in s..1, (1-t) • f'' t)=-(1-s) • f' s+(f 1-f s) := by
  have hi1 : IntervalIntegrable f' volume s 1 :=
    (HasDerivAt.continuousOn fun t ht => hf' t (uIcc_one_subset hs ht)).intervalIntegrable
  have hi2 : IntervalIntegrable f'' volume s 1 := (hc.mono (uIcc_one_subset hs)).intervalIntegrable
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (u:=fun t : ℝ => 1-t) (u':=fun _ => (-1:ℝ)) (v:=f') (v':=f'')
    (fun t _ => (hasDerivAt_id t).const_sub 1) (fun t ht => hf' t (uIcc_one_subset hs ht))
    intervalIntegrable_const hi2
  simp only [sub_self,zero_smul,zero_sub,neg_one_smul,intervalIntegral.integral_neg,
    sub_neg_eq_add] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (uIcc_one_subset hs ht)) hi1] at h
  simpa only [neg_smul] using h

/-- The true vector interpolation error, expressed through the second derivative. -/
theorem green_identity {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0:ℝ) 1)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    affine f s-f s=(1-s) • (∫ t in 0..s, t • f'' t)+
      s • (∫ t in s..1, (1-t) • f'' t) := by
  rw [integral_left_deriv2 hf hf' hc hs,integral_right_deriv2 hf hf' hc hs]
  unfold affine
  module

theorem norm_integral_left_le {g : ℝ → E} (hc : ContinuousOn g (Icc (0:ℝ) 1))
    {D s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hD : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ D) :
    ‖∫ t in 0..s, t • g t‖ ≤ D*s^2/2 := by
  have hi : ContinuousOn g (uIcc 0 s) := hc.mono (uIcc_zero_subset hs)
  calc
    _ ≤ ∫ t in 0..s, ‖t • g t‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
    _ ≤ ∫ t in 0..s, t*D := by
      apply intervalIntegral.integral_mono_on hs.1
        ((continuousOn_id.smul hi).norm.intervalIntegrable)
        ((continuous_id.mul_const D).intervalIntegrable 0 s)
      intro t ht
      change ‖t • g t‖ ≤ t*D
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (hD t ⟨ht.1,ht.2.trans hs.2⟩) ht.1
    _ = D*s^2/2 := by rw [intervalIntegral.integral_mul_const,integral_id]; ring

theorem norm_integral_right_le {g : ℝ → E} (hc : ContinuousOn g (Icc (0:ℝ) 1))
    {D s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hD : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ D) :
    ‖∫ t in s..1, (1-t) • g t‖ ≤ D*(1-s)^2/2 := by
  have hi : ContinuousOn g (uIcc s 1) := hc.mono (uIcc_one_subset hs)
  calc
    _ ≤ ∫ t in s..1, ‖(1-t) • g t‖ := intervalIntegral.norm_integral_le_integral_norm hs.2
    _ ≤ ∫ t in s..1, (1-t)*D := by
      apply intervalIntegral.integral_mono_on hs.2
        (((continuous_const.sub continuous_id).continuousOn.smul hi).norm.intervalIntegrable)
        (((continuous_const.sub continuous_id).mul_const D).intervalIntegrable s 1)
      intro t ht
      change ‖(1-t) • g t‖ ≤ (1-t)*D
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_mul_of_nonneg_left (hD t ⟨hs.1.trans ht.1,ht.2⟩) (sub_nonneg.mpr ht.2)
    _ = D*(1-s)^2/2 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun t : ℝ => t)
          (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
      simp only [smul_eq_mul]
      ring

/-- Sharp affine interpolation remainder, with the actual first and second
derivatives supplied on the closed unit interval. -/
theorem norm_affine_sub_le {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0:ℝ) 1)) {D s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, ‖f'' t‖ ≤ D) :
    ‖affine f s-f s‖ ≤ D*s*(1-s)/2 := by
  rw [green_identity hf hf' hc hs]
  calc
    _ ≤ ‖(1-s) • (∫ t in 0..s, t • f'' t)‖+
        ‖s • (∫ t in s..1, (1-t) • f'' t)‖ := norm_add_le _ _
    _ = (1-s)*‖∫ t in 0..s, t • f'' t‖+s*‖∫ t in s..1, (1-t) • f'' t‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
    _ ≤ (1-s)*(D*s^2/2)+s*(D*(1-s)^2/2) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_integral_left_le hc hs hD)
        (sub_nonneg.mpr hs.2)) (mul_le_mul_of_nonneg_left (norm_integral_right_le hc hs hD) hs.1)
    _ = D*s*(1-s)/2 := by ring

/-- Uniform 1/8 interpolation bound used for parameter boxes. -/
theorem norm_affine_sub_le_eighth {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0:ℝ) 1)) {D s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, ‖f'' t‖ ≤ D) :
    ‖affine f s-f s‖ ≤ D/8 := by
  have h := norm_affine_sub_le hf hf' hc hs hD
  have hD0 : 0 ≤ D := (norm_nonneg (f'' 0)).trans (hD 0 (by norm_num))
  have hsq := mul_nonneg hD0 (sq_nonneg (s-1/2))
  nlinarith

end
end Erdos513.SurrogateInterpolation
