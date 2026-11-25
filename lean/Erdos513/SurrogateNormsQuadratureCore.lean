/-
Convex Lipschitz quadrature and interpolation from actual vector derivatives.
The precise 1/12 and 1/8 constants are proved here; application to shifted
Fourier grids uses the finite Hilbert space containing all samples at once.
Prepared with AI assistance, following Section 8 of Hexagon2611.00583v1.
-/
import Erdos513.SurrogateNormsInterpolation

namespace Erdos513.SurrogateInterpolation

open Set MeasureTheory
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Pointwise convex interpolation including the exact Euclidean error. -/
theorem convex_value_le_affine {ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ p q, ψ p-ψ q ≤ L*‖p-q‖)
    {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0:ℝ) 1)) {D s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, ‖f'' t‖ ≤ D) :
    ψ (f s) ≤ (1-s)*ψ (f 0)+s*ψ (f 1)+L*D*s*(1-s)/2 := by
  have hr := norm_affine_sub_le hf hf' hc hs hD
  have hl := hLip (f s) (affine f s)
  rw [norm_sub_rev] at hl
  have hconv := hψ.2 (Set.mem_univ (f 0)) (Set.mem_univ (f 1))
    (sub_nonneg.mpr hs.2) hs.1 (show 1-s+s=1 by ring)
  change ψ (affine f s) ≤ (1-s)*ψ (f 0)+s*ψ (f 1) at hconv
  have hm := mul_le_mul_of_nonneg_left hr hL
  nlinarith only [hl,hconv,hm]

theorem integral_affine_quadratic (A B L D : ℝ) :
    (∫ s : ℝ in 0..1, (1-s)*A+s*B+L*D*s*(1-s)/2)=(A+B)/2+L*D/12 := by
  let F (s : ℝ) := A*s+(B-A)*s^2/2+L*D*s^2/4-L*D*s^3/6
  have hF (s : ℝ) : HasDerivAt F ((1-s)*A+s*B+L*D*s*(1-s)/2) s := by
    have h := ((((hasDerivAt_id s).const_mul A).add
      (((hasDerivAt_id s).pow 2).const_mul (B-A) |>.div_const 2)).add
      (((hasDerivAt_id s).pow 2).const_mul (L*D) |>.div_const 4)).sub
      (((hasDerivAt_id s).pow 3).const_mul (L*D) |>.div_const 6)
    convert! h using 1 <;> dsimp [F] <;> ring
  have hc : Continuous (fun s : ℝ => (1-s)*A+s*B+L*D*s*(1-s)/2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hc.intervalIntegrable _ _)]
  dsimp [F]
  ring

/-- Convex trapezoid bound with the sharp 1/12 curvature allowance. -/
theorem integral_convex_value_le {ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hψc : Continuous ψ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ p q, ψ p-ψ q ≤ L*‖p-q‖)
    {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0:ℝ) 1)) {D : ℝ}
    (hD : ∀ t ∈ Icc (0:ℝ) 1, ‖f'' t‖ ≤ D) :
    (∫ s : ℝ in 0..1, ψ (f s)) ≤ (ψ (f 0)+ψ (f 1))/2+L*D/12 := by
  calc
    _ ≤ ∫ s : ℝ in 0..1, (1-s)*ψ (f 0)+s*ψ (f 1)+L*D*s*(1-s)/2 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
        exact hψc.comp_continuousOn (HasDerivAt.continuousOn hf)
      · exact (by fun_prop : Continuous
          (fun s : ℝ => (1-s)*ψ (f 0)+s*ψ (f 1)+L*D*s*(1-s)/2)).intervalIntegrable _ _
      · intro s hs
        exact convex_value_le_affine hψ hL hLip hf hf' hc hs hD
    _ = _ := integral_affine_quadratic _ _ _ _

/-- The companion pointwise 1/8 allowance used for rectangular parameter boxes. -/
theorem convex_value_le_affine_eighth {ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ p q, ψ p-ψ q ≤ L*‖p-q‖)
    {f f' f'' : ℝ → E}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0:ℝ) 1)) {D s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, ‖f'' t‖ ≤ D) :
    ψ (f s) ≤ (1-s)*ψ (f 0)+s*ψ (f 1)+L*D/8 := by
  have hr := norm_affine_sub_le_eighth hf hf' hc hs hD
  have hl := hLip (f s) (affine f s)
  rw [norm_sub_rev] at hl
  have hconv := hψ.2 (Set.mem_univ (f 0)) (Set.mem_univ (f 1))
    (sub_nonneg.mpr hs.2) hs.1 (show 1-s+s=1 by ring)
  change ψ (affine f s) ≤ (1-s)*ψ (f 0)+s*ψ (f 1) at hconv
  have hm := mul_le_mul_of_nonneg_left hr hL
  nlinarith only [hl,hconv,hm]

end
end Erdos513.SurrogateInterpolation
