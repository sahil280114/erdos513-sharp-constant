/-
Bessel control of curvature limits and the complete norm-cap transfer from
actual arithmetic Fourier coefficient approximations. This is the analytic
limit passage in Section11 of Hexagon2611.00583v1, allowing zero limiting
curvatures. Existence of approximations from long exposed runs is a separate
construction; this file does not assume that construction is already proved.
Prepared with AI assistance.
-/
import Erdos513.CurvatureFourierLimit
import Erdos513.ExposedTies

namespace Erdos513.CurvatureBesselLimit

open CurvatureProfiles CurvatureFourierLimit Fejer Filter
open scoped Topology

noncomputable section

theorem normalized_bessel {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0<r) {γ : ℂ} (hγ : γ≠0) {C : ℝ}
    (hcap : Mt51a.maxModulus f r≤C*‖γ‖) (s : Finset ℤ) :
    ∑ j ∈ s, ‖Analytic.normalizedCoefficient f r γ j‖^2≤C^2 := by
  have hM : 0≤Mt51a.maxModulus f r :=
    (Mt51a.maxTerm_nonneg hf hr).trans (Mt51a.maxTerm_le_maxModulus hf hr)
  have hb := Analytic.sum_sq_cc_le_maxModulus_sq hf hr s
  have hc := pow_le_pow_left₀ hM hcap 2
  rw [mul_pow] at hc
  simp only [Analytic.normalizedCoefficient,norm_div,div_pow,← Finset.sum_div]
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hγ) 2)).2
  exact hb.trans hc

theorem projected_bessel {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0<r) {γ : ℂ} (hγ : γ≠0) {C : ℝ}
    (hcap : Mt51a.maxModulus f r≤C*‖γ‖)
    (n : ℤ) (d : ℕ) (hd : 0<d) (β : ℝ) (s : Finset ℤ) :
    ∑ j ∈ s, ‖Analytic.normalizedCoefficient f r γ (n+(d:ℤ)*j)*character j β‖^2≤C^2 := by
  have hinj : Function.Injective (fun j : ℤ => n+(d:ℤ)*j) := by
    intro i j hij
    exact mul_left_cancel₀ (by exact_mod_cast hd.ne') (add_left_cancel hij)
  have hb := normalized_bessel hf hr hγ hcap (s.image (fun j => n+(d:ℤ)*j))
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at hb
  simpa only [norm_mul,norm_character,mul_one] using hb

/-- Actual coefficient approximations, including every datum needed to
recover the original entire-function norm bound. This structure carries
proofs of its fields; it does not assert that any such approximations exist. -/
structure EntireFourierApproximation (b : ℤ → ℂ) (C : ℝ) where
  function : ℕ → ℂ → ℂ
  entire : ∀ m, Differentiable ℂ (function m)
  radius : ℕ → ℝ
  radius_pos : ∀ m, 0<radius m
  normalizer : ℕ → ℂ
  normalizer_ne : ∀ m, normalizer m≠0
  cap : ∀ m, Mt51a.maxModulus (function m) (radius m)≤C*‖normalizer m‖
  lower : ℕ → ℤ
  step : ℕ → ℕ
  step_pos : ∀ m, 0<step m
  angle : ℕ → ℝ
  converges : ∀ j, Tendsto (fun m =>
    Analytic.normalizedCoefficient (function m) (radius m) (normalizer m)
      (lower m+(step m:ℤ)*j)*character j (angle m)) atTop (𝓝 (b j))

theorem EntireFourierApproximation.dualCap {b : ℤ → ℂ} {C : ℝ}
    (a : EntireFourierApproximation b C) : Fejer.DualCap b C := by
  apply Fejer.dualCap_of_tendsto _ a.converges
  intro m
  exact projected_coefficient_dualCap (a.entire m) (a.radius_pos m) (a.normalizer_ne m)
    (a.cap m) (a.lower m) (a.step m) (a.step_pos m) (a.angle m)

theorem EntireFourierApproximation.bessel {b : ℤ → ℂ} {C : ℝ}
    (a : EntireFourierApproximation b C) (s : Finset ℤ) :
    ∑ j ∈ s, ‖b j‖^2≤C^2 := by
  apply le_of_tendsto (tendsto_finsetSum s (fun j _ => (a.converges j).norm.pow 2))
  exact Filter.Eventually.of_forall (fun m => projected_bessel (a.entire m)
    (a.radius_pos m) (a.normalizer_ne m) (a.cap m) (a.lower m) (a.step m)
    (a.step_pos m) (a.angle m) s)

/-- The two tied coefficients and their two neighbors give the exact
quadratic curvature bound before any Gaussian-series convergence is used. -/
theorem four_mode_bound {w : Curvatures} {C : ℝ} {k : ℤ}
    (a : EntireFourierApproximation (coefficient w k) C) :
    2+‖w (k-1)‖^2+‖w k‖^2≤C^2 := by
  have h := a.bessel ({-1,0,1,2}:Finset ℤ)
  norm_num [coefficient,positiveProduct,negativeProduct] at h
  linarith

/-- All limiting curvatures automatically lie in a common disk strictly
inside the unit disk whenever the original cap is below sqrt(3). -/
theorem bounded_curvatures_of_approximations {w : Curvatures} {C : ℝ}
    (hC : C^2<3)
    (ha : ∀ k, Nonempty (EntireFourierApproximation (coefficient w k) C)) :
    0≤C^2-2 ∧ Real.sqrt (C^2-2)<1 ∧ boundedBy w (Real.sqrt (C^2-2)) := by
  have hh (k : ℤ) := four_mode_bound (Classical.choice (ha k))
  have hD : 0≤C^2-2 := by
    have h := hh 0
    nlinarith [sq_nonneg ‖w (-1)‖,sq_nonneg ‖w 0‖]
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (C^2-2)
  refine ⟨hD,by nlinarith,?_⟩
  intro k
  have h := hh k
  nlinarith [sq_nonneg ‖w (k-1)‖,norm_nonneg (w k)]

/-- Complete actual series cap transfer. Both the Gaussian radius and the
pointwise infinite-series bound are consequences of the approximations.
Zero curvature entries cause no division or limiting exception. -/
theorem profiles_capped_of_approximations {w : Curvatures} {C : ℝ}
    (hC : C^2<3)
    (ha : ∀ k, Nonempty (EntireFourierApproximation (coefficient w k) C)) :
    boundedBy w (Real.sqrt (C^2-2)) ∧ ∀ k x, ‖profile w k x‖≤C := by
  obtain ⟨hD,hR,hw⟩ := bounded_curvatures_of_approximations hC ha
  refine ⟨hw,fun k x => ?_⟩
  exact norm_profile_le_of_dualCap (Real.sqrt_nonneg _) hR hw k
    (Classical.choice (ha k)).dualCap x

end
end Erdos513.CurvatureBesselLimit
