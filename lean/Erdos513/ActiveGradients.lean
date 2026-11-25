/-
The active-angle gradient cancellation in Section12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The critical equations remain explicit hypotheses; all chain rules and the
nonzero parameter Jacobian are proved for the actual infinite theta functions.
-/
import Erdos513.Certificates.SpectralWeightInfinite
import Erdos513.Target

namespace Erdos513.ActiveGradients

noncomputable section

def arcTangent (t : ℝ) : ℂ :=
  ⟨4*t/(1+t^2)^2, 2*(1-t^2)/(1+t^2)^2⟩

theorem arc_hasDerivAt (t : ℝ) : HasDerivAt Theta.arc (arcTangent t) t := by
  have hd : (1+t^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hr := (((hasDerivAt_id t).pow 2).sub_const 1).div
    (((hasDerivAt_id t).pow 2).const_add 1) hd
  have hi := ((hasDerivAt_id t).const_mul 2).div
    (((hasDerivAt_id t).pow 2).const_add 1) hd
  have h := hr.ofReal_comp.add (hi.ofReal_comp.mul_const Complex.I)
  convert h using 1
  · funext s
    exact (Complex.re_add_im (Theta.arc s)).symm
  · apply Complex.ext <;> simp only [arcTangent,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,add_zero,sub_zero,mul_one,zero_add,
      Pi.pow_apply,id_eq]
    all_goals field_simp [hd]; ring

theorem parameter_jacobian (q t : ℝ) :
    (Theta.arc t).re*((q:ℂ)*arcTangent t).im-
      (Theta.arc t).im*((q:ℂ)*arcTangent t).re = -2*q/(1+t^2) := by
  have hd : (1+t^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  simp only [Theta.arc,arcTangent,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  field_simp [hd]
  ring

theorem parameter_jacobian_ne_zero {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
    (Theta.arc t).re*((q:ℂ)*arcTangent t).im-
      (Theta.arc t).im*((q:ℂ)*arcTangent t).re ≠ 0 := by
  rw [parameter_jacobian]
  exact div_ne_zero (mul_ne_zero (by norm_num) hq) (ne_of_gt (by positivity))

def complexGradient (w : ℂ) (y : ℝ) : ℂ :=
  2*star (RawSpectral.full .H w 1 y)*RawSpectral.full .U w 1 y

theorem complexGradient_re (w : ℂ) (y : ℝ) :
    (complexGradient w y).re = Certificates.SpectralWeight.gradient w y := by
  simp [complexGradient,Certificates.SpectralWeight.gradient,
    Certificates.SpectralWeight.realGradient,Certificates.Spectral.fullRaw,Complex.mul_re]
  ring

theorem raw_normSq_eq_squaredValue (q t y : ℝ) (hy : 0 ≤ y) :
    Complex.normSq (RawSpectral.full .H ((q:ℂ)*Theta.arc t) 1 y) =
      Theta.squaredValue q t y := by
  rw [RawCurvatureDerivative.full_H_eq_curvatureSeries,Complex.normSq_mul,
    Theta.curvatureSeries_eq_innerSeries]
  simp only [Complex.normSq_ofReal]
  unfold Theta.squaredValue
  calc
    _ = 4*(Real.sqrt y)^2*Complex.normSq (Theta.innerSeries q t y) := by ring
    _ = _ := by rw [Real.sq_sqrt hy]

theorem raw_H_q_hasDerivAt {q t y : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun Q : ℝ => RawSpectral.full .H ((Q:ℂ)*Theta.arc t) 1 y)
      (RawSpectral.full .U ((q:ℂ)*Theta.arc t) 1 y*Theta.arc t) q := by
  have hw : ‖(q:ℂ)*Theta.arc t‖ < 1 := by
    simpa [norm_mul,Complex.norm_real,abs_of_pos hq] using hq1
  have h := (RawCurvatureDerivative.full_H_hasDerivAt_curvature hw 1 y).comp q
    ((Complex.ofRealCLM.hasDerivAt).mul_const (Theta.arc t))
  simpa using! h

theorem raw_H_t_hasDerivAt {q t y : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun T : ℝ => RawSpectral.full .H ((q:ℂ)*Theta.arc T) 1 y)
      (RawSpectral.full .U ((q:ℂ)*Theta.arc t) 1 y*((q:ℂ)*arcTangent t)) t := by
  have hw : ‖(q:ℂ)*Theta.arc t‖ < 1 := by
    simpa [norm_mul,Complex.norm_real,abs_of_pos hq] using hq1
  exact (RawCurvatureDerivative.full_H_hasDerivAt_curvature hw 1 y).comp t
    ((arc_hasDerivAt t).const_mul (q:ℂ))

theorem squaredValue_q_derivative {q t y : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hy : 0 ≤ y) :
    deriv (fun Q => Theta.squaredValue Q t y) q =
      (complexGradient ((q:ℂ)*Theta.arc t) y*Theta.arc t).re := by
  have h := (Theta.hasDerivAt_normSq_real (raw_H_q_hasDerivAt (t:=t) (y:=y) hq hq1)).deriv
  have heq : (fun Q : ℝ => Complex.normSq (RawSpectral.full .H ((Q:ℂ)*Theta.arc t) 1 y)) =
      fun Q => Theta.squaredValue Q t y := by
    funext Q
    exact raw_normSq_eq_squaredValue Q t y hy
  rw [heq] at h
  rw [h]
  rw [show complexGradient ((q:ℂ)*Theta.arc t) y*Theta.arc t =
    (2:ℂ)*(RawSpectral.full .U ((q:ℂ)*Theta.arc t) 1 y*Theta.arc t*
      star (RawSpectral.full .H ((q:ℂ)*Theta.arc t) 1 y)) by unfold complexGradient; ring]
  simp

theorem squaredValue_t_derivative {q t y : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hy : 0 ≤ y) :
    deriv (fun T => Theta.squaredValue q T y) t =
      (complexGradient ((q:ℂ)*Theta.arc t) y*((q:ℂ)*arcTangent t)).re := by
  have h := (Theta.hasDerivAt_normSq_real (raw_H_t_hasDerivAt (t:=t) (y:=y) hq hq1)).deriv
  have heq : (fun T : ℝ => Complex.normSq (RawSpectral.full .H ((q:ℂ)*Theta.arc T) 1 y)) =
      fun T => Theta.squaredValue q T y := by
    funext T
    exact raw_normSq_eq_squaredValue q T y hy
  rw [heq] at h
  rw [h]
  rw [show complexGradient ((q:ℂ)*Theta.arc t) y*((q:ℂ)*arcTangent t) =
    (2:ℂ)*(RawSpectral.full .U ((q:ℂ)*Theta.arc t) 1 y*((q:ℂ)*arcTangent t)*
      star (RawSpectral.full .H ((q:ℂ)*Theta.arc t) 1 y)) by unfold complexGradient; ring]
  simp

/-- An invertible real change of the two perturbation directions preserves
collinearity of the two gradients. -/
theorem collinear_of_transformed (z₀ z₁ u v : ℂ)
    (hJ : u.re*v.im-u.im*v.re ≠ 0)
    (h : (z₀*u).re*(z₁*v).re=(z₀*v).re*(z₁*u).re) :
    z₀.re*z₁.im-z₀.im*z₁.re = 0 := by
  have hp : (z₀.re*z₁.im-z₀.im*z₁.re)*(u.re*v.im-u.im*v.re)=0 := by
    simp only [Complex.mul_re] at h
    linear_combination -h
  exact (mul_eq_zero.mp hp).resolve_right hJ

theorem critical_gradients_collinear {q t y : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hy : 0 ≤ y) (hcritical : Target.criticalEquations q t y) :
    let z₀ := complexGradient ((q:ℂ)*Theta.arc t) 1
    let z₁ := complexGradient ((q:ℂ)*Theta.arc t) y
    z₀.re*z₁.im-z₀.im*z₁.re = 0 := by
  dsimp only
  apply collinear_of_transformed _ _ (Theta.arc t) ((q:ℂ)*arcTangent t)
    (parameter_jacobian_ne_zero hq.ne' t)
  have h := hcritical.2.2
  rw [squaredValue_q_derivative (y:=1) hq hq1 (by norm_num),
    squaredValue_q_derivative (y:=y) hq hq1 hy,
    squaredValue_t_derivative (y:=1) hq hq1 (by norm_num),
    squaredValue_t_derivative (y:=y) hq hq1 hy] at h
  exact h

theorem weighted_complex_zero {z₀ z₁ : ℂ}
    (hd : z₀.re-z₁.re ≠ 0)
    (hc : z₀.re*z₁.im-z₀.im*z₁.re = 0) :
    ((-z₁.re/(z₀.re-z₁.re):ℝ):ℂ)*z₀+
      ((1-(-z₁.re/(z₀.re-z₁.re)):ℝ):ℂ)*z₁ = 0 := by
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.zero_re]
    field_simp [hd]
    ring
  · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.zero_im]
    field_simp [hd]
    linear_combination hc

/-- The weight certified by Section12 cancels both real curvature directions
when the actual theta critical equations hold. -/
theorem activeWeight_cancels_complexGradient {q t y : ℝ}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y) :
    let w := (q:ℂ)*Theta.arc t
    let weight := Certificates.SpectralWeight.activeWeight w y
    (weight:ℂ)*complexGradient w 1+(1-(weight:ℂ))*complexGradient w y = 0 := by
  obtain ⟨hq,ht,hy⟩ := hbox
  have hq0 : 0 < q := by linarith [hq.1]
  have hq1 : q < 1 := by linarith [hq.2]
  have hy0 : 0 ≤ y := by linarith [hy.1]
  have hg := Certificates.SpectralWeight.actual_weight_and_derivative_bounds q t y hq ht hy
  have hd : (complexGradient ((q:ℂ)*Theta.arc t) 1).re-
      (complexGradient ((q:ℂ)*Theta.arc t) y).re ≠ 0 := by
    rw [complexGradient_re,complexGradient_re]
    linarith [hg.1,hg.2.1]
  have h := weighted_complex_zero hd (critical_gradients_collinear hq0 hq1 hy0 hcritical)
  simpa [complexGradient_re,Certificates.SpectralWeight.activeWeight] using h

end
end Erdos513.ActiveGradients
