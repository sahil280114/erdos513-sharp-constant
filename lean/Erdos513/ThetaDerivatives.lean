/-
First derivative identities for the actual infinite theta expression.
These connect analytic derivatives in the target to the real and imaginary
products enclosed by the manuscript's interval computations.
-/
import Erdos513.ThetaAngularAnalytic

namespace Erdos513.Theta

theorem hasDerivAt_normSq_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u => Complex.normSq (f u))
      (2 * (f' * star (f x)).re) x := by
  have hr : HasDerivAt (fun u => (f u).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hi : HasDerivAt (fun u => (f u).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have h := (hr.mul hr).add (hi.mul hi)
  convert h using 1
  · rfl
  · change 2 * (f'.re * (f x).re - f'.im * (-(f x).im)) =
      f'.re * (f x).re + (f x).re * f'.re + (f'.im * (f x).im + (f x).im * f'.im)
    ring

theorem deriv_squaredValue_q (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    deriv (fun Q => squaredValue Q t y) q =
      8 * y * (deriv (fun Q => innerSeries Q t y) q * star (innerSeries q t y)).re := by
  have h := (hasDerivAt_normSq_real
    (differentiableAt_innerSeries_q q t y hq hq1).hasDerivAt).const_mul (4 * y)
  calc
    deriv (fun Q => squaredValue Q t y) q =
        (4 * y) * (2 * (deriv (fun Q => innerSeries Q t y) q *
          star (innerSeries q t y)).re) := h.deriv
    _ = _ := by ring

theorem deriv_squaredValue_t (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    deriv (fun T => squaredValue q T y) t =
      8 * y * (deriv (fun T => innerSeries q T y) t * star (innerSeries q t y)).re := by
  have h := (hasDerivAt_normSq_real
    (differentiableAt_innerSeries_t q t y hq hq1).hasDerivAt).const_mul (4 * y)
  calc
    deriv (fun T => squaredValue q T y) t =
        (4 * y) * (2 * (deriv (fun T => innerSeries q T y) t *
          star (innerSeries q t y)).re) := h.deriv
    _ = _ := by ring

theorem deriv_squaredValue_y (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    deriv (squaredValue q t) y = 4 * Complex.normSq (innerSeries q t y) +
      8 * y * (deriv (innerSeries q t) y * star (innerSeries q t y)).re := by
  have h := ((hasDerivAt_id y).const_mul 4).mul
    (hasDerivAt_normSq_real (differentiableAt_innerSeries_y q t y hq hq1).hasDerivAt)
  calc
    deriv (squaredValue q t) y = (4 * 1) * Complex.normSq (innerSeries q t y) +
        (4 * y) * (2 * (deriv (innerSeries q t) y * star (innerSeries q t y)).re) := h.deriv
    _ = _ := by ring

end Erdos513.Theta
