/-
The actual reflected average of two adjacent normalized bilateral profiles.
Its coefficient products and all ordinary virtual-circle caps are proved
from the production Laurent functions. Section11, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureReflection
import Erdos513.CurvatureVirtualTwo

namespace Erdos513.CurvatureSymmetric

open CurvatureProfiles CurvatureLaurent CurvatureRadial CurvatureReflection
open CurvatureKnotTransport

noncomputable section

def outwardMean (w : Curvatures) (k : ℤ) (n : ℕ) : ℂ :=
  (negativeProduct w (k-1) n+positiveProduct w k n)/2

def outwardSeries (w : Curvatures) (k : ℤ) (z : ℂ) : ℂ :=
  (negative w (k-1) z+positive w k z)/2

def symmetric (w : Curvatures) (k : ℤ) (ξ z : ℂ) : ℂ :=
  (leftOriented w (k-1) (ξ⁻¹*z)+
    leftOriented (reflect w) (-k) (ξ⁻¹*z))/2

def virtualSymmetric (w : Curvatures) (k : ℤ) (ξ : ℂ)
    (R : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (R:ℂ)^Theta.triangular n*symmetric w k ξ ((R:ℂ)^n*z)

theorem outwardMean_zero (w : Curvatures) (k : ℤ) : outwardMean w k 0=1 := by
  simp [outwardMean,negativeProduct,positiveProduct]

theorem norm_outwardMean_le {w : Curvatures} {R : ℝ}
    (hR : 0 ≤ R) (hw : boundedBy w R) (k : ℤ) (n : ℕ) :
    ‖outwardMean w k n‖ ≤ R^Theta.triangular n := by
  rw [outwardMean,norm_div,Complex.norm_ofNat]
  have h := norm_add_le (negativeProduct w (k-1) n) (positiveProduct w k n)
  have h0 := norm_negativeProduct_le hR hw (k-1) n
  have h1 := norm_positiveProduct_le hR hw k n
  linarith

theorem outwardSeries_eq_powerSeries {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (z : ℂ) :
    outwardSeries w k z=powerSeries (outwardMean w k) z := by
  rw [outwardSeries,negative,positive,powerSeries,powerSeries,
    ← Summable.tsum_add (summable_negative hR hR1 hw (k-1) z)
      (summable_positive hR hR1 hw k z),← tsum_div_const]
  unfold powerSeries
  apply tsum_congr
  intro n
  simp only [outwardMean]
  ring

/-- The second component is the genuine adjacent knot reflected in angle. -/
theorem symmetric_eq_adjacent (w : Curvatures) (k : ℤ) {ξ z : ℂ}
    (hξ : ξ≠0) (hz : z≠0) :
    symmetric w k ξ z=
      (leftOriented w (k-1) (ξ⁻¹*z)+laurent w k (ξ/z))/2 := by
  rw [symmetric,leftOriented_reflect w (-k) (mul_ne_zero (inv_ne_zero hξ) hz),neg_neg]
  congr 2
  congr 1
  field_simp

/-- Exact reflected-series formula, retaining both actual outward tails.
The relation w(k-1)=x*xi^2 includes x=0 without division by that curvature. -/
theorem symmetric_formula {w : Curvatures} {R x : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    {ξ z : ℂ} (hξ : ξ≠0) (hz : z≠0) (hu : w (k-1)=(x:ℂ)*ξ^2) :
    symmetric w k ξ z=1+
      ((x:ℂ)*ξ*z)*outwardSeries w k ((x:ℂ)*ξ*z)+
      (ξ/z)*outwardSeries w k (ξ/z) := by
  have hwr := bounded_reflect hw
  have h1 := positive_recurrence hR hR1 hw (k-1) (ξ⁻¹*z)
  have h2 := positive_recurrence hR hR1 hwr (-k) (ξ⁻¹*z)
  have he : reflect w (-k)=w (k-1) := by simp [reflect]
  have ha : w (k-1)*(ξ⁻¹*z)=(x:ℂ)*ξ*z := by rw [hu]; field_simp
  have hb : (ξ⁻¹*z)⁻¹=ξ/z := by field_simp
  have hc : -(-k+1)=k-1 := by ring
  simp only [sub_add_cancel,ha] at h1
  rw [he,ha,positive_reflect w (-k+1),hc] at h2
  rw [symmetric,leftOriented,leftOriented,laurent,laurent,h1,h2,
    negative_reflect,neg_neg,hb,outwardSeries,outwardSeries]
  field_simp
  ring

theorem virtualSymmetric_eq_mean (w : Curvatures) (k : ℤ) (ξ : ℂ)
    (R : ℝ) (n : ℕ) (z : ℂ) :
    virtualSymmetric w k ξ R n z=
      (virtualLeft w (k-1) R n (ξ⁻¹*z)+
        virtualLeft (reflect w) (-k) R n (ξ⁻¹*z))/2 := by
  unfold virtualSymmetric symmetric virtualLeft
  have he : ξ⁻¹*((R:ℂ)^n*z)=(R:ℂ)^n*(ξ⁻¹*z) := by ring
  rw [he]
  ring

/-- Every ordinary row evaluates the full reflected average below the cap. -/
theorem norm_virtualSymmetric_le {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ) (n : ℕ)
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) :
    ‖virtualSymmetric w k ξ R n z‖ ≤ C := by
  have he : ‖ξ⁻¹*z‖=1 := by simp [norm_mul,norm_inv,hξ,hz]
  have h0 := norm_virtualLeft_le hR hR1 hw hcap (k-1) n he
  have h1 := norm_virtualLeft_le hR hR1 (bounded_reflect hw)
    (profile_cap_reflect hcap) (-k) n he
  rw [virtualSymmetric_eq_mean,norm_div,Complex.norm_ofNat]
  have hh := norm_add_le (virtualLeft w (k-1) R n (ξ⁻¹*z))
    (virtualLeft (reflect w) (-k) R n (ξ⁻¹*z))
  linarith

end
end Erdos513.CurvatureSymmetric
