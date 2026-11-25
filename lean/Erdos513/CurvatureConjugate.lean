/- Conjugation of the actual curvature products and infinite profiles.
Section11 symmetries, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.CurvatureProfiles

namespace Erdos513.CurvatureConjugate

open CurvatureProfiles
noncomputable section

def conjugate (w : Curvatures) : Curvatures := fun j => (starRingEnd ℂ) (w j)

theorem norm_conjugate (w : Curvatures) (j : ℤ) : ‖conjugate w j‖=‖w j‖ := by
  simp [conjugate]

theorem bounded_conjugate {w : Curvatures} {R : ℝ} (hw : boundedBy w R) :
    boundedBy (conjugate w) R := by intro j; rw [norm_conjugate]; exact hw j

theorem positiveProduct_conjugate (w : Curvatures) (k : ℤ) (n : ℕ) :
    positiveProduct (conjugate w) k n=(starRingEnd ℂ) (positiveProduct w k n) := by
  simp [positiveProduct,conjugate,map_prod,map_pow]

theorem negativeProduct_conjugate (w : Curvatures) (k : ℤ) (n : ℕ) :
    negativeProduct (conjugate w) k n=(starRingEnd ℂ) (negativeProduct w k n) := by
  simp [negativeProduct,conjugate,map_prod,map_pow]

theorem phase_conjugate (n : ℕ) (x : ℝ) :
    (starRingEnd ℂ) (phase n x)=phase n (-x) := by
  simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,Complex.ofReal_neg]
  congr 1
  ring

theorem profile_conjugate (w : Curvatures) (k : ℤ) (x : ℝ) :
    profile (conjugate w) k x=(starRingEnd ℂ) (profile w k (-x)) := by
  simp only [profile,Complex.conj_tsum]
  apply tsum_congr
  intro n
  simp only [profileTerm,positiveProduct_conjugate,negativeProduct_conjugate,
    map_add,map_mul,phase_conjugate,neg_neg]

theorem profile_cap_conjugate {w : Curvatures} {C : ℝ}
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) :
    ∀ k x, ‖profile (conjugate w) k x‖ ≤ C := by
  intro k x
  rw [profile_conjugate]
  simpa using hcap k (-x)

end
end Erdos513.CurvatureConjugate
