/-
Reflection of the genuine bilateral curvature profiles. It interchanges
the two outward product tails exactly, preserving all uniform profile caps.
Section11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureRadial

namespace Erdos513.CurvatureReflection

open CurvatureProfiles CurvatureLaurent CurvatureRadial

noncomputable section

def reflect (w : Curvatures) : Curvatures := fun j => w (-j-1)

theorem bounded_reflect {w : Curvatures} {R : ℝ} (hw : boundedBy w R) :
    boundedBy (reflect w) R := fun j => hw (-j-1)

theorem positiveProduct_reflect (w : Curvatures) (k : ℤ) (n : ℕ) :
    positiveProduct (reflect w) k n=negativeProduct w (-k) n := by
  unfold positiveProduct negativeProduct reflect
  apply Finset.prod_congr rfl
  intro j hj
  congr 2
  ring

theorem negativeProduct_reflect (w : Curvatures) (k : ℤ) (n : ℕ) :
    negativeProduct (reflect w) k n=positiveProduct w (-k) n := by
  unfold positiveProduct negativeProduct reflect
  apply Finset.prod_congr rfl
  intro j hj
  congr 2
  ring

theorem profile_reflect (w : Curvatures) (k : ℤ) (x : ℝ) :
    profile (reflect w) k x=profile w (-k) (-x) := by
  unfold profile
  apply tsum_congr
  intro n
  rw [profileTerm,profileTerm,positiveProduct_reflect,negativeProduct_reflect,neg_neg]
  ring

theorem profile_cap_reflect {w : Curvatures} {C : ℝ}
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) :
    ∀ k x, ‖profile (reflect w) k x‖ ≤ C := by
  intro k x
  rw [profile_reflect]
  exact hcap (-k) (-x)

theorem positive_reflect (w : Curvatures) (k : ℤ) (z : ℂ) :
    positive (reflect w) k z=negative w (-k) z := by
  simp only [positive,negative,powerSeries,positiveProduct_reflect]

theorem negative_reflect (w : Curvatures) (k : ℤ) (z : ℂ) :
    negative (reflect w) k z=positive w (-k) z := by
  simp only [positive,negative,powerSeries,negativeProduct_reflect]

/-- Dividing a reflected Laurent profile by its upper tied monomial is
exactly angular inversion of the original profile. -/
theorem leftOriented_reflect (w : Curvatures) (k : ℤ) {z : ℂ} (hz : z≠0) :
    leftOriented (reflect w) k z=laurent w (-k) z⁻¹ := by
  rw [leftOriented,laurent,laurent,positive_reflect,negative_reflect,inv_inv]
  field_simp
  ring

end
end Erdos513.CurvatureReflection
