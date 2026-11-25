/- The four actual unit anchors for the three-knot surrogate comparisons.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 8.
Prepared with AI assistance. -/
import Erdos513.ThreeKnotDuality

namespace Erdos513.ThreeKnotAnchors
open Complex MixedTransport ThreeKnotTransport ThreeKnotProfiles
noncomputable section

def known {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (j : ℤ) : Bool :=
  decide (j=-(a.gap k:ℤ) ∨ j=0 ∨ j=(a.gap (k+1):ℤ) ∨
    j=(a.gap (k+1):ℤ)+(a.gap (k+2):ℤ))

theorem norm_coefficient_at_anchor {f : ℂ → ℂ} (a : Knots f) (k l m : ℕ)
    (hm : Mt51a.IsMax f (a.radius (k+l)) (a.index m)) :
    ‖coefficient f (a.radius (k+l)) (a.index (k+1))
      ((a.index m:ℤ)-(a.index (k+1):ℤ))‖=1 := by
  rw [anchor_unit (a.radius_pos (k+l)) hm]
  exact norm_phase hm.1

/-- All four exposed coefficients have unit magnitude at their chosen pivot. -/
theorem norm_pivot_of_known {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (j : ℤ)
    (hj : known a k j=true) : ‖knotCoefficients a k j (pivot (a.gap (k+1)) j)‖=1 := by
  simp only [known,decide_eq_true_eq] at hj
  have hE : (0:ℤ)<a.gap (k+1) := by exact_mod_cast a.gap_pos (k+1)
  have hF : (0:ℤ)<a.gap (k+2) := by exact_mod_cast a.gap_pos (k+2)
  rcases hj with rfl|rfl|rfl|rfl
  · have hd : -(a.gap k:ℤ)≤0 := by omega
    simp only [pivot,if_pos hd]
    have h := norm_coefficient_at_anchor a k 0 k (by simpa using a.lower_active k)
    simpa [knotCoefficients,a.gap_cast,neg_sub] using h
  · simp only [pivot,le_refl,if_true]
    have h := norm_coefficient_at_anchor a k 0 (k+1) (by simpa using a.upper_active k)
    simpa [knotCoefficients] using h
  · simp only [pivot,not_le.mpr hE,if_false,le_refl,if_true]
    have h := norm_coefficient_at_anchor a k 1 (k+2) (by simpa [Nat.add_assoc] using a.upper_active (k+1))
    simpa [knotCoefficients,a.gap_cast,Nat.add_assoc] using h
  · have h0 : ¬(a.gap (k+1):ℤ)+(a.gap (k+2):ℤ)≤0 := by omega
    have h1 : ¬(a.gap (k+1):ℤ)+(a.gap (k+2):ℤ)≤a.gap (k+1) := by omega
    simp only [pivot,h0,h1,if_false]
    have he : (a.gap (k+1):ℤ)+(a.gap (k+2):ℤ)=
        (a.index (k+3):ℤ)-(a.index (k+1):ℤ) := by
      rw [a.gap_cast (k+1),a.gap_cast (k+2)]
      norm_num [Nat.add_assoc]
    rw [he]
    exact norm_coefficient_at_anchor a k 2 (k+3) (by simpa [Nat.add_assoc] using a.upper_active (k+2))

def canonicalPhase {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (j : ℤ) : ℂ :=
  if known a k j then knotCoefficients a k j (pivot (a.gap (k+1)) j) else 1

theorem norm_canonicalPhase {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (j : ℤ) :
    ‖canonicalPhase a k j‖=1 := by
  by_cases hj : known a k j=true
  · simpa [canonicalPhase,hj] using norm_pivot_of_known a k j hj
  · simp [canonicalPhase,hj]

end
end Erdos513.ThreeKnotAnchors
