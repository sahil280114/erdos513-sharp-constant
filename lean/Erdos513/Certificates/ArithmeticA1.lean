/- Complete A1 exclusion with actual positive angular rows and exact moments. -/
import Erdos513.Certificates.ArithmeticA1MomentChecks
import Erdos513.Certificates.ArithmeticA1Checks
import Mathlib.Data.List.GetD

namespace Erdos513.Certificates.ArithmeticA1
open ArithmeticA1Data ArithmeticRowsIntervals EndpointInterval

theorem read_moment_encl (i : Fin 49) (n : ℤ) (hn0 : -6 ≤ n) (hn1 : n ≤ 6) :
    (readMoment i n).Encl exponent (ArithmeticRows.moment (rows i) 0 n) := by
  unfold readMoment
  rw [← all_moments_checked i]
  have hidx : (n+6).toNat < (expectedMoments i).length := by
    simp only [expectedMoments,List.length_map,List.length_range]
    omega
  rw [List.getD_eq_getElem _ _ hidx]
  simp only [expectedMoments,List.getElem_map,List.getElem_range]
  have he : (((n+6).toNat:ℤ)-6)=n := by omega
  rw [he]
  exact moment_box_encl exponent (rows i) 0 n (valid_rows i).1

theorem lower_gt_in_rectangle (i : Fin 69) (x t : ℝ)
    (h : (rectangles i).Contains x t) :
    Erdos513.ArithmeticA1.cap < Erdos513.ArithmeticA1.rowLower (rows (rowFor i)) x t :=
  ArithmeticA1Checker.check_sound exponent (readMoment (rowFor i))
    (ArithmeticRows.moment (rows (rowFor i)) 0) (read_moment_encl (rowFor i))
    (rectangles i) (roots i) (all_lower_checks i) (phase_domains i).1 (phase_domains i).2 x t h

/-- The whole first source window is excluded by actual positive angular
row combinations. Numerical bounds and full coverage are kernel-checked. -/
theorem exists_rows_lower_gt (x t : ℝ) (hx : x ∈ Set.Icc (17/25) (481/500))
    (ht : t ∈ Set.Icc 0 1) : ∃ r : List ArithmeticRows.Row,
      Erdos513.ArithmeticA1.Valid r ∧
      Erdos513.ArithmeticA1.cap < Erdos513.ArithmeticA1.rowLower r x t := by
  have hr : rootRectangle.Contains x t := by
    simpa [rootRectangle,ArithmeticA1Checker.Rectangle.Contains] using
      (show (17/25:ℝ) ≤ x ∧ x ≤ 481/500 ∧ 0 ≤ t ∧ t ≤ 1 from ⟨hx.1,hx.2,ht.1,ht.2⟩)
  obtain ⟨i,hi⟩ := coverTree.check_sound rectangles rootRectangle cover_checked x t hr
  exact ⟨rows (rowFor i),valid_rows (rowFor i),lower_gt_in_rectangle i x t hi⟩

end Erdos513.Certificates.ArithmeticA1
