/- Complete two-strip exclusion for the corrected three-circle A5 rows. -/
import Erdos513.Certificates.ArithmeticA5Data

namespace Erdos513.Certificates.ArithmeticA5
open ArithmeticA5Data

theorem exists_rows_lower_gt_radial (x t : ℝ) (hx : x∈Set.Icc (1/10) (3/20))
    (ht : t∈Set.Icc (3/5) 1) : ∃ r : List ArithmeticRows.Row,
      Erdos513.ArithmeticA5.Valid r ∧
      Erdos513.ArithmeticA5.cap<Erdos513.ArithmeticA5.rowLower r x t := by
  have hr : radialRectangle.Contains x t := by
    simpa [radialRectangle,ArithmeticA1Checker.Rectangle.Contains] using
      (show (1/10:ℝ)≤x ∧ x≤3/20 ∧ 3/5≤t ∧ t≤1 from ⟨hx.1,hx.2,ht.1,ht.2⟩)
  obtain ⟨i,hi⟩ := radialCover.check_sound rectangles radialRectangle radial_cover_checked x t hr
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows 80,(leaves i).lower_gt 80 x t hi⟩

theorem exists_rows_lower_gt_phase (x t : ℝ) (hx : x∈Set.Icc (3/20) (8/25))
    (ht : t∈Set.Icc (19/25) 1) : ∃ r : List ArithmeticRows.Row,
      Erdos513.ArithmeticA5.Valid r ∧
      Erdos513.ArithmeticA5.cap<Erdos513.ArithmeticA5.rowLower r x t := by
  have hr : phaseRectangle.Contains x t := by
    simpa [phaseRectangle,ArithmeticA1Checker.Rectangle.Contains] using
      (show (3/20:ℝ)≤x ∧ x≤8/25 ∧ 19/25≤t ∧ t≤1 from ⟨hx.1,hx.2,ht.1,ht.2⟩)
  obtain ⟨i,hi⟩ := phaseCover.check_sound rectangles phaseRectangle phase_cover_checked x t hr
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows 80,(leaves i).lower_gt 80 x t hi⟩

theorem exists_rows_lower_gt (x t : ℝ)
    (h : (x∈Set.Icc (1/10) (3/20) ∧ t∈Set.Icc (3/5) 1) ∨
      (x∈Set.Icc (3/20) (8/25) ∧ t∈Set.Icc (19/25) 1)) :
    ∃ r : List ArithmeticRows.Row, Erdos513.ArithmeticA5.Valid r ∧
      Erdos513.ArithmeticA5.cap<Erdos513.ArithmeticA5.rowLower r x t := by
  rcases h with ⟨hx,ht⟩ | ⟨hx,ht⟩
  · exact exists_rows_lower_gt_radial x t hx ht
  · exact exists_rows_lower_gt_phase x t hx ht

end Erdos513.Certificates.ArithmeticA5
