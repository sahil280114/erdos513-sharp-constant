/- Complete fixed-radius two-circle arithmetic-window exclusion for the original A3 rows. -/
import Erdos513.Certificates.ArithmeticA3Data

namespace Erdos513.Certificates.ArithmeticA3
open ArithmeticA3Data

theorem exists_rows_lower_gt (x t : ℝ) (hx : x ∈ Set.Icc 0 (8/25))
    (ht : t ∈ Set.Icc 0 (3/5)) : ∃ r : List ArithmeticRows.Row,
      Erdos513.ArithmeticA3.Valid r ∧
      Erdos513.ArithmeticA3.cap < Erdos513.ArithmeticA3.rowLower r x t := by
  have hr : rootRectangle.Contains x t := by
    simpa [rootRectangle,ArithmeticA1Checker.Rectangle.Contains] using
      (show (0:ℝ) ≤ x ∧ x ≤ 8/25 ∧ 0 ≤ t ∧ t ≤ 3/5 from ⟨hx.1,hx.2,ht.1,ht.2⟩)
  obtain ⟨i,hi⟩ := coverTree.check_sound rectangles rootRectangle cover_checked x t hr
  exact ⟨(leaves i).data.rows,(leaves i).data.valid,(leaves i).lower_gt 80 x t hi⟩

end Erdos513.Certificates.ArithmeticA3
