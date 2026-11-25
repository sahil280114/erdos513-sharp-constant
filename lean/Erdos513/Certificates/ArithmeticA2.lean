/- Complete two-circle arithmetic-window exclusion for the original A2 rows. -/
import Erdos513.Certificates.ArithmeticA2Data

namespace Erdos513.Certificates.ArithmeticA2
open ArithmeticA2Data

theorem exists_rows_lower_gt (x t : ℝ) (hx : x ∈ Set.Icc (8/25) (17/25))
    (ht : t ∈ Set.Icc 0 1) : ∃ r : List ArithmeticRows.Row,
      Erdos513.ArithmeticA2.Valid r ∧
      Erdos513.ArithmeticA2.cap < Erdos513.ArithmeticA2.rowLower r x t := by
  have hr : rootRectangle.Contains x t := by
    simpa [rootRectangle,ArithmeticA1Checker.Rectangle.Contains] using
      (show (8/25:ℝ) ≤ x ∧ x ≤ 17/25 ∧ 0 ≤ t ∧ t ≤ 1 from ⟨hx.1,hx.2,ht.1,ht.2⟩)
  obtain ⟨i,hi⟩ := coverTree.check_sound rectangles rootRectangle cover_checked x t hr
  exact ⟨(leaves i).data.rows,(leaves i).data.valid,(leaves i).lower_gt 80 x t hi⟩

end Erdos513.Certificates.ArithmeticA2
