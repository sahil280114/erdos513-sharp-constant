/- Complete sector-sensitive two-circle arithmetic-window exclusion for the original A4 rows. -/
import Erdos513.Certificates.ArithmeticA4Data

namespace Erdos513.Certificates.ArithmeticA4
open ArithmeticA4Data

theorem exists_rows_lower_gt (x t : ℝ) (hx : x ∈ Set.Icc 0 (1/10))
    (ht : t ∈ Set.Icc (3/5) 1) : ∃ r : List ArithmeticRows.Row,
      Erdos513.ArithmeticA4.Valid r ∧
      Erdos513.ArithmeticA4.cap < Erdos513.ArithmeticA4.rowLower r x t := by
  have hr : rootRectangle.Contains x t := by
    simpa [rootRectangle,ArithmeticA1Checker.Rectangle.Contains] using
      (show (0:ℝ) ≤ x ∧ x ≤ 1/10 ∧ 3/5 ≤ t ∧ t ≤ 1 from ⟨hx.1,hx.2,ht.1,ht.2⟩)
  obtain ⟨i,hi⟩ := coverTree.check_sound rectangles rootRectangle cover_checked x t hr
  exact ⟨(leaves i).data.rows,(leaves i).data.valid,(leaves i).lower_gt 80 x t hi⟩

end Erdos513.Certificates.ArithmeticA4
