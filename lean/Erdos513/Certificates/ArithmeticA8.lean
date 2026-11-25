/- Complete original A8 exclusion, with actual row semantics. -/
import Erdos513.Certificates.ArithmeticA8Data

namespace Erdos513.Certificates.ArithmeticA8
open ArithmeticA8Data

theorem exists_rows_lower_gt_0 (x t : ℝ) (h : root0.Contains x t) :
    ∃ rows : List ArithmeticRows.Row, Erdos513.ArithmeticA6.Valid rows ∧
      Erdos513.ArithmeticA6.cap<Erdos513.ArithmeticA6.rowLower rows x t := by
  obtain ⟨i,hi⟩ := cover0.check_sound rectangles root0 cover0_checked x t h
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows 80,(leaves i).lower_gt 80 x t hi⟩

theorem exists_rows_lower_gt_1 (x t : ℝ) (h : root1.Contains x t) :
    ∃ rows : List ArithmeticRows.Row, Erdos513.ArithmeticA6.Valid rows ∧
      Erdos513.ArithmeticA6.cap<Erdos513.ArithmeticA6.rowLower rows x t := by
  obtain ⟨i,hi⟩ := cover1.check_sound rectangles root1 cover1_checked x t h
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows 80,(leaves i).lower_gt 80 x t hi⟩

theorem exists_rows_lower_gt_2 (x t : ℝ) (h : root2.Contains x t) :
    ∃ rows : List ArithmeticRows.Row, Erdos513.ArithmeticA6.Valid rows ∧
      Erdos513.ArithmeticA6.cap<Erdos513.ArithmeticA6.rowLower rows x t := by
  obtain ⟨i,hi⟩ := cover2.check_sound rectangles root2 cover2_checked x t h
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows 80,(leaves i).lower_gt 80 x t hi⟩

end Erdos513.Certificates.ArithmeticA8
