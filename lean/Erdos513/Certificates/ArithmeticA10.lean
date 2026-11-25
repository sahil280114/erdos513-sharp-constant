/- Complete original A10 exclusion, with actual row semantics. -/
import Erdos513.Certificates.ArithmeticA10Part0Data
import Erdos513.Certificates.ArithmeticA10Part1Data
import Erdos513.Certificates.ArithmeticA10Part2Data

namespace Erdos513.Certificates.ArithmeticA10

section
open ArithmeticA10Part0Data

theorem exists_rows_lower_gt_0 (x t : ℝ) (h : root.Contains x t) :
    ∃ rows : List ArithmeticRows.Row, Erdos513.ArithmeticWindow.Valid window rows ∧
      Erdos513.ArithmeticWindow.cap<Erdos513.ArithmeticWindow.rowLower window rows x t := by
  obtain ⟨i,hi⟩ := cover.check_sound rectangles root cover_checked x t h
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows 80 window,
    (leaves i).lower_gt 80 window window_geometry x t hi⟩

end

section
open ArithmeticA10Part1Data

theorem exists_rows_lower_gt_1 (x t : ℝ) (h : root.Contains x t) :
    ∃ rows : List ArithmeticRows.Row, Erdos513.ArithmeticWindow.Valid window rows ∧
      Erdos513.ArithmeticWindow.cap<Erdos513.ArithmeticWindow.rowLower window rows x t := by
  obtain ⟨i,hi⟩ := cover.check_sound rectangles root cover_checked x t h
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows 80 window,
    (leaves i).lower_gt 80 window window_geometry x t hi⟩

end

section
open ArithmeticA10Part2Data

theorem exists_rows_lower_gt_2 (x t : ℝ) (h : root.Contains x t) :
    ∃ rows : List ArithmeticRows.Row, Erdos513.ArithmeticWindow.Valid window rows ∧
      Erdos513.ArithmeticWindow.cap<Erdos513.ArithmeticWindow.rowLower window rows x t := by
  obtain ⟨i,hi⟩ := cover.check_sound rectangles root cover_checked x t h
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows 80 window,
    (leaves i).lower_gt 80 window window_geometry x t hi⟩

end

end Erdos513.Certificates.ArithmeticA10
