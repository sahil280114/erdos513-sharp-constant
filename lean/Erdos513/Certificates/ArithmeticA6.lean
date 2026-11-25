/- Complete original A6 exclusion, with actual row semantics. -/
import Erdos513.Certificates.ArithmeticA6Data

namespace Erdos513.Certificates.ArithmeticA6
open ArithmeticA6Data

theorem exists_rows_lower_gt_0 (x t : ℝ) (h : root0.Contains x t) :
    ∃ rows : List ArithmeticRows.Row, Erdos513.ArithmeticA6.Valid rows ∧
      Erdos513.ArithmeticA6.cap<Erdos513.ArithmeticA6.rowLower rows x t := by
  obtain ⟨i,hi⟩ := cover0.check_sound rectangles root0 cover0_checked x t h
  exact ⟨(leaves i).data.rows,(leaves i).valid_rows 80,(leaves i).lower_gt 80 x t hi⟩

end Erdos513.Certificates.ArithmeticA6
