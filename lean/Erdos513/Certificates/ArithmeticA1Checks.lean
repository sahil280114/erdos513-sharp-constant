import Erdos513.Certificates.ArithmeticA1Data

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA1Data
open ArithmeticRows ArithmeticA1Checker

theorem valid_rows (i : Fin 49) : ArithmeticA1.Valid (rows i) := by
  unfold ArithmeticA1.Valid
  fin_cases i <;> decide +kernel

theorem phase_domains (i : Fin 69) : 0 ≤ (rectangles i).tl ∧ (rectangles i).th ≤ 1 := by
  fin_cases i <;> decide +kernel

theorem all_lower_checks (i : Fin 69) :
    check exponent (readMoment (rowFor i)) (rectangles i) (roots i)=true := by
  fin_cases i <;> decide +kernel

theorem cover_checked : coverTree.check rectangles rootRectangle=true := by decide +kernel

end Erdos513.Certificates.ArithmeticA1Data
