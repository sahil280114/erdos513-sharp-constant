/- Certified actual-row moment tables and leaves for Table A3. -/
import Erdos513.Certificates.ArithmeticA3Checker
import Erdos513.Certificates.ArithmeticA2Certificate

namespace Erdos513.Certificates.ArithmeticA3Certificate
open ArithmeticA1Checker
open ArithmeticA2Certificate (MomentData)

structure Leaf (E : ℕ) where
  rectangle : Rectangle
  data : MomentData E
  roots : Fin 5 → ℤ
  phase_lower : 0 ≤ rectangle.tl
  phase_upper : rectangle.th ≤ 1
  accepted : ArithmeticA3Checker.check E (data.read E) rectangle roots=true

theorem Leaf.lower_gt (E : ℕ) (leaf : Leaf E) (x t : ℝ) (h : leaf.rectangle.Contains x t) :
    Erdos513.ArithmeticA3.cap < Erdos513.ArithmeticA3.rowLower leaf.data.rows x t :=
  ArithmeticA3Checker.check_sound E (leaf.data.read E) (ArithmeticRows.moment leaf.data.rows)
    (leaf.data.read_encl E) leaf.rectangle leaf.roots leaf.accepted
      leaf.phase_lower leaf.phase_upper x t h

end Erdos513.Certificates.ArithmeticA3Certificate
