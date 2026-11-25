/- Proof-carrying actual moments, masses, and corrected-circle leaves. -/
import Erdos513.Certificates.ArithmeticA5Checker

namespace Erdos513.Certificates.ArithmeticA5Certificate
open ArithmeticA1Checker ArithmeticGroupedMoments

structure Leaf (E : ℕ) where
  rectangle : Rectangle
  data : MomentData E 3
  roots : Fin 5 → ℤ
  phase_lower : 0≤rectangle.tl
  phase_upper : rectangle.th≤1
  accepted : ArithmeticA5Checker.check E (data.read E 3) (data.readMass E 3 2) rectangle roots=true

theorem Leaf.valid_rows (E : ℕ) (leaf : Leaf E) : Erdos513.ArithmeticA5.Valid leaf.data.rows := by
  refine ⟨leaf.data.valid.1,?_⟩
  intro r hr
  have h := leaf.data.valid.2 r hr
  omega

theorem Leaf.lower_gt (E : ℕ) (leaf : Leaf E) (x t : ℝ) (h : leaf.rectangle.Contains x t) :
    Erdos513.ArithmeticA5.cap < Erdos513.ArithmeticA5.rowLower leaf.data.rows x t := by
  have h' := ArithmeticA5Checker.check_sound E (leaf.data.read E 3) (ArithmeticRows.moment leaf.data.rows)
    (fun g hg n hn hn' => leaf.data.read_encl E 3 g (by omega) n (by omega) (by omega))
    (leaf.data.readMass E 3 2) leaf.rectangle leaf.roots leaf.accepted
      leaf.phase_lower leaf.phase_upper x t h
  simpa only [Erdos513.ArithmeticA5.rowLower,leaf.data.readMass_eq E 3 2 (by omega)] using h'

end Erdos513.Certificates.ArithmeticA5Certificate
