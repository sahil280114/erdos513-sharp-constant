/- Certified actual-row moment tables and sector-sensitive leaves for A4. -/
import Erdos513.Certificates.ArithmeticA4Checker
import Erdos513.Certificates.ArithmeticA2Certificate
import Erdos513.ArithmeticSectorSupport

namespace Erdos513.Certificates.ArithmeticA4Certificate
open ArithmeticA1Checker ArithmeticSectorSupport
open ArithmeticA2Certificate (MomentData)

theorem rays_convex (n : ℕ) (hn : n=2 ∨ n=3) :
    ConvexOn ℝ Set.univ (support 0 (ArithmeticA4.leftRay n) (ArithmeticA4.rightRay n)) := by
  have hl : ‖ArithmeticA4.leftRay n‖=1 := by simp [ArithmeticA4.leftRay,norm_pow,ArithmeticRows.norm_chi]
  have hr : ‖ArithmeticA4.rightRay n‖=1 := by simp [ArithmeticA4.rightRay,norm_pow,ArithmeticRows.norm_chi]
  have hc : 0<cross (ArithmeticA4.leftRay n) (ArithmeticA4.rightRay n) := by
    rw [← ArithmeticA4Checker.leftQ_val,← ArithmeticA4Checker.rightQ_val,← RationalComplex.cross_cast]
    have hq : (0:ℚ)<RationalComplex.cross (ArithmeticA4Checker.leftQ n) (ArithmeticA4Checker.rightQ n) := by
      rcases hn with rfl | rfl <;> decide +kernel
    exact_mod_cast hq
  exact convexOn_support (by norm_num) hl hr hc

structure Leaf (E : ℕ) where
  rectangle : Rectangle
  data : MomentData E
  roots : Fin 5 → ℤ
  phase_lower : 0 ≤ rectangle.tl
  phase_upper : rectangle.th ≤ 1
  accepted : ArithmeticA4Checker.check E (data.read E) rectangle roots=true

theorem Leaf.lower_gt (E : ℕ) (leaf : Leaf E) (x t : ℝ) (h : leaf.rectangle.Contains x t) :
    Erdos513.ArithmeticA4.cap < Erdos513.ArithmeticA4.rowLower leaf.data.rows x t :=
  ArithmeticA4Checker.check_sound E (leaf.data.read E) (ArithmeticRows.moment leaf.data.rows)
    (leaf.data.read_encl E) rays_convex leaf.rectangle leaf.roots leaf.accepted
      leaf.phase_lower leaf.phase_upper x t h

end Erdos513.Certificates.ArithmeticA4Certificate
