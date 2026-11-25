/- Shared annular-sector interval ingredients for A6--A8. -/
import Erdos513.ArithmeticA6
import Erdos513.Certificates.ArithmeticA5Checker

namespace Erdos513.Certificates.ArithmeticA6Intervals
open EndpointInterval ArithmeticSectorSupport

def collapseBox (M : ℕ → ℤ → ComplexBox) (g : ℕ) (n : ℤ) : ComplexBox :=
  if g=2 then (M 2 n).add (M 3 n) else M g n

theorem collapse_encl {E : ℕ} {M : ℕ → ℤ → ComplexBox} {m : ℕ → ℤ → ℂ}
    (g : ℕ) (hg : g≤2) (n : ℤ) (hm : ∀ g : ℕ, g≤3 → (M g n).Encl E (m g n)) :
    (collapseBox M g n).Encl E (ArithmeticA6.collapse m g n) := by
  by_cases h : g=2
  · simpa [collapseBox,ArithmeticA6.collapse,h] using
      ComplexBox.add_encl (hm 2 (by omega)) (hm 3 (by omega))
  · simpa [collapseBox,ArithmeticA6.collapse,h] using hm g (by omega)

def leftQ (n : ℕ) : RationalComplex := (RationalComplex.chi (3/5)).pow (n*(n-1))
def rightQ (n : ℕ) : RationalComplex := (RationalComplex.chi (19/25)).pow (n*(n-1))
def innerQ (n : ℕ) : ℚ := (15/32)^(ArithmeticA5.triangular (n-1))

@[simp] theorem leftQ_val (n : ℕ) : (leftQ n).val=ArithmeticA6.leftRay n := by
  simp [leftQ,ArithmeticA6.leftRay]
@[simp] theorem rightQ_val (n : ℕ) : (rightQ n).val=ArithmeticA6.rightRay n := by
  simp [rightQ,ArithmeticA6.rightRay]
@[simp] theorem innerQ_cast (n : ℕ) : (innerQ n:ℝ)=ArithmeticA6.innerRadius n := by
  simp [innerQ,ArithmeticA6.innerRadius]

theorem rays_convex (n : ℕ) (hn : 2≤n) (hn' : n≤4) :
    ConvexOn ℝ Set.univ (support (ArithmeticA6.innerRadius n) (ArithmeticA6.leftRay n) (ArithmeticA6.rightRay n)) := by
  have hl : ‖ArithmeticA6.leftRay n‖=1 := by simp [ArithmeticA6.leftRay,norm_pow,ArithmeticRows.norm_chi]
  have hr : ‖ArithmeticA6.rightRay n‖=1 := by simp [ArithmeticA6.rightRay,norm_pow,ArithmeticRows.norm_chi]
  have hc : 0<cross (ArithmeticA6.leftRay n) (ArithmeticA6.rightRay n) := by
    rw [← leftQ_val,← rightQ_val,← RationalComplex.cross_cast]
    have hq : (0:ℚ)<RationalComplex.cross (leftQ n) (rightQ n) := by
      interval_cases n <;> decide +kernel
    exact_mod_cast hq
  have hρ : ArithmeticA6.innerRadius n∈Set.Icc 0 1 := by
    unfold ArithmeticA6.innerRadius
    exact ⟨pow_nonneg (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩
  exact convexOn_support hρ hl hr hc

theorem correctionDirection_eq : ArithmeticA6.correctionDirection=(⟨-2023/2727,-5780/8181⟩:ℂ) := by
  apply Complex.ext <;>
    norm_num [ArithmeticA6.correctionDirection,ArithmeticA6.leftRay,ArithmeticA6.rightRay,
      ArithmeticRows.chi,ArithmeticSectorSupport.dot_eq,pow_succ,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply]

def correctionBox (E : ℕ) : ComplexBox := ComplexBox.rational E (-2023/2727) (-5780/8181)

theorem correction_box_encl (E : ℕ) : (correctionBox E).Encl E ArithmeticA6.correctionDirection := by
  rw [correctionDirection_eq]
  simpa [correctionBox] using ComplexBox.rational_encl E (-2023/2727) (-5780/8181)

def upperValue (q : ℤ) : Interval := ⟨q,q⟩

theorem upperValue_encl (E : ℕ) (q : ℤ) :
    (upperValue q).Encl E ((q:ℝ)/(scale E:ℝ)) := ⟨le_rfl,le_rfl⟩

end Erdos513.Certificates.ArithmeticA6Intervals
