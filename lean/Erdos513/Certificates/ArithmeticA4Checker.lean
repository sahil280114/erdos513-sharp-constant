/- Exact interval verification of the sector-sensitive A4 comparison. -/
import Erdos513.ArithmeticA4
import Erdos513.Certificates.ArithmeticA3Checker
import Erdos513.Certificates.ComplexCornerBound

namespace Erdos513.Certificates.ArithmeticA4Checker
open EndpointInterval ArithmeticRows ArithmeticPhaseIntervals ArithmeticSectorSupport
open ArithmeticA1Checker (Rectangle)
open ArithmeticA3Checker (capQ radiusQ factorBox normSum weightedNorm tailBox)
open scoped BigOperators

def leftQ (n : ℕ) : RationalComplex := (RationalComplex.chi (3/5)).pow (n*(n-1))
def rightQ (n : ℕ) : RationalComplex := (RationalComplex.chi 1).pow (n*(n-1))

@[simp] theorem leftQ_val (n : ℕ) : (leftQ n).val=ArithmeticA4.leftRay n := by
  simp [leftQ,ArithmeticA4.leftRay]
@[simp] theorem rightQ_val (n : ℕ) : (rightQ n).val=ArithmeticA4.rightRay n := by
  simp [rightQ,ArithmeticA4.rightRay]

def rotatedBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (b : Rectangle) (n : ℕ) : ComplexBox :=
  (((phaseBox E b.tl b.th).pow E n).mul E (factorBox E M (b.radial E) n)).conj.neg

def evaluate (E : ℕ) (M : ℕ → ℤ → ComplexBox) (b : Rectangle) (q : Fin 5 → ℤ) : Interval :=
  ArithmeticA3Checker.evaluate E M b q

def check (E : ℕ) (M : ℕ → ℤ → ComplexBox) (b : Rectangle) (q : Fin 5 → ℤ) : Bool :=
  ComplexCornerBound.check E (rotatedBox E M b 2) 0 (leftQ 2) (rightQ 2) (q 0) &&
  ComplexCornerBound.check E (rotatedBox E M b 3) 0 (leftQ 3) (rightQ 3) (q 1) &&
  ((factorBox E M (b.radial E) 4).normSq E).sqrtCheck E (q 2) &&
  ((factorBox E M (b.radial E) 5).normSq E).sqrtCheck E (q 3) &&
  ((factorBox E M (b.radial E) 6).normSq E).sqrtCheck E (q 4) &&
  decide (0 < (evaluate E M b q).lo)

theorem check_sound (E : ℕ) (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (hm : ∀ g : ℕ, g ≤ 1 → ∀ n : ℤ, -6 ≤ n → n ≤ 6 → (M g n).Encl E (m g n))
    (hconv : ∀ n : ℕ, n=2 ∨ n=3 →
      ConvexOn ℝ Set.univ (support 0 (ArithmeticA4.leftRay n) (ArithmeticA4.rightRay n)))
    (b : Rectangle) (q : Fin 5 → ℤ) (hc : check E M b q=true)
    (htl : 0 ≤ b.tl) (hth : b.th ≤ 1) (x t : ℝ) (hb : b.Contains x t) :
    ArithmeticA4.cap < ArithmeticA4.lower m x t := by
  simp only [check,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at hc
  obtain ⟨h2,h3,h4,h5,h6,hpos⟩ := hc
  have hx := ArithmeticA1Checker.radial_encl (E:=E) hb
  have hR : (Interval.rational E radiusQ).Encl E ArithmeticA4.radius := by
    simpa [radiusQ,ArithmeticA4.radius,ArithmeticA3.radius] using Interval.rational_encl E radiusQ
  have hp (n : ℕ) (hn : n ≤ 6) :
      (factorBox E M (b.radial E) n).Encl E (ArithmeticA3.factor m x n) :=
    ArithmeticA3Checker.factor_box_encl hx n
      (hm 0 (by omega) _ (by omega) (by omega)) (hm 0 (by omega) _ (by omega) (by omega))
      (hm 1 (by omega) _ (by omega) (by omega)) (hm 1 (by omega) _ (by omega) (by omega))
  have hr (n : ℕ) (hn : n ≤ 6) : (rotatedBox E M b n).Encl E
      (-star (chi t^n*ArithmeticA3.factor m x n)) :=
    ComplexBox.neg_encl (ComplexBox.conj_encl (ComplexBox.mul_encl
      (ComplexBox.pow_encl (phase_box_encl E b.tl b.th htl hth hb.2.2.1 hb.2.2.2) n) (hp n hn)))
  have hs2 := ComplexCornerBound.check_zero_encl E (rotatedBox E M b 2) (leftQ 2) (rightQ 2)
    (q 0) (by simpa using hconv 2 (Or.inl rfl)) h2 _ (hr 2 (by omega))
  have hs3 := ComplexCornerBound.check_zero_encl E (rotatedBox E M b 3) (leftQ 3) (rightQ 3)
    (q 1) (by simpa using hconv 3 (Or.inr rfl)) h3 _ (hr 3 (by omega))
  have hn2 : (Interval.sqrtEnclosure (q 0)).Encl E (ArithmeticA4.adverse m x t 2) := by
    simpa [ArithmeticA4.adverse] using hs2
  have hn3 : (Interval.sqrtEnclosure (q 1)).Encl E (ArithmeticA4.adverse m x t 3) := by
    simpa [ArithmeticA4.adverse] using hs3
  have hn4 : (Interval.sqrtEnclosure (q 2)).Encl E (ArithmeticA4.adverse m x t 4) := by
    simpa [ArithmeticA4.adverse] using ComplexBox.norm_encl_of_check (hp 4 (by omega)) h4
  have hn5 : (Interval.sqrtEnclosure (q 3)).Encl E (ArithmeticA4.adverse m x t 5) := by
    simpa [ArithmeticA4.adverse] using ComplexBox.norm_encl_of_check (hp 5 (by omega)) h5
  have hn6 : (Interval.sqrtEnclosure (q 4)).Encl E (ArithmeticA4.adverse m x t 6) := by
    simpa [ArithmeticA4.adverse] using ComplexBox.norm_encl_of_check (hp 6 (by omega)) h6
  have hnorm (k : Fin 5) : (Interval.sqrtEnclosure (q k)).Encl E
      (ArithmeticA4.adverse m x t (k.val+2)) := by
    fin_cases k <;> first | exact hn2 | exact hn3 | exact hn4 | exact hn5 | exact hn6
  have hw (k : Fin 5) : (weightedNorm E q k).Encl E
      (ArithmeticA4.radius^((k.val+1)*k.val/2)*ArithmeticA4.adverse m x t (k.val+2)) :=
    Interval.mul_encl (Interval.pow_encl hR _) (hnorm k)
  have hs := Interval.add_encl (Interval.add_encl (Interval.add_encl
    (Interval.add_encl (hw 0) (hw 1)) (hw 2)) (hw 3)) (hw 4)
  have hs' : (normSum E q).Encl E
      (∑ k : Fin 5, ArithmeticA4.radius^((k.val+1)*k.val/2)*ArithmeticA4.adverse m x t (k.val+2)) := by
    convert hs using 1 <;> first | rfl | (simp [Fin.sum_univ_succ]; ring)
  have hk := ComplexBox.add_encl
    (ComplexBox.add_encl (hm 0 (by omega) 0 (by omega) (by omega))
      (ComplexBox.smul_encl hR (hm 1 (by omega) 0 (by omega) (by omega))))
    (ComplexBox.mul_encl (phase_box_encl E b.tl b.th htl hth hb.2.2.1 hb.2.2.2) (hp 1 (by omega)))
  have hcap : (Interval.rational E capQ).Encl E ArithmeticA4.cap := by
    simpa [capQ,ArithmeticA4.cap,ArithmeticA3.cap] using Interval.rational_encl E capQ
  have hv : (evaluate E M b q).Encl E (ArithmeticA4.lower m x t-ArithmeticA4.cap) :=
    Interval.sub_encl (Interval.sub_encl (Interval.sub_encl hk.1 hs') (ArithmeticA3Checker.tail_box_encl E)) hcap
  have hl : (0:ℝ)<((evaluate E M b q).lo:ℝ)/(scale E:ℝ) :=
    div_pos (by exact_mod_cast hpos) (scale_real_pos E)
  have h := hl.trans_le hv.1
  linarith

end Erdos513.Certificates.ArithmeticA4Checker
