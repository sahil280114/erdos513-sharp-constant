/- Exact lower verifier for the corrected depth-two row comparison. -/
import Erdos513.Certificates.ArithmeticA5Intervals

namespace Erdos513.Certificates.ArithmeticA5Checker
open EndpointInterval ArithmeticRows ArithmeticPhaseIntervals ArithmeticSectorSupport
open ArithmeticA1Checker (Rectangle)
open ArithmeticA5Intervals

def correctedBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (σ : ℚ) (b : Rectangle) (n : ℕ) : ComplexBox :=
  let raw := ((phaseBox E b.tl b.th).pow E n).mul E (factorBox E M (b.radial E) n)
  if n=2 then raw.add (ComplexBox.smul E (Interval.rational E (capQ*σ)) (correctionBox E)).neg else raw

def rotatedBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (σ : ℚ) (b : Rectangle) (n : ℕ) : ComplexBox :=
  (correctedBox E M σ b n).conj.neg

def meanBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) : ComplexBox :=
  let R := Interval.rational E radiusQ
  ((M 0 0).add (ComplexBox.smul E R (M 1 0))).add (ComplexBox.smul E (R.pow E 3) (M 2 0))

def normSum (q : Fin 5 → ℤ) : Interval :=
  ((((Interval.sqrtEnclosure (q 0)).add (Interval.sqrtEnclosure (q 1))).add
    (Interval.sqrtEnclosure (q 2))).add (Interval.sqrtEnclosure (q 3))).add (Interval.sqrtEnclosure (q 4))

def evaluate (E : ℕ) (M : ℕ → ℤ → ComplexBox) (σ : ℚ) (b : Rectangle) (q : Fin 5 → ℤ) : Interval :=
  let known := (meanBox E M).add ((phaseBox E b.tl b.th).mul E (factorBox E M (b.radial E) 1))
  (((known.re.add (Interval.rational E (capQ*(1-slackQ)*σ))).sub (normSum q)).sub (tailBox E)).sub
    (Interval.rational E capQ)

def check (E : ℕ) (M : ℕ → ℤ → ComplexBox) (σ : ℚ) (b : Rectangle) (q : Fin 5 → ℤ) : Bool :=
  ComplexCornerBound.check E (rotatedBox E M σ b 2) 0 (ArithmeticA4Checker.leftQ 2) (ArithmeticA4Checker.rightQ 2) (q 0) &&
  ComplexCornerBound.check E (rotatedBox E M σ b 3) 0 (ArithmeticA4Checker.leftQ 3) (ArithmeticA4Checker.rightQ 3) (q 1) &&
  ((factorBox E M (b.radial E) 4).normSq E).sqrtCheck E (q 2) &&
  ((factorBox E M (b.radial E) 5).normSq E).sqrtCheck E (q 3) &&
  ((factorBox E M (b.radial E) 6).normSq E).sqrtCheck E (q 4) &&
  decide (0 < (evaluate E M σ b q).lo)

theorem corrected_box_encl (E : ℕ) (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (σ : ℚ) (b : Rectangle) (n : ℕ) (x t : ℝ)
    (hf : (factorBox E M (b.radial E) n).Encl E (ArithmeticA5.factor m x n))
    (hp : (phaseBox E b.tl b.th).Encl E (chi t)) :
    (correctedBox E M σ b n).Encl E (ArithmeticA5.correctedFactor m (σ:ℝ) x t n) := by
  have hr := ComplexBox.mul_encl (ComplexBox.pow_encl hp n) hf
  have hs : (Interval.rational E (capQ*σ)).Encl E (ArithmeticA5.cap*(σ:ℝ)) := by
    simpa [capQ,ArithmeticA5.cap,ArithmeticA3.cap] using Interval.rational_encl E (capQ*σ)
  have hc := ComplexBox.smul_encl hs (correction_box_encl E)
  by_cases hn : n=2
  · simpa [correctedBox,ArithmeticA5.correctedFactor,hn,sub_eq_add_neg] using
      ComplexBox.add_encl hr (ComplexBox.neg_encl hc)
  · simpa [correctedBox,ArithmeticA5.correctedFactor,hn] using hr

theorem check_sound (E : ℕ) (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (hm : ∀ g : ℕ, g ≤ 2 → ∀ n : ℤ, -6 ≤ n → n ≤ 6 → (M g n).Encl E (m g n))
    (σ : ℚ) (b : Rectangle) (q : Fin 5 → ℤ) (hc : check E M σ b q=true)
    (htl : 0 ≤ b.tl) (hth : b.th ≤ 1) (x t : ℝ) (hb : b.Contains x t) :
    ArithmeticA5.cap < ArithmeticA5.lower m (σ:ℝ) x t := by
  simp only [check,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at hc
  obtain ⟨h2,h3,h4,h5,h6,hpos⟩ := hc
  have hx := ArithmeticA1Checker.radial_encl (E:=E) hb
  have hp (n : ℕ) (hn : 1≤n) (hn' : n≤6) :
      (factorBox E M (b.radial E) n).Encl E (ArithmeticA5.factor m x n) :=
    factor_box_encl hx n hn hn' (fun g hg =>
      ⟨hm g hg _ (by omega) (by omega),hm g hg _ (by omega) (by omega)⟩)
  have ht := phase_box_encl E b.tl b.th htl hth hb.2.2.1 hb.2.2.2
  have hr (n : ℕ) (hn : 1≤n) (hn' : n≤6) : (rotatedBox E M σ b n).Encl E
      (-star (ArithmeticA5.correctedFactor m (σ:ℝ) x t n)) :=
    ComplexBox.neg_encl (ComplexBox.conj_encl (corrected_box_encl E M m σ b n x t (hp n hn hn') ht))
  have hs2 := ComplexCornerBound.check_zero_encl E (rotatedBox E M σ b 2)
    (ArithmeticA4Checker.leftQ 2) (ArithmeticA4Checker.rightQ 2) (q 0)
    (by simpa using ArithmeticA4Certificate.rays_convex 2 (Or.inl rfl)) h2 _ (hr 2 (by omega) (by omega))
  have hs3 := ComplexCornerBound.check_zero_encl E (rotatedBox E M σ b 3)
    (ArithmeticA4Checker.leftQ 3) (ArithmeticA4Checker.rightQ 3) (q 1)
    (by simpa using ArithmeticA4Certificate.rays_convex 3 (Or.inr rfl)) h3 _ (hr 3 (by omega) (by omega))
  have hn2 : (Interval.sqrtEnclosure (q 0)).Encl E (ArithmeticA5.adverse m (σ:ℝ) x t 2) := by
    simpa [ArithmeticA5.adverse] using hs2
  have hn3 : (Interval.sqrtEnclosure (q 1)).Encl E (ArithmeticA5.adverse m (σ:ℝ) x t 3) := by
    simpa [ArithmeticA5.adverse] using hs3
  have hn4 : (Interval.sqrtEnclosure (q 2)).Encl E (ArithmeticA5.adverse m (σ:ℝ) x t 4) := by
    simpa [ArithmeticA5.adverse] using ComplexBox.norm_encl_of_check (hp 4 (by omega) (by omega)) h4
  have hn5 : (Interval.sqrtEnclosure (q 3)).Encl E (ArithmeticA5.adverse m (σ:ℝ) x t 5) := by
    simpa [ArithmeticA5.adverse] using ComplexBox.norm_encl_of_check (hp 5 (by omega) (by omega)) h5
  have hn6 : (Interval.sqrtEnclosure (q 4)).Encl E (ArithmeticA5.adverse m (σ:ℝ) x t 6) := by
    simpa [ArithmeticA5.adverse] using ComplexBox.norm_encl_of_check (hp 6 (by omega) (by omega)) h6
  have hnorm (k : Fin 5) : (Interval.sqrtEnclosure (q k)).Encl E
      (ArithmeticA5.adverse m (σ:ℝ) x t (k.val+2)) := by
    fin_cases k <;> first | exact hn2 | exact hn3 | exact hn4 | exact hn5 | exact hn6
  have hs := Interval.add_encl (Interval.add_encl (Interval.add_encl
    (Interval.add_encl (hnorm 0) (hnorm 1)) (hnorm 2)) (hnorm 3)) (hnorm 4)
  have hs' : (normSum q).Encl E (∑ k : Fin 5, ArithmeticA5.adverse m (σ:ℝ) x t (k.val+2)) := by
    convert hs using 1 <;> first | rfl | (simp [Fin.sum_univ_succ]; ring)
  have hmean := ComplexBox.add_encl
    (ComplexBox.add_encl (hm 0 (by omega) 0 (by omega) (by omega))
      (ComplexBox.smul_encl (radius_encl E) (hm 1 (by omega) 0 (by omega) (by omega))))
    (ComplexBox.smul_encl (Interval.pow_encl (radius_encl E) 3) (hm 2 (by omega) 0 (by omega) (by omega)))
  have hk := ComplexBox.add_encl hmean (ComplexBox.mul_encl ht (hp 1 (by omega) (by omega)))
  have hk' : ((meanBox E M).add ((phaseBox E b.tl b.th).mul E (factorBox E M (b.radial E) 1))).Encl E
      (ArithmeticA5.mean m+chi t*ArithmeticA5.factor m x 1) := by
    simpa [meanBox,ArithmeticA5.mean] using hk
  have hcap : (Interval.rational E capQ).Encl E ArithmeticA5.cap := by
    simpa [capQ,ArithmeticA5.cap,ArithmeticA3.cap] using Interval.rational_encl E capQ
  have hslack : (Interval.rational E (capQ*(1-slackQ)*σ)).Encl E
      (ArithmeticA5.cap*(1-ArithmeticA5.slack)*(σ:ℝ)) := by
    simpa [capQ,slackQ,ArithmeticA5.cap,ArithmeticA3.cap,ArithmeticA5.slack] using
      Interval.rational_encl E (capQ*(1-slackQ)*σ)
  have hv : (evaluate E M σ b q).Encl E (ArithmeticA5.lower m (σ:ℝ) x t-ArithmeticA5.cap) :=
    Interval.sub_encl (Interval.sub_encl (Interval.sub_encl (Interval.add_encl hk'.1 hslack) hs')
      (tail_box_encl E)) hcap
  have hl : (0:ℝ)<((evaluate E M σ b q).lo:ℝ)/(scale E:ℝ) :=
    div_pos (by exact_mod_cast hpos) (scale_real_pos E)
  have h := hl.trans_le hv.1
  linarith

end Erdos513.Certificates.ArithmeticA5Checker
