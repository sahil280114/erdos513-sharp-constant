/- Direct exact interval verification of the actual two-circle A2 formula. -/
import Erdos513.ArithmeticA2
import Erdos513.Certificates.ArithmeticA1Checker

namespace Erdos513.Certificates.ArithmeticA2Checker
open EndpointInterval ArithmeticRows ArithmeticPhaseIntervals
open ArithmeticA1Checker (Rectangle)
open scoped BigOperators

def capQ : ℚ := 85459/50000

def factorBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (X : Interval) (n : ℕ) : ComplexBox :=
  (((ComplexBox.smul E (X.pow E (n-1)) (M 0 (-(n:ℤ)))).add
    (ComplexBox.smul E (X.pow E (2*n-1)) (M 0 n))).add (M 1 (-(n:ℤ)))).add
      (ComplexBox.smul E (X.pow E (3*n)) (M 1 n))

def tailDenominator (E : ℕ) (X : Interval) : Interval :=
  (Interval.ofInt E 1).sub (X.pow E 6)

def tailBox (E : ℕ) (X : Interval) : Interval :=
  (((Interval.ofInt E 1).add (X.pow E 21)).mul E (X.pow E 15)).div E (tailDenominator E X)

def weightedNorm (E : ℕ) (X : Interval) (q : Fin 5 → ℤ) (k : Fin 5) : Interval :=
  (X.pow E ((k.val+1)*k.val/2)).mul E (Interval.sqrtEnclosure (q k))

def normSum (E : ℕ) (X : Interval) (q : Fin 5 → ℤ) : Interval :=
  ((((weightedNorm E X q 0).add (weightedNorm E X q 1)).add (weightedNorm E X q 2)).add
    (weightedNorm E X q 3)).add (weightedNorm E X q 4)

def evaluate (E : ℕ) (M : ℕ → ℤ → ComplexBox) (b : Rectangle) (q : Fin 5 → ℤ) : Interval :=
  let X := b.radial E
  let known := ((M 0 0).add (ComplexBox.smul E X (M 1 0))).add
    ((phaseBox E b.tl b.th).mul E (factorBox E M X 1))
  ((known.re.sub (normSum E X q)).sub (tailBox E X)).sub (Interval.rational E capQ)

def check (E : ℕ) (M : ℕ → ℤ → ComplexBox) (b : Rectangle) (q : Fin 5 → ℤ) : Bool :=
  decide (0 < (tailDenominator E (b.radial E)).lo) &&
  ((factorBox E M (b.radial E) 2).normSq E).sqrtCheck E (q 0) &&
  ((factorBox E M (b.radial E) 3).normSq E).sqrtCheck E (q 1) &&
  ((factorBox E M (b.radial E) 4).normSq E).sqrtCheck E (q 2) &&
  ((factorBox E M (b.radial E) 5).normSq E).sqrtCheck E (q 3) &&
  ((factorBox E M (b.radial E) 6).normSq E).sqrtCheck E (q 4) &&
  decide (0 < (evaluate E M b q).lo)

theorem factor_box_encl {E : ℕ} {M : ℕ → ℤ → ComplexBox} {m : ℕ → ℤ → ℂ}
    {X : Interval} {x : ℝ} (hx : X.Encl E x) (n : ℕ)
    (h0n : (M 0 (-(n:ℤ))).Encl E (m 0 (-(n:ℤ))))
    (h0p : (M 0 n).Encl E (m 0 n))
    (h1n : (M 1 (-(n:ℤ))).Encl E (m 1 (-(n:ℤ))))
    (h1p : (M 1 n).Encl E (m 1 n)) :
    (factorBox E M X n).Encl E (ArithmeticA2.factor m x n) := by
  have h := ComplexBox.add_encl (ComplexBox.add_encl (ComplexBox.add_encl
    (ComplexBox.smul_encl (Interval.pow_encl hx (n-1)) h0n)
    (ComplexBox.smul_encl (Interval.pow_encl hx (2*n-1)) h0p)) h1n)
    (ComplexBox.smul_encl (Interval.pow_encl hx (3*n)) h1p)
  simpa [factorBox,ArithmeticA2.factor] using h

theorem tail_box_encl {E : ℕ} {X : Interval} {x : ℝ} (hx : X.Encl E x)
    (hd : 0<(tailDenominator E X).lo) : (tailBox E X).Encl E (ArithmeticA2.tail x) := by
  have h1 : (Interval.ofInt E 1).Encl E (1:ℝ) := by simpa using Interval.ofInt_encl E 1
  exact Interval.div_encl (Interval.mul_encl (Interval.add_encl h1 (Interval.pow_encl hx 21))
    (Interval.pow_encl hx 15)) (Interval.sub_encl h1 (Interval.pow_encl hx 6)) hd

theorem check_sound (E : ℕ) (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (hm : ∀ g : ℕ, g ≤ 1 → ∀ n : ℤ, -6 ≤ n → n ≤ 6 → (M g n).Encl E (m g n))
    (b : Rectangle) (q : Fin 5 → ℤ) (hc : check E M b q=true)
    (htl : 0 ≤ b.tl) (hth : b.th ≤ 1) (x t : ℝ) (hb : b.Contains x t) :
    ArithmeticA2.cap < ArithmeticA2.lower m x t := by
  simp only [check,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at hc
  obtain ⟨hd,h2,h3,h4,h5,h6,hpos⟩ := hc
  have hx := ArithmeticA1Checker.radial_encl (E:=E) hb
  have hp (n : ℕ) (hn : n ≤ 6) :
      (factorBox E M (b.radial E) n).Encl E (ArithmeticA2.factor m x n) :=
    factor_box_encl hx n (hm 0 (by omega) _ (by omega) (by omega))
      (hm 0 (by omega) _ (by omega) (by omega))
      (hm 1 (by omega) _ (by omega) (by omega)) (hm 1 (by omega) _ (by omega) (by omega))
  have hn2 := ComplexBox.norm_encl_of_check (hp 2 (by omega)) h2
  have hn3 := ComplexBox.norm_encl_of_check (hp 3 (by omega)) h3
  have hn4 := ComplexBox.norm_encl_of_check (hp 4 (by omega)) h4
  have hn5 := ComplexBox.norm_encl_of_check (hp 5 (by omega)) h5
  have hn6 := ComplexBox.norm_encl_of_check (hp 6 (by omega)) h6
  have hnorm (k : Fin 5) : (Interval.sqrtEnclosure (q k)).Encl E
      ‖ArithmeticA2.factor m x (k.val+2)‖ := by
    fin_cases k <;> first | exact hn2 | exact hn3 | exact hn4 | exact hn5 | exact hn6
  have hw (k : Fin 5) : (weightedNorm E (b.radial E) q k).Encl E
      (x^((k.val+1)*k.val/2)*‖ArithmeticA2.factor m x (k.val+2)‖) :=
    Interval.mul_encl (Interval.pow_encl hx _) (hnorm k)
  have hs := Interval.add_encl (Interval.add_encl (Interval.add_encl
    (Interval.add_encl (hw 0) (hw 1)) (hw 2)) (hw 3)) (hw 4)
  have hs' : (normSum E (b.radial E) q).Encl E
      (∑ k : Fin 5, x^((k.val+1)*k.val/2)*‖ArithmeticA2.factor m x (k.val+2)‖) := by
    convert hs using 1 <;> first | rfl | (simp [Fin.sum_univ_succ]; ring)
  have hk := ComplexBox.add_encl
    (ComplexBox.add_encl (hm 0 (by omega) 0 (by omega) (by omega))
      (ComplexBox.smul_encl hx (hm 1 (by omega) 0 (by omega) (by omega))))
    (ComplexBox.mul_encl (phase_box_encl E b.tl b.th htl hth hb.2.2.1 hb.2.2.2) (hp 1 (by omega)))
  have hcap : (Interval.rational E capQ).Encl E ArithmeticA2.cap := by
    simpa [capQ,ArithmeticA2.cap] using Interval.rational_encl E capQ
  have hv : (evaluate E M b q).Encl E (ArithmeticA2.lower m x t-ArithmeticA2.cap) :=
    Interval.sub_encl (Interval.sub_encl (Interval.sub_encl hk.1 hs') (tail_box_encl hx hd)) hcap
  have hl : (0:ℝ)<((evaluate E M b q).lo:ℝ)/(scale E:ℝ) :=
    div_pos (by exact_mod_cast hpos) (scale_real_pos E)
  have h := hl.trans_le hv.1
  linarith

end Erdos513.Certificates.ArithmeticA2Checker
