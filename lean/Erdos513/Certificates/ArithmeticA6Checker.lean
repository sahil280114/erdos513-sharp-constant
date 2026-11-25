/- Shared exact annular-support checker for Tables A6--A8. -/
import Erdos513.Certificates.ArithmeticA6Intervals

namespace Erdos513.Certificates.ArithmeticA6Checker
open EndpointInterval ArithmeticRows ArithmeticPhaseIntervals ArithmeticSectorSupport
open ArithmeticA1Checker (Rectangle)
open ArithmeticA5Intervals (capQ radiusQ tailBox radius_encl tail_box_encl)
open ArithmeticA6Intervals

def factorBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (X : Interval) (n : ℕ) : ComplexBox :=
  ArithmeticA5Intervals.factorBox E (collapseBox M) X n

theorem factor_box_encl {E : ℕ} {M : ℕ → ℤ → ComplexBox} {m : ℕ → ℤ → ℂ}
    {X : Interval} {x : ℝ} (hx : X.Encl E x) (n : ℕ) (hn : 1≤n) (hn' : n≤6)
    (hm : ∀ g : ℕ, g≤3 → (M g (-(n:ℤ))).Encl E (m g (-(n:ℤ))) ∧
      (M g n).Encl E (m g n)) :
    (factorBox E M X n).Encl E (ArithmeticA6.factor m x n) := by
  exact ArithmeticA5Intervals.factor_box_encl hx n hn hn' (fun g hg =>
    ⟨collapse_encl g hg _ (fun j hj => (hm j hj).1),
      collapse_encl g hg _ (fun j hj => (hm j hj).2)⟩)

def correctedBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (σ : ℚ) (b : Rectangle) (n : ℕ) : ComplexBox :=
  let raw := ((phaseBox E b.tl b.th).pow E n).mul E (factorBox E M (b.radial E) n)
  if n=2 then raw.add (ComplexBox.smul E (Interval.rational E (capQ*σ)) (correctionBox E)).neg else raw

def rotatedBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (σ : ℚ) (b : Rectangle) (n : ℕ) : ComplexBox :=
  (correctedBox E M σ b n).conj.neg

def meanBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) : ComplexBox :=
  ArithmeticA5Checker.meanBox E (collapseBox M)

def upperSum (q : Fin 5 → ℤ) : Interval :=
  ((((upperValue (q 0)).add (upperValue (q 1))).add
    (upperValue (q 2))).add (upperValue (q 3))).add (upperValue (q 4))

def evaluate (E : ℕ) (M : ℕ → ℤ → ComplexBox) (σ : ℚ) (b : Rectangle) (q : Fin 5 → ℤ) : Interval :=
  let known := (meanBox E M).add ((phaseBox E b.tl b.th).mul E (factorBox E M (b.radial E) 1))
  (((known.re.add (Interval.rational E (capQ*σ))).sub (upperSum q)).sub (tailBox E)).sub
    (Interval.rational E capQ)

def check (E : ℕ) (M : ℕ → ℤ → ComplexBox) (σ : ℚ) (b : Rectangle) (q : Fin 5 → ℤ) : Bool :=
  ComplexCornerBound.check E (rotatedBox E M σ b 2) (innerQ 2) (leftQ 2) (rightQ 2) (q 0) &&
  ComplexCornerBound.check E (rotatedBox E M σ b 3) (innerQ 3) (leftQ 3) (rightQ 3) (q 1) &&
  ComplexCornerBound.check E (rotatedBox E M σ b 4) (innerQ 4) (leftQ 4) (rightQ 4) (q 2) &&
  ((factorBox E M (b.radial E) 5).normSq E).sqrtCheck E (q 3) &&
  ((factorBox E M (b.radial E) 6).normSq E).sqrtCheck E (q 4) &&
  decide (0 < (evaluate E M σ b q).lo)

theorem corrected_box_encl (E : ℕ) (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (σ : ℚ) (b : Rectangle) (n : ℕ) (x t : ℝ)
    (hf : (factorBox E M (b.radial E) n).Encl E (ArithmeticA6.factor m x n))
    (hp : (phaseBox E b.tl b.th).Encl E (chi t)) :
    (correctedBox E M σ b n).Encl E (ArithmeticA6.correctedFactor m (σ:ℝ) x t n) := by
  have hr := ComplexBox.mul_encl (ComplexBox.pow_encl hp n) hf
  have hs : (Interval.rational E (capQ*σ)).Encl E (ArithmeticA6.cap*(σ:ℝ)) := by
    simpa [capQ,ArithmeticA6.cap,ArithmeticA5.cap,ArithmeticA3.cap] using Interval.rational_encl E (capQ*σ)
  have hc := ComplexBox.smul_encl hs (correction_box_encl E)
  by_cases hn : n=2
  · simpa [correctedBox,ArithmeticA6.correctedFactor,hn,sub_eq_add_neg] using
      ComplexBox.add_encl hr (ComplexBox.neg_encl hc)
  · simpa [correctedBox,ArithmeticA6.correctedFactor,hn] using hr

theorem check_sound (E : ℕ) (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (hm : ∀ g : ℕ, g≤3 → ∀ n : ℤ, -6≤n → n≤6 → (M g n).Encl E (m g n))
    (σ : ℚ) (b : Rectangle) (q : Fin 5 → ℤ) (hc : check E M σ b q=true)
    (htl : 0≤b.tl) (hth : b.th≤1) (x t : ℝ) (hb : b.Contains x t) :
    ArithmeticA6.cap<ArithmeticA6.lower m (σ:ℝ) x t := by
  simp only [check,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at hc
  obtain ⟨h2,h3,h4,h5,h6,hpos⟩ := hc
  have hx := ArithmeticA1Checker.radial_encl (E:=E) hb
  have hp (n : ℕ) (hn : 1≤n) (hn' : n≤6) :
      (factorBox E M (b.radial E) n).Encl E (ArithmeticA6.factor m x n) :=
    factor_box_encl hx n hn hn' (fun g hg =>
      ⟨hm g hg _ (by omega) (by omega),hm g hg _ (by omega) (by omega)⟩)
  have ht := phase_box_encl E b.tl b.th htl hth hb.2.2.1 hb.2.2.2
  have hr (n : ℕ) (hn : 1≤n) (hn' : n≤6) : (rotatedBox E M σ b n).Encl E
      (-star (ArithmeticA6.correctedFactor m (σ:ℝ) x t n)) :=
    ComplexBox.neg_encl (ComplexBox.conj_encl (corrected_box_encl E M m σ b n x t (hp n hn hn') ht))
  have hs2 := ComplexCornerBound.check_sound E (rotatedBox E M σ b 2) (innerQ 2)
    (leftQ 2) (rightQ 2) (q 0) (by simpa using rays_convex 2 (by omega) (by omega)) h2 _ (hr 2 (by omega) (by omega))
  have hs3 := ComplexCornerBound.check_sound E (rotatedBox E M σ b 3) (innerQ 3)
    (leftQ 3) (rightQ 3) (q 1) (by simpa using rays_convex 3 (by omega) (by omega)) h3 _ (hr 3 (by omega) (by omega))
  have hs4 := ComplexCornerBound.check_sound E (rotatedBox E M σ b 4) (innerQ 4)
    (leftQ 4) (rightQ 4) (q 2) (by simpa using rays_convex 4 (by omega) (by omega)) h4 _ (hr 4 (by omega) (by omega))
  have hn2 : ArithmeticA6.adverse m (σ:ℝ) x t 2≤(q 0:ℝ)/(scale E:ℝ) := by
    simpa [ArithmeticA6.adverse] using hs2
  have hn3 : ArithmeticA6.adverse m (σ:ℝ) x t 3≤(q 1:ℝ)/(scale E:ℝ) := by
    simpa [ArithmeticA6.adverse] using hs3
  have hn4 : ArithmeticA6.adverse m (σ:ℝ) x t 4≤(q 2:ℝ)/(scale E:ℝ) := by
    simpa [ArithmeticA6.adverse] using hs4
  have hn5 : ArithmeticA6.adverse m (σ:ℝ) x t 5≤(q 3:ℝ)/(scale E:ℝ) := by
    simpa [ArithmeticA6.adverse,Interval.sqrtEnclosure] using
      (ComplexBox.norm_encl_of_check (hp 5 (by omega) (by omega)) h5).2
  have hn6 : ArithmeticA6.adverse m (σ:ℝ) x t 6≤(q 4:ℝ)/(scale E:ℝ) := by
    simpa [ArithmeticA6.adverse,Interval.sqrtEnclosure] using
      (ComplexBox.norm_encl_of_check (hp 6 (by omega) (by omega)) h6).2
  have hnorm (k : Fin 5) : ArithmeticA6.adverse m (σ:ℝ) x t (k.val+2)≤(q k:ℝ)/(scale E:ℝ) := by
    fin_cases k <;> first | exact hn2 | exact hn3 | exact hn4 | exact hn5 | exact hn6
  have hsum : (∑ k : Fin 5, ArithmeticA6.adverse m (σ:ℝ) x t (k.val+2))≤
      ∑ k : Fin 5, (q k:ℝ)/(scale E:ℝ) := Finset.sum_le_sum (fun k _ => hnorm k)
  have hs := Interval.add_encl (Interval.add_encl (Interval.add_encl
    (Interval.add_encl (upperValue_encl E (q 0)) (upperValue_encl E (q 1)))
      (upperValue_encl E (q 2))) (upperValue_encl E (q 3))) (upperValue_encl E (q 4))
  have hs' : (upperSum q).Encl E (∑ k : Fin 5, (q k:ℝ)/(scale E:ℝ)) := by
    convert hs using 1 <;> first | rfl | (simp [Fin.sum_univ_succ]; ring)
  have hc (g : ℕ) (hg : g≤2) :
      (collapseBox M g 0).Encl E (ArithmeticA6.collapse m g 0) :=
    collapse_encl g hg 0 (fun j hj => hm j hj 0 (by omega) (by omega))
  have hmean := ComplexBox.add_encl
    (ComplexBox.add_encl (hc 0 (by omega)) (ComplexBox.smul_encl (radius_encl E) (hc 1 (by omega))))
    (ComplexBox.smul_encl (Interval.pow_encl (radius_encl E) 3) (hc 2 (by omega)))
  have hk := ComplexBox.add_encl hmean (ComplexBox.mul_encl ht (hp 1 (by omega) (by omega)))
  have hk' : ((meanBox E M).add ((phaseBox E b.tl b.th).mul E (factorBox E M (b.radial E) 1))).Encl E
      (ArithmeticA6.mean m+chi t*ArithmeticA6.factor m x 1) := by
    simpa [meanBox,ArithmeticA5Checker.meanBox,ArithmeticA6.mean,ArithmeticA5.mean] using hk
  have hcap : (Interval.rational E capQ).Encl E ArithmeticA6.cap := by
    simpa [capQ,ArithmeticA6.cap,ArithmeticA5.cap,ArithmeticA3.cap] using Interval.rational_encl E capQ
  have hmass : (Interval.rational E (capQ*σ)).Encl E (ArithmeticA6.cap*(σ:ℝ)) := by
    simpa [capQ,ArithmeticA6.cap,ArithmeticA5.cap,ArithmeticA3.cap] using Interval.rational_encl E (capQ*σ)
  have hv : (evaluate E M σ b q).Encl E
      ((ArithmeticA6.mean m+chi t*ArithmeticA6.factor m x 1).re+ArithmeticA6.cap*(σ:ℝ)-
        (∑ k : Fin 5, (q k:ℝ)/(scale E:ℝ))-ArithmeticA6.tail-ArithmeticA6.cap) :=
    Interval.sub_encl (Interval.sub_encl (Interval.sub_encl (Interval.add_encl hk'.1 hmass) hs')
      (tail_box_encl E)) hcap
  have hl : (0:ℝ)<((evaluate E M σ b q).lo:ℝ)/(scale E:ℝ) :=
    div_pos (by exact_mod_cast hpos) (scale_real_pos E)
  have h := hl.trans_le hv.1
  unfold ArithmeticA6.lower
  linarith

end Erdos513.Certificates.ArithmeticA6Checker
