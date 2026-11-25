/- Direct interval proof of the actual A1 moment lower expression. -/
import Erdos513.ArithmeticA1
import Erdos513.Certificates.ArithmeticRowsIntervals
import Erdos513.Certificates.ArithmeticPhaseIntervals

namespace Erdos513.Certificates.ArithmeticA1Checker
open EndpointInterval ArithmeticRows ArithmeticPhaseIntervals
open scoped BigOperators

def capQ : ℚ := 171/100
def energyQ : ℚ := capQ^2-2
def pairQ : ℚ := energyQ/2
def tailQ : ℚ := 2*pairQ^9/(1-pairQ^3)

structure Rectangle where
  xl : ℚ
  xh : ℚ
  tl : ℚ
  th : ℚ
  deriving Repr, Inhabited, DecidableEq

def Rectangle.Contains (b : Rectangle) (x t : ℝ) : Prop :=
  (b.xl:ℝ) ≤ x ∧ x ≤ (b.xh:ℝ) ∧ (b.tl:ℝ) ≤ t ∧ t ≤ (b.th:ℝ)

def Rectangle.radial (E : ℕ) (b : Rectangle) : Interval :=
  ⟨(Interval.rational E b.xl).lo,(Interval.rational E b.xh).hi⟩

def pairBox (E : ℕ) (M : ℤ → ComplexBox) (x : Interval) (n : ℕ) : ComplexBox :=
  (M (-(n:ℤ))).add (ComplexBox.smul E (x.pow E n) (M n))

def rhoInput (E : ℕ) (b : Rectangle) : Interval :=
  (Interval.rational E energyQ).sub ((b.radial E).square E)

def weightedNorm (E : ℕ) (q : Fin 6 → ℤ) (n : Fin 5) : Interval :=
  (Interval.rational E (pairQ^((n.val+1)^2/4))).mul E (Interval.sqrtEnclosure (q n.succ))

def normSum (E : ℕ) (q : Fin 6 → ℤ) : Interval :=
  ((((weightedNorm E q 0).add (weightedNorm E q 1)).add (weightedNorm E q 2)).add
    (weightedNorm E q 3)).add (weightedNorm E q 4)

def evaluate (E : ℕ) (M : ℤ → ComplexBox) (b : Rectangle) (q : Fin 6 → ℤ) : Interval :=
  let known := (M 0).add ((phaseBox E b.tl b.th).mul E (pairBox E M (b.radial E) 1))
  let rho := Interval.sqrtEnclosure (q 0)
  ((known.re.sub (rho.mul E (normSum E q))).sub
    (rho.mul E (Interval.rational E tailQ))).sub (Interval.rational E capQ)

def check (E : ℕ) (M : ℤ → ComplexBox) (b : Rectangle) (q : Fin 6 → ℤ) : Bool :=
  (rhoInput E b).sqrtCheck E (q 0) &&
  ((pairBox E M (b.radial E) 2).normSq E).sqrtCheck E (q 1) &&
  ((pairBox E M (b.radial E) 3).normSq E).sqrtCheck E (q 2) &&
  ((pairBox E M (b.radial E) 4).normSq E).sqrtCheck E (q 3) &&
  ((pairBox E M (b.radial E) 5).normSq E).sqrtCheck E (q 4) &&
  ((pairBox E M (b.radial E) 6).normSq E).sqrtCheck E (q 5) &&
  decide (0 < (evaluate E M b q).lo)

theorem capQ_cast : (capQ:ℝ)=ArithmeticA1.cap := by norm_num [capQ,ArithmeticA1.cap]
theorem energyQ_cast : (energyQ:ℝ)=ArithmeticA1.energy := by
  norm_num [energyQ,capQ,ArithmeticA1.energy,ArithmeticA1.cap]
theorem pairQ_cast : (pairQ:ℝ)=ArithmeticA1.pairCap := by
  norm_num [pairQ,energyQ,capQ,ArithmeticA1.pairCap,ArithmeticA1.energy,ArithmeticA1.cap]
theorem tailQ_cast : (tailQ:ℝ)=2*ArithmeticA1.pairCap^9/(1-ArithmeticA1.pairCap^3) := by
  norm_num [tailQ,pairQ,energyQ,capQ,ArithmeticA1.pairCap,ArithmeticA1.energy,ArithmeticA1.cap]

theorem radial_encl {E : ℕ} {b : Rectangle} {x t : ℝ} (hb : b.Contains x t) :
    (b.radial E).Encl E x :=
  ⟨(Interval.rational_encl E b.xl).1.trans hb.1,hb.2.1.trans (Interval.rational_encl E b.xh).2⟩

theorem pair_box_encl {E : ℕ} {M : ℤ → ComplexBox} {m : ℤ → ℂ}
    {X : Interval} {x : ℝ} (hx : X.Encl E x) (n : ℕ)
    (hn : (M (-(n:ℤ))).Encl E (m (-(n:ℤ))))
    (hp : (M n).Encl E (m n)) :
    (pairBox E M X n).Encl E (ArithmeticA1.pair m x n) := by
  simpa [pairBox,ArithmeticA1.pair] using ComplexBox.add_encl hn (ComplexBox.smul_encl (Interval.pow_encl hx n) hp)

theorem check_sound (E : ℕ) (M : ℤ → ComplexBox) (m : ℤ → ℂ)
    (hm : ∀ n : ℤ, -6 ≤ n → n ≤ 6 → (M n).Encl E (m n))
    (b : Rectangle) (q : Fin 6 → ℤ) (hc : check E M b q=true)
    (htl : 0 ≤ b.tl) (hth : b.th ≤ 1)
    (x t : ℝ) (hb : b.Contains x t) : ArithmeticA1.cap < ArithmeticA1.lower m x t := by
  simp only [check,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at hc
  obtain ⟨hr,h2,h3,h4,h5,h6,hpos⟩ := hc
  have hx := radial_encl (E:=E) hb
  have hp (n : ℕ) (hn : n ≤ 6) :
      (pairBox E M (b.radial E) n).Encl E (ArithmeticA1.pair m x n) :=
    pair_box_encl hx n (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega))
  have her : (Interval.rational E energyQ).Encl E ArithmeticA1.energy := by
    rw [← energyQ_cast]
    exact Interval.rational_encl E energyQ
  have hρ := Interval.sqrtCheck_sound (Interval.sub_encl her (Interval.square_encl hx)) hr
  have hn2 := ComplexBox.norm_encl_of_check (hp 2 (by omega)) h2
  have hn3 := ComplexBox.norm_encl_of_check (hp 3 (by omega)) h3
  have hn4 := ComplexBox.norm_encl_of_check (hp 4 (by omega)) h4
  have hn5 := ComplexBox.norm_encl_of_check (hp 5 (by omega)) h5
  have hn6 := ComplexBox.norm_encl_of_check (hp 6 (by omega)) h6
  have hnorm (k : Fin 5) : (Interval.sqrtEnclosure (q k.succ)).Encl E
      ‖ArithmeticA1.pair m x (k.val+2)‖ := by
    fin_cases k <;> first | exact hn2 | exact hn3 | exact hn4 | exact hn5 | exact hn6
  have hw (k : Fin 5) : (weightedNorm E q k).Encl E
      (ArithmeticA1.pairCap^((k.val+1)^2/4)*‖ArithmeticA1.pair m x (k.val+2)‖) := by
    have hpow := Interval.rational_encl E (pairQ^((k.val+1)^2/4))
    push_cast at hpow
    rw [pairQ_cast] at hpow
    exact Interval.mul_encl hpow (hnorm k)
  have hs := Interval.add_encl (Interval.add_encl (Interval.add_encl
    (Interval.add_encl (hw 0) (hw 1)) (hw 2)) (hw 3)) (hw 4)
  have hs' : (normSum E q).Encl E
      (∑ k : Fin 5, ArithmeticA1.pairCap^((k.val+1)^2/4)*‖ArithmeticA1.pair m x (k.val+2)‖) := by
    convert hs using 1 <;> first
    | rfl
    | (simp [Fin.sum_univ_succ]; ring)
  have hk := ComplexBox.add_encl (hm 0 (by omega) (by omega))
    (ComplexBox.mul_encl (phase_box_encl E b.tl b.th htl hth hb.2.2.1 hb.2.2.2) (hp 1 (by omega)))
  have htail := Interval.rational_encl E tailQ
  rw [tailQ_cast] at htail
  have hcap := Interval.rational_encl E capQ
  rw [capQ_cast] at hcap
  have hv := Interval.sub_encl (Interval.sub_encl
    (Interval.sub_encl hk.1 (Interval.mul_encl hρ hs')) (Interval.mul_encl hρ htail)) hcap
  have heq : ArithmeticA1.lower m x t-ArithmeticA1.cap =
      (m 0+chi t*ArithmeticA1.pair m x 1).re-
        Real.sqrt (ArithmeticA1.energy-x^2)*(∑ k : Fin 5,
          ArithmeticA1.pairCap^((k.val+1)^2/4)*‖ArithmeticA1.pair m x (k.val+2)‖)-
        Real.sqrt (ArithmeticA1.energy-x^2)*(2*ArithmeticA1.pairCap^9/(1-ArithmeticA1.pairCap^3))-
        ArithmeticA1.cap := by unfold ArithmeticA1.lower ArithmeticA1.rho; ring
  have hv' : (evaluate E M b q).Encl E (ArithmeticA1.lower m x t-ArithmeticA1.cap) := by
    rw [heq]
    exact hv
  have hl : (0:ℝ)<((evaluate E M b q).lo:ℝ)/(scale E:ℝ) :=
    div_pos (by exact_mod_cast hpos) (scale_real_pos E)
  have h := hl.trans_le hv'.1
  linarith

end Erdos513.Certificates.ArithmeticA1Checker
