/- Complex rectangular enclosures and exact upper-root witnesses. -/
import Erdos513.Certificates.EndpointInterval

namespace Erdos513.Certificates.EndpointInterval

def Interval.rational (E : ℕ) (q : ℚ) : Interval := Interval.rat E q.num q.den

theorem Interval.rational_encl (E : ℕ) (q : ℚ) : (Interval.rational E q).Encl E (q:ℝ) := by
  have h := Interval.rat_encl E q.num q.den (by exact_mod_cast q.den_pos)
  simpa only [Interval.rational,Rat.cast_def,Int.cast_natCast] using h

def Interval.pow (E : ℕ) (a : Interval) : ℕ → Interval
  | 0 => Interval.ofInt E 1
  | n+1 => (a.pow E n).mul E a

theorem Interval.pow_encl {E : ℕ} {a : Interval} {x : ℝ}
    (ha : a.Encl E x) (n : ℕ) : (a.pow E n).Encl E (x^n) := by
  induction n with
  | zero => simpa [Interval.pow] using Interval.ofInt_encl E 1
  | succ n ih => simpa only [Interval.pow,pow_succ] using Interval.mul_encl ih ha

def Interval.sqrtCheck (E : ℕ) (a : Interval) (q : ℤ) : Bool :=
  decide (0 ≤ q ∧ a.hi*scale E ≤ q*q)

def Interval.sqrtEnclosure (q : ℤ) : Interval := ⟨0,q⟩

theorem Interval.sqrtCheck_sound {E : ℕ} {a : Interval} {x : ℝ} {q : ℤ}
    (ha : a.Encl E x) (hq : a.sqrtCheck E q=true) :
    (Interval.sqrtEnclosure q).Encl E (Real.sqrt x) := by
  simp only [Interval.sqrtCheck,decide_eq_true_eq] at hq
  have hq0 : (0:ℝ) ≤ q := by exact_mod_cast hq.1
  have hqq : (a.hi:ℝ)*(scale E:ℝ) ≤ (q:ℝ)*(q:ℝ) := by exact_mod_cast hq.2
  rw [Interval.encl_scaled] at ha ⊢
  simp only [Interval.sqrtEnclosure,Int.cast_zero]
  have hs := scale_real_pos E
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hs.le,?_⟩
  by_cases hx : 0 ≤ x
  · have ht := Real.sq_sqrt hx
    have hh := mul_le_mul_of_nonneg_right ha.2 hs.le
    have hn := mul_nonneg (Real.sqrt_nonneg x) hs.le
    have hsq : (Real.sqrt x*(scale E:ℝ))^2 ≤ (q:ℝ)^2 := by
      calc
        _ = x*(scale E:ℝ)*(scale E:ℝ) := by rw [mul_pow,ht]; ring
        _ ≤ (a.hi:ℝ)*(scale E:ℝ) := hh
        _ ≤ (q:ℝ)^2 := by nlinarith [hqq]
    exact (sq_le_sq₀ hn hq0).mp hsq
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge hx))]
    simpa using hq0

structure ComplexBox where
  re : Interval
  im : Interval
  deriving Repr, Inhabited, DecidableEq

def ComplexBox.Encl (E : ℕ) (a : ComplexBox) (z : ℂ) : Prop :=
  a.re.Encl E z.re ∧ a.im.Encl E z.im

def ComplexBox.ofInt (E : ℕ) (q : ℤ) : ComplexBox :=
  ⟨Interval.ofInt E q,Interval.ofInt E 0⟩
def ComplexBox.rational (E : ℕ) (a b : ℚ) : ComplexBox :=
  ⟨Interval.rational E a,Interval.rational E b⟩
def ComplexBox.add (a b : ComplexBox) : ComplexBox := ⟨a.re.add b.re,a.im.add b.im⟩
def ComplexBox.neg (a : ComplexBox) : ComplexBox := ⟨a.re.neg,a.im.neg⟩
def ComplexBox.conj (a : ComplexBox) : ComplexBox := ⟨a.re,a.im.neg⟩
def ComplexBox.mul (E : ℕ) (a b : ComplexBox) : ComplexBox :=
  ⟨(a.re.mul E b.re).sub (a.im.mul E b.im),(a.re.mul E b.im).add (a.im.mul E b.re)⟩
def ComplexBox.smul (E : ℕ) (a : Interval) (b : ComplexBox) : ComplexBox :=
  ⟨a.mul E b.re,a.mul E b.im⟩
def ComplexBox.pow (E : ℕ) (a : ComplexBox) : ℕ → ComplexBox
  | 0 => ComplexBox.ofInt E 1
  | n+1 => (a.pow E n).mul E a
def ComplexBox.unitZpow (E : ℕ) (a : ComplexBox) : ℤ → ComplexBox
  | .ofNat n => a.pow E n
  | .negSucc n => (a.pow E (n+1)).conj
def ComplexBox.normSq (E : ℕ) (a : ComplexBox) : Interval :=
  (a.re.square E).add (a.im.square E)

theorem ComplexBox.ofInt_encl (E : ℕ) (q : ℤ) :
    (ComplexBox.ofInt E q).Encl E (q:ℂ) := by
  constructor
  · simpa [ComplexBox.ofInt] using Interval.ofInt_encl E q
  · simpa [ComplexBox.ofInt] using Interval.ofInt_encl E 0

theorem ComplexBox.rational_encl (E : ℕ) (a b : ℚ) :
    (ComplexBox.rational E a b).Encl E (⟨(a:ℝ),(b:ℝ)⟩:ℂ) :=
  ⟨Interval.rational_encl E a,Interval.rational_encl E b⟩

theorem ComplexBox.add_encl {E : ℕ} {a b : ComplexBox} {z w : ℂ}
    (ha : a.Encl E z) (hb : b.Encl E w) : (a.add b).Encl E (z+w) :=
  ⟨Interval.add_encl ha.1 hb.1,Interval.add_encl ha.2 hb.2⟩

theorem ComplexBox.neg_encl {E : ℕ} {a : ComplexBox} {z : ℂ}
    (ha : a.Encl E z) : a.neg.Encl E (-z) :=
  ⟨Interval.neg_encl ha.1,Interval.neg_encl ha.2⟩

theorem ComplexBox.conj_encl {E : ℕ} {a : ComplexBox} {z : ℂ}
    (ha : a.Encl E z) : a.conj.Encl E (star z) :=
  ⟨ha.1,Interval.neg_encl ha.2⟩

theorem ComplexBox.mul_encl {E : ℕ} {a b : ComplexBox} {z w : ℂ}
    (ha : a.Encl E z) (hb : b.Encl E w) : (a.mul E b).Encl E (z*w) :=
  ⟨Interval.sub_encl (Interval.mul_encl ha.1 hb.1) (Interval.mul_encl ha.2 hb.2),
    Interval.add_encl (Interval.mul_encl ha.1 hb.2) (Interval.mul_encl ha.2 hb.1)⟩

theorem ComplexBox.smul_encl {E : ℕ} {a : Interval} {b : ComplexBox} {x : ℝ} {z : ℂ}
    (ha : a.Encl E x) (hb : b.Encl E z) : (ComplexBox.smul E a b).Encl E ((x:ℂ)*z) := by
  constructor
  · simpa [ComplexBox.smul] using Interval.mul_encl ha hb.1
  · simpa [ComplexBox.smul] using Interval.mul_encl ha hb.2

theorem ComplexBox.pow_encl {E : ℕ} {a : ComplexBox} {z : ℂ}
    (ha : a.Encl E z) (n : ℕ) : (a.pow E n).Encl E (z^n) := by
  induction n with
  | zero => simpa [ComplexBox.pow] using ComplexBox.ofInt_encl E 1
  | succ n ih => simpa only [ComplexBox.pow,pow_succ] using ComplexBox.mul_encl ih ha

theorem ComplexBox.unitZpow_encl {E : ℕ} {a : ComplexBox} {z : ℂ}
    (ha : a.Encl E z) (hz : ‖z‖=1) (n : ℤ) : (a.unitZpow E n).Encl E (z^n) := by
  cases n with
  | ofNat n => simpa [ComplexBox.unitZpow] using ComplexBox.pow_encl ha n
  | negSucc n =>
    have h := ComplexBox.conj_encl (ComplexBox.pow_encl ha (n+1))
    have hz' : ‖z^(n+1)‖=1 := by rw [norm_pow,hz,one_pow]
    rw [ComplexBox.unitZpow,zpow_negSucc,Complex.inv_eq_conj hz']
    exact h

theorem ComplexBox.normSq_encl {E : ℕ} {a : ComplexBox} {z : ℂ}
    (ha : a.Encl E z) : (a.normSq E).Encl E (Complex.normSq z) := by
  simpa only [ComplexBox.normSq,Complex.normSq_apply,pow_two] using
    Interval.add_encl (Interval.square_encl ha.1) (Interval.square_encl ha.2)

theorem ComplexBox.norm_encl_of_check {E : ℕ} {a : ComplexBox} {z : ℂ} {q : ℤ}
    (ha : a.Encl E z) (hq : (a.normSq E).sqrtCheck E q=true) :
    (Interval.sqrtEnclosure q).Encl E ‖z‖ := by
  simpa only [Complex.norm_def] using Interval.sqrtCheck_sound (ComplexBox.normSq_encl ha) hq

end Erdos513.Certificates.EndpointInterval
