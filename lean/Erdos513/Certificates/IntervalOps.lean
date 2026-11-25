import Erdos513.Certificates.IntervalEnclSound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Additional sound enclosure operations and certificate-checked reciprocal
and square-root witnesses. These declarations are new to this formalization.
The witness-generating program is untrusted: the integer inequalities below
are checked in Lean and the theorems connect them to the actual real values. -/

namespace Erdos513.Certificates.IntervalKernel

def RE.lower (a : RE) : ℤ := a.c - a.r
def RE.upper (a : RE) : ℤ := a.c + a.r

theorem RE.encl_iff_scaled (E : ℕ) (a : RE) (x : ℝ) :
    a.Encl E x ↔ (a.lower : ℝ) ≤ 2^E*x ∧ 2^E*x ≤ (a.upper : ℝ) := by
  have hp : (0:ℝ)<2^E := by positivity
  have he : x-(a.c:ℝ)/2^E = (2^E*x-a.c)/2^E := by field_simp
  unfold RE.Encl
  rw [he,abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le]
  simp only [RE.lower,RE.upper,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

def RE.add (a b : RE) : RE := ⟨a.c+b.c,a.r+b.r⟩
def RE.neg (a : RE) : RE := ⟨-a.c,a.r⟩
def RE.sub (a b : RE) : RE := a.add b.neg
def RE.ofInt (E : ℕ) (z : ℤ) : RE := ⟨z*2^E,0⟩

theorem RE.add_encl (E : ℕ) (a b : RE) (x y : ℝ)
    (ha : a.Encl E x) (hb : b.Encl E y) : (a.add b).Encl E (x+y) := by
  rw [RE.encl_iff_scaled] at ha hb ⊢
  simp only [RE.add,RE.lower,RE.upper,Int.cast_add,Int.cast_sub,Int.cast_natCast,Nat.cast_add] at *
  constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2]

theorem RE.neg_encl (E : ℕ) (a : RE) (x : ℝ)
    (ha : a.Encl E x) : a.neg.Encl E (-x) := by
  rw [RE.encl_iff_scaled] at ha ⊢
  simp only [RE.neg,RE.lower,RE.upper,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_natCast] at *
  constructor <;> nlinarith [ha.1,ha.2]

theorem RE.sub_encl (E : ℕ) (a b : RE) (x y : ℝ)
    (ha : a.Encl E x) (hb : b.Encl E y) : (a.sub b).Encl E (x-y) := by
  simpa only [sub_eq_add_neg,RE.sub] using RE.add_encl E a b.neg x (-y) ha (RE.neg_encl E b y hb)

theorem RE.ofInt_encl (E : ℕ) (z : ℤ) : (RE.ofInt E z).Encl E (z:ℝ) := by
  rw [RE.encl_iff_scaled]
  simp [RE.ofInt,RE.lower,RE.upper,mul_comm]

def RE.pow (E : ℕ) (a : RE) : ℕ → RE
  | 0 => RE.ofInt E 1
  | n+1 => RE.mul E (RE.pow E a n) a

theorem RE.pow_encl (E : ℕ) (a : RE) (x : ℝ) (ha : a.Encl E x) (n : ℕ) :
    (a.pow E n).Encl E (x^n) := by
  induction n with
  | zero => simpa [RE.pow] using RE.ofInt_encl E 1
  | succ n ih => simpa [RE.pow,pow_succ] using RE.mul_encl E (a.pow E n) a (x^n) x ih ha

/-- Integer conditions certifying a proposed positive reciprocal enclosure. -/
def RE.invCheck (E : ℕ) (a b : RE) : Bool := decide (
  0<a.lower ∧ 0≤b.lower ∧ 0≤b.upper ∧
  b.lower*a.upper ≤ (2:ℤ)^(2*E) ∧ (2:ℤ)^(2*E) ≤ b.upper*a.lower)

theorem RE.invCheck_sound (E : ℕ) (a b : RE) (x : ℝ)
    (ha : a.Encl E x) (hc : a.invCheck E b = true) : b.Encl E (1/x) := by
  unfold RE.invCheck at hc
  simp only [decide_eq_true_eq] at hc
  obtain ⟨ha0,hb0,hb1,hl,hu⟩ := hc
  have hp : (0:ℝ)<2^E := by positivity
  have ha0r : (0:ℝ)<a.lower := by exact_mod_cast ha0
  have hb0r : (0:ℝ)≤b.lower := by exact_mod_cast hb0
  have hb1r : (0:ℝ)≤b.upper := by exact_mod_cast hb1
  have hlr : (b.lower:ℝ)*a.upper ≤ (2:ℝ)^(2*E) := by exact_mod_cast hl
  have hur : (2:ℝ)^(2*E) ≤ (b.upper:ℝ)*a.lower := by exact_mod_cast hu
  rw [RE.encl_iff_scaled] at ha ⊢
  have hx : 0<x := by nlinarith [ha.1]
  have he : (2:ℝ)^(2*E) = (2^E:ℝ)*2^E := by rw [Nat.mul_comm,pow_mul,pow_two]
  rw [he] at hlr hur
  constructor
  · have h := (mul_le_mul_of_nonneg_left ha.2 hb0r).trans hlr
    have h' : (b.lower:ℝ)*x ≤ 2^E := by
      apply (mul_le_mul_iff_of_pos_right hp).mp
      nlinarith [h]
    simpa only [mul_one_div] using (le_div_iff₀ hx).mpr h'
  · have h := hur.trans (mul_le_mul_of_nonneg_left ha.1 hb1r)
    have h' : (2^E:ℝ) ≤ (b.upper:ℝ)*x := by
      apply (mul_le_mul_iff_of_pos_right hp).mp
      nlinarith [h]
    simpa only [mul_one_div] using (div_le_iff₀ hx).mpr h'

/-- Integer conditions certifying a square-root enclosure for an interval
whose lower endpoint is nonnegative. -/
def RE.sqrtCheck (E : ℕ) (a b : RE) : Bool := decide (
  0≤a.lower ∧ 0≤b.lower ∧ 0≤b.upper ∧
  b.lower^2 ≤ (2:ℤ)^E*a.lower ∧ (2:ℤ)^E*a.upper ≤ b.upper^2)

theorem RE.sqrtCheck_sound (E : ℕ) (a b : RE) (x : ℝ)
    (ha : a.Encl E x) (hc : a.sqrtCheck E b = true) : b.Encl E (Real.sqrt x) := by
  unfold RE.sqrtCheck at hc
  simp only [decide_eq_true_eq] at hc
  obtain ⟨ha0,hb0,hb1,hl,hu⟩ := hc
  have hp : (0:ℝ)<2^E := by positivity
  have ha0r : (0:ℝ)≤a.lower := by exact_mod_cast ha0
  have hb0r : (0:ℝ)≤b.lower := by exact_mod_cast hb0
  have hb1r : (0:ℝ)≤b.upper := by exact_mod_cast hb1
  have hlr : (b.lower:ℝ)^2 ≤ (2:ℝ)^E*a.lower := by exact_mod_cast hl
  have hur : (2:ℝ)^E*a.upper ≤ (b.upper:ℝ)^2 := by exact_mod_cast hu
  rw [RE.encl_iff_scaled] at ha ⊢
  have hx : 0≤x := by nlinarith [ha.1]
  have hr : 0≤2^E*Real.sqrt x := by positivity
  have hs : (2^E*Real.sqrt x)^2 = (2^E:ℝ)^2*x := by rw [mul_pow,Real.sq_sqrt hx]
  constructor
  · have h := hlr.trans (mul_le_mul_of_nonneg_left ha.1 hp.le)
    nlinarith [h]
  · have h := (mul_le_mul_of_nonneg_left ha.2 hp.le).trans hur
    nlinarith [h]

end Erdos513.Certificates.IntervalKernel
