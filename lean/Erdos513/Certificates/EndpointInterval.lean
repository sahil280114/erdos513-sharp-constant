/-
Outward-rounded endpoint intervals for compact recursive certificates.
All arithmetic is integer arithmetic at a fixed binary scale; the enclosure
proofs are independent of generated data. Prepared with AI assistance.
-/
import Erdos513.Certificates.IntervalBasic
import Mathlib.Tactic

namespace Erdos513.Certificates.EndpointInterval

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving Repr, Inhabited, DecidableEq

def scale (E : ℕ) : ℤ := 2^E
def ceilDiv (a b : ℤ) : ℤ := -((-a)/b)

def Interval.add (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Interval.neg (a : Interval) : Interval := ⟨-a.hi,-a.lo⟩
def Interval.sub (a b : Interval) : Interval := a.add b.neg
def Interval.ofInt (E : ℕ) (a : ℤ) : Interval := ⟨a*scale E,a*scale E⟩
def Interval.rat (E : ℕ) (a b : ℤ) : Interval :=
  ⟨a*scale E/b,ceilDiv (a*scale E) b⟩
def Interval.mul (E : ℕ) (a b : Interval) : Interval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))/scale E,
   ceilDiv (max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))) (scale E)⟩
def Interval.square (E : ℕ) (a : Interval) : Interval :=
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min (a.lo*a.lo) (a.hi*a.hi)/scale E,
   ceilDiv (max (a.lo*a.lo) (a.hi*a.hi)) (scale E)⟩
def Interval.inv (E : ℕ) (a : Interval) : Interval :=
  ⟨scale E*scale E/a.hi,ceilDiv (scale E*scale E) a.lo⟩
def Interval.div (E : ℕ) (a b : Interval) : Interval := a.mul E (b.inv E)
def Interval.inter (a b : Interval) : Interval := ⟨max a.lo b.lo,min a.hi b.hi⟩
def Interval.nonneg (a : Interval) : Interval := ⟨max 0 a.lo,a.hi⟩
def Interval.empty (a : Interval) : Bool := decide (a.hi<a.lo)
def Interval.negative (a : Interval) : Bool := decide (a.hi<0)

noncomputable def Interval.Encl (E : ℕ) (a : Interval) (x : ℝ) : Prop :=
  (a.lo:ℝ)/(scale E:ℝ) ≤ x ∧ x ≤ (a.hi:ℝ)/(scale E:ℝ)

theorem scale_pos (E : ℕ) : 0<scale E := by unfold scale; positivity
theorem scale_real_pos (E : ℕ) : (0:ℝ)<scale E := by exact_mod_cast scale_pos E

theorem floor_le (a b : ℤ) (hb : 0<b) : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)]
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)

theorem le_ceil (a b : ℤ) (hb : 0<b) : (a:ℝ)/b ≤ (ceilDiv a b:ℝ) := by
  exact IntervalKernel.ceilDiv_ge a b hb

theorem linear_bounds (a x l u L U : ℝ) (hx : l ≤ x ∧ x ≤ u)
    (hl : L ≤ a*l ∧ a*l ≤ U) (hu : L ≤ a*u ∧ a*u ≤ U) :
    L ≤ a*x ∧ a*x ≤ U := by
  by_cases ha : 0 ≤ a
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hx.1 ha),
      (mul_le_mul_of_nonneg_left hx.2 ha).trans hu.2⟩
  · have ha' : a ≤ 0 := le_of_lt (lt_of_not_ge ha)
    exact ⟨hu.1.trans (mul_le_mul_of_nonpos_left hx.2 ha'),
      (mul_le_mul_of_nonpos_left hx.1 ha').trans hl.2⟩

theorem product_bounds (x y l u p q L U : ℝ)
    (hx : l ≤ x ∧ x ≤ u) (hy : p ≤ y ∧ y ≤ q)
    (hll : L ≤ l*p ∧ l*p ≤ U) (hlu : L ≤ l*q ∧ l*q ≤ U)
    (hul : L ≤ u*p ∧ u*p ≤ U) (huu : L ≤ u*q ∧ u*q ≤ U) :
    L ≤ x*y ∧ x*y ≤ U := by
  have hl := linear_bounds l y p q L U hy hll hlu
  have hu := linear_bounds u y p q L U hy hul huu
  simpa only [mul_comm y] using linear_bounds y x l u L U hx
    (by simpa only [mul_comm y] using hl) (by simpa only [mul_comm y] using hu)

theorem Interval.encl_scaled {E : ℕ} {a : Interval} {x : ℝ} :
    a.Encl E x ↔ (a.lo:ℝ) ≤ x*(scale E:ℝ) ∧ x*(scale E:ℝ) ≤ a.hi := by
  exact and_congr (div_le_iff₀ (scale_real_pos E)) (le_div_iff₀ (scale_real_pos E))

theorem Interval.add_encl {E : ℕ} {a b : Interval} {x y : ℝ}
    (ha : a.Encl E x) (hb : b.Encl E y) : (a.add b).Encl E (x+y) := by
  rw [Interval.encl_scaled] at ha hb ⊢
  simp only [Interval.add,Int.cast_add,add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem Interval.neg_encl {E : ℕ} {a : Interval} {x : ℝ}
    (ha : a.Encl E x) : a.neg.Encl E (-x) := by
  rw [Interval.encl_scaled] at ha ⊢
  simp only [Interval.neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩

theorem Interval.sub_encl {E : ℕ} {a b : Interval} {x y : ℝ}
    (ha : a.Encl E x) (hb : b.Encl E y) : (a.sub b).Encl E (x-y) := by
  exact Interval.add_encl ha (Interval.neg_encl hb)

theorem Interval.ofInt_encl (E : ℕ) (a : ℤ) : (Interval.ofInt E a).Encl E (a:ℝ) := by
  rw [Interval.encl_scaled]
  simp [Interval.ofInt]

theorem Interval.rat_encl (E : ℕ) (a b : ℤ) (hb : 0<b) :
    (Interval.rat E a b).Encl E ((a:ℝ)/b) := by
  rw [Interval.encl_scaled]
  simp only [Interval.rat]
  have hl := floor_le (a*scale E) b hb
  have hu := le_ceil (a*scale E) b hb
  push_cast at hl hu
  simpa only [div_mul_eq_mul_div] using And.intro hl hu

theorem Interval.mul_encl {E : ℕ} {a b : Interval} {x y : ℝ}
    (ha : a.Encl E x) (hb : b.Encl E y) : (a.mul E b).Encl E (x*y) := by
  rw [Interval.encl_scaled] at ha hb ⊢
  let L := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let U := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have hcorner (v : ℤ) (hv : v=a.lo*b.lo ∨ v=a.lo*b.hi ∨ v=a.hi*b.lo ∨ v=a.hi*b.hi) :
      (L:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ U := by
    rcases hv with rfl | rfl | rfl | rfl <;>
      exact_mod_cast (by dsimp [L,U]; omega : L ≤ _ ∧ _ ≤ U)
  have h := product_bounds (x*(scale E:ℝ)) (y*(scale E:ℝ))
    (a.lo:ℝ) (a.hi:ℝ) (b.lo:ℝ) (b.hi:ℝ) (L:ℝ) (U:ℝ) ha hb
    (by simpa using hcorner (a.lo*b.lo) (by tauto))
    (by simpa using hcorner (a.lo*b.hi) (by tauto))
    (by simpa using hcorner (a.hi*b.lo) (by tauto))
    (by simpa using hcorner (a.hi*b.hi) (by tauto))
  have hl := floor_le L (scale E) (scale_pos E)
  have hu := le_ceil U (scale E) (scale_pos E)
  have hs := scale_real_pos E
  rw [le_div_iff₀ hs] at hl
  rw [div_le_iff₀ hs] at hu
  change ((L/scale E:ℤ):ℝ) ≤ (x*y)*(scale E:ℝ) ∧
    (x*y)*(scale E:ℝ) ≤ (ceilDiv U (scale E):ℝ)
  constructor <;> nlinarith

theorem Interval.inter_encl {E : ℕ} {a b : Interval} {x : ℝ}
    (ha : a.Encl E x) (hb : b.Encl E x) : (a.inter b).Encl E x := by
  rw [Interval.encl_scaled] at ha hb ⊢
  simp only [Interval.inter,Int.cast_max,Int.cast_min,max_le_iff,le_min_iff]
  exact ⟨⟨ha.1,hb.1⟩,ha.2,hb.2⟩

theorem Interval.square_encl {E : ℕ} {a : Interval} {x : ℝ}
    (ha : a.Encl E x) : (a.square E).Encl E (x^2) := by
  rw [Interval.encl_scaled] at ha ⊢
  let S : ℝ := scale E
  have hS : 0<S := scale_real_pos E
  have hu : (x*S)^2 ≤ (max (a.lo*a.lo) (a.hi*a.hi):ℤ) := by
    have h0 : (a.lo:ℝ)^2 ≤ (max (a.lo*a.lo) (a.hi*a.hi):ℤ) := by
      simpa only [pow_two,Int.cast_max,Int.cast_mul] using (show ((a.lo*a.lo:ℤ):ℝ) ≤ (max (a.lo*a.lo) (a.hi*a.hi):ℤ) from by exact_mod_cast (le_max_left (a.lo*a.lo) (a.hi*a.hi)))
    have h1 : (a.hi:ℝ)^2 ≤ (max (a.lo*a.lo) (a.hi*a.hi):ℤ) := by
      simpa only [pow_two,Int.cast_max,Int.cast_mul] using (show ((a.hi*a.hi:ℤ):ℝ) ≤ (max (a.lo*a.lo) (a.hi*a.hi):ℤ) from by exact_mod_cast (le_max_right (a.lo*a.lo) (a.hi*a.hi)))
    by_cases hx : 0 ≤ x*S
    · nlinarith [ha.2]
    · nlinarith [ha.1]
  constructor
  · change ((if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else
        min (a.lo*a.lo) (a.hi*a.hi)/scale E : ℤ):ℝ) ≤ x^2*S
    split_ifs with hz
    · simp only [Int.cast_zero]; exact mul_nonneg (sq_nonneg x) hS.le
    · have hl : (min (a.lo*a.lo) (a.hi*a.hi):ℤ) ≤ (x*S)^2 := by
        have h0 : ((min (a.lo*a.lo) (a.hi*a.hi):ℤ):ℝ) ≤ (a.lo:ℝ)^2 := by
          simpa only [pow_two,Int.cast_min,Int.cast_mul] using (show ((min (a.lo*a.lo) (a.hi*a.hi):ℤ):ℝ) ≤ (a.lo*a.lo:ℤ) from by exact_mod_cast (min_le_left (a.lo*a.lo) (a.hi*a.hi)))
        have h1 : ((min (a.lo*a.lo) (a.hi*a.hi):ℤ):ℝ) ≤ (a.hi:ℝ)^2 := by
          simpa only [pow_two,Int.cast_min,Int.cast_mul] using (show ((min (a.lo*a.lo) (a.hi*a.hi):ℤ):ℝ) ≤ (a.hi*a.hi:ℤ) from by exact_mod_cast (min_le_right (a.lo*a.lo) (a.hi*a.hi)))
        by_cases ha0 : a.lo ≤ 0
        · have ha1 : (a.hi:ℝ)<0 := by exact_mod_cast (by omega : a.hi<0)
          nlinarith [ha.2]
        · have ha0' : (0:ℝ)<a.lo := by exact_mod_cast (by omega : 0<a.lo)
          nlinarith [ha.1]
      have hf := floor_le (min (a.lo*a.lo) (a.hi*a.hi)) (scale E) (scale_pos E)
      rw [le_div_iff₀ hS] at hf
      nlinarith
  · change x^2*S ≤ (ceilDiv (max (a.lo*a.lo) (a.hi*a.hi)) (scale E):ℝ)
    have hc := le_ceil (max (a.lo*a.lo) (a.hi*a.hi)) (scale E) (scale_pos E)
    rw [div_le_iff₀ hS] at hc
    nlinarith

theorem Interval.inv_encl {E : ℕ} {a : Interval} {x : ℝ}
    (ha : a.Encl E x) (hlo : 0<a.lo) : (a.inv E).Encl E x⁻¹ := by
  have hS := scale_real_pos E
  have hl : (0:ℝ)<(a.lo:ℝ)/(scale E:ℝ) := div_pos (by exact_mod_cast hlo) hS
  have hx : 0<x := hl.trans_le ha.1
  have hh : 0<a.hi := by
    have hh' : (0:ℝ)<(a.hi:ℝ)/(scale E:ℝ) := hx.trans_le ha.2
    have : (0:ℝ)<a.hi := (div_pos_iff.mp hh').elim (fun h => h.1) (fun h => False.elim (not_lt_of_ge hS.le h.2))
    exact_mod_cast this
  have h1 := mul_le_mul_of_nonneg_right (inv_anti₀ hx ha.2) hS.le
  have h2 := mul_le_mul_of_nonneg_right (inv_anti₀ hl ha.1) hS.le
  have hf := floor_le (scale E*scale E) a.hi hh
  have hc := le_ceil (scale E*scale E) a.lo hlo
  rw [Interval.encl_scaled]
  change ((scale E*scale E/a.hi:ℤ):ℝ) ≤ x⁻¹*(scale E:ℝ) ∧
    x⁻¹*(scale E:ℝ) ≤ (ceilDiv (scale E*scale E) a.lo:ℝ)
  push_cast at hf hc
  have hehi : (((a.hi:ℝ)/(scale E:ℝ))⁻¹)*(scale E:ℝ)=
      (scale E:ℝ)*(scale E:ℝ)/(a.hi:ℝ) := by simp only [inv_div]; ring
  have helo : (((a.lo:ℝ)/(scale E:ℝ))⁻¹)*(scale E:ℝ)=
      (scale E:ℝ)*(scale E:ℝ)/(a.lo:ℝ) := by simp only [inv_div]; ring
  rw [hehi] at h1
  rw [helo] at h2
  exact ⟨hf.trans h1,h2.trans hc⟩

theorem Interval.div_encl {E : ℕ} {a b : Interval} {x y : ℝ}
    (ha : a.Encl E x) (hb : b.Encl E y) (hlo : 0<b.lo) :
    (a.div E b).Encl E (x/y) := by
  exact Interval.mul_encl ha (Interval.inv_encl hb hlo)

theorem Interval.nonneg_encl {E : ℕ} {a : Interval} {x : ℝ}
    (ha : a.Encl E x) (hx : 0 ≤ x) : a.nonneg.Encl E x := by
  rw [Interval.encl_scaled] at ha ⊢
  simp only [Interval.nonneg,Int.cast_max,Int.cast_zero,max_le_iff]
  exact ⟨⟨mul_nonneg hx (scale_real_pos E).le,ha.1⟩,ha.2⟩

theorem Interval.not_encl_of_empty {E : ℕ} {a : Interval}
    (h : a.empty=true) (x : ℝ) : ¬a.Encl E x := by
  intro hx
  rw [Interval.encl_scaled] at hx
  simp only [Interval.empty,decide_eq_true_eq] at h
  have h' : (a.hi:ℝ)<a.lo := by exact_mod_cast h
  linarith

theorem Interval.lt_zero_of_negative {E : ℕ} {a : Interval} {x : ℝ}
    (h : a.negative=true) (hx : a.Encl E x) : x<0 := by
  rw [Interval.encl_scaled] at hx
  simp only [Interval.negative,decide_eq_true_eq] at h
  have h' : (a.hi:ℝ)<0 := by exact_mod_cast h
  have hs := scale_real_pos E
  nlinarith

end Erdos513.Certificates.EndpointInterval
