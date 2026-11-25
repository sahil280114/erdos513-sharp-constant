/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modifications (24 November 2026): dedicated certificate namespace and narrow
local imports. The arithmetic and soundness proofs are otherwise preserved.
-/
/-
Semantics of the checker's integer arithmetic (Mt51aCert.Arith): Gaussian integers as complex numbers, lists of
Gaussian integers as polynomials (Horner evaluation), dyadic rationals as reals, and the rounding lemmas.
-/
import Erdos513.Certificates.IntervalArith
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Factorial.Basic

namespace Erdos513.Certificates.IntervalKernel

open Complex

/-! ### Gaussian integers -/

/-- The complex number `re + i im`. -/
def GI.toC (z : GI) : ℂ := ⟨z.re, z.im⟩

@[simp] lemma GI.toC_re (z : GI) : z.toC.re = z.re := rfl
@[simp] lemma GI.toC_im (z : GI) : z.toC.im = z.im := rfl

@[simp] lemma GI.toC_add (a b : GI) : (a.add b).toC = a.toC + b.toC := by
  apply Complex.ext <;> simp [GI.add, GI.toC]

@[simp] lemma GI.toC_mul (a b : GI) : (a.mul b).toC = a.toC * b.toC := by
  apply Complex.ext <;> simp [GI.mul, GI.toC]

@[simp] lemma GI.toC_conj (a : GI) : a.conj.toC = (starRingEnd ℂ) a.toC := by
  apply Complex.ext <;> simp [GI.conj, GI.toC]

@[simp] lemma GI.toC_zero : GI.zero.toC = 0 := by
  apply Complex.ext <;> simp [GI.zero, GI.toC]

lemma GI.l1_cast (a : GI) : ((a.l1 : ℕ) : ℝ) = |(a.re : ℝ)| + |(a.im : ℝ)| := by
  simp [GI.l1, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]

/-- `|Re (a z)| ≤ (|Re a| + |Im a|) max(|Re z|, |Im z|)`-type bound used for table errors. -/
lemma GI.abs_re_mul_le (a : GI) (z : ℂ) (r : ℝ) (hre : |z.re| ≤ r) (him : |z.im| ≤ r) :
    |(a.toC * z).re| ≤ (a.l1 : ℝ) * r := by
  rw [GI.l1_cast, Complex.mul_re]
  simp only [GI.toC_re, GI.toC_im]
  have h1 : |(a.re : ℝ) * z.re| ≤ |(a.re : ℝ)| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre (abs_nonneg _)
  have h2 : |(a.im : ℝ) * z.im| ≤ |(a.im : ℝ)| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left him (abs_nonneg _)
  calc |(a.re : ℝ) * z.re - (a.im : ℝ) * z.im| ≤ |(a.re : ℝ) * z.re| + |(a.im : ℝ) * z.im| := abs_sub _ _
    _ ≤ |(a.re : ℝ)| * r + |(a.im : ℝ)| * r := add_le_add h1 h2
    _ = (|(a.re : ℝ)| + |(a.im : ℝ)|) * r := by ring

lemma GI.abs_im_mul_le (a : GI) (z : ℂ) (r : ℝ) (hre : |z.re| ≤ r) (him : |z.im| ≤ r) :
    |(a.toC * z).im| ≤ (a.l1 : ℝ) * r := by
  rw [GI.l1_cast, Complex.mul_im]
  simp only [GI.toC_re, GI.toC_im]
  have h1 : |(a.re : ℝ) * z.im| ≤ |(a.re : ℝ)| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left him (abs_nonneg _)
  have h2 : |(a.im : ℝ) * z.re| ≤ |(a.im : ℝ)| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre (abs_nonneg _)
  calc |(a.re : ℝ) * z.im + (a.im : ℝ) * z.re| ≤ |(a.re : ℝ) * z.im| + |(a.im : ℝ) * z.re| := abs_add_le _ _
    _ ≤ |(a.re : ℝ)| * r + |(a.im : ℝ)| * r := add_le_add h1 h2
    _ = (|(a.re : ℝ)| + |(a.im : ℝ)|) * r := by ring

/-! ### Polynomials (Horner form) -/

/-- Horner evaluation `Σ_i l_i w^i`. -/
def hev (l : List ℂ) (w : ℂ) : ℂ := l.foldr (fun c acc => c + w * acc) 0

@[simp] lemma hev_nil (w : ℂ) : hev [] w = 0 := rfl
@[simp] lemma hev_cons (c : ℂ) (l : List ℂ) (w : ℂ) : hev (c :: l) w = c + w * hev l w := rfl

lemma hev_padd (a b : List GI) (w : ℂ) :
    hev ((padd a b).map GI.toC) w = hev (a.map GI.toC) w + hev (b.map GI.toC) w := by
  induction a generalizing b with
  | nil => simp [padd]
  | cons x a ih =>
    cases b with
    | nil => simp [padd]
    | cons y b => simp only [padd, List.map_cons, hev_cons, GI.toC_add, ih]; ring

lemma hev_psmul (c : GI) (a : List GI) (w : ℂ) :
    hev ((psmul c a).map GI.toC) w = c.toC * hev (a.map GI.toC) w := by
  induction a with
  | nil => simp [psmul]
  | cons x a ih => simp only [psmul, List.map_cons, hev_cons, GI.toC_mul, ih]; ring

lemma hev_pmul (a b : List GI) (w : ℂ) :
    hev ((pmul a b).map GI.toC) w = hev (a.map GI.toC) w * hev (b.map GI.toC) w := by
  induction a with
  | nil => simp [pmul]
  | cons x a ih =>
    simp only [pmul, hev_padd, hev_psmul, List.map_cons, hev_cons, GI.toC_zero, ih]; ring

lemma length_padd (a b : List GI) : (padd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [padd]
  | cons x a ih =>
    cases b with
    | nil => simp [padd]
    | cons y b => simp [padd, ih, Nat.succ_max_succ]

lemma length_psmul (c : GI) (a : List GI) : (psmul c a).length = a.length := by
  induction a with
  | nil => simp [psmul]
  | cons x a ih => simp [psmul, ih]

lemma length_pmul (a b : List GI) (ha : a ≠ []) (hb : b ≠ []) :
    (pmul a b).length = a.length + b.length - 1 := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x a ih =>
    have hb1 : 1 ≤ b.length := List.length_pos_iff.mpr hb
    rcases a with _ | ⟨y, a⟩
    · simp [pmul, length_padd, length_psmul]; omega
    · have := ih (List.cons_ne_nil y a)
      simp only [pmul] at this ⊢
      rw [length_padd, length_psmul, List.length_cons, this]
      simp only [List.length_cons]; omega

/-! ### Dot products -/

/-- `Σ_i a_i b_i` over the common length. -/
def cdot : List ℂ → List ℂ → ℂ
  | x :: a, y :: b => x * y + cdot a b
  | _, _ => 0

lemma dotRe_eq (a b : List GI) : (dotRe a b : ℝ) = (cdot (a.map GI.toC) (b.map GI.toC)).re := by
  induction a generalizing b with
  | nil => simp [dotRe, cdot]
  | cons x a ih =>
    cases b with
    | nil => simp [dotRe, cdot]
    | cons y b =>
      simp only [dotRe, List.map_cons, cdot, Complex.add_re, Complex.mul_re, GI.toC_re, GI.toC_im, ← ih]
      push_cast; ring

/-- Errors of a dot product: if each `z_i` is within `r` (real and imaginary parts) of `b_i`, then the real parts of
the dot products differ by at most `l1sum a · r`. -/
lemma cdot_re_sub_le (a : List GI) (z : List ℂ) (b : List GI) (r : ℝ) (hlen : a.length ≤ z.length)
    (hlen' : a.length ≤ b.length)
    (h : ∀ i < a.length, |(z.getD i 0 - (b.getD i default).toC).re| ≤ r ∧
      |(z.getD i 0 - (b.getD i default).toC).im| ≤ r) :
    |(cdot (a.map GI.toC) z).re - (cdot (a.map GI.toC) (b.map GI.toC)).re| ≤ (l1sum a : ℝ) * r := by
  induction a generalizing z b with
  | nil => simp [cdot, l1sum]
  | cons x a ih =>
    rcases z with _ | ⟨u, z⟩
    · simp at hlen
    rcases b with _ | ⟨v, b⟩
    · simp at hlen'
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen hlen'
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have hrest : ∀ i < a.length, |(z.getD i 0 - (b.getD i default).toC).re| ≤ r ∧
        |(z.getD i 0 - (b.getD i default).toC).im| ≤ r := by
      intro i hi
      have := h (i + 1) (by simp; omega)
      simpa using this
    have ih' := ih z b hlen hlen' hrest
    simp only [List.map_cons, cdot, Complex.add_re, l1sum, Nat.cast_add]
    have hx : |(x.toC * u).re - (x.toC * v.toC).re| ≤ (x.l1 : ℝ) * r := by
      have : (x.toC * u).re - (x.toC * v.toC).re = (x.toC * (u - v.toC)).re := by
        simp [mul_sub]
      rw [this]; exact GI.abs_re_mul_le x _ r h0.1 h0.2
    calc |(x.toC * u).re + (cdot (a.map GI.toC) z).re - ((x.toC * v.toC).re + (cdot (a.map GI.toC) (b.map GI.toC)).re)|
        = |((x.toC * u).re - (x.toC * v.toC).re) + ((cdot (a.map GI.toC) z).re -
            (cdot (a.map GI.toC) (b.map GI.toC)).re)| := by ring_nf
      _ ≤ |(x.toC * u).re - (x.toC * v.toC).re| + |(cdot (a.map GI.toC) z).re -
            (cdot (a.map GI.toC) (b.map GI.toC)).re| := abs_add_le _ _
      _ ≤ (x.l1 : ℝ) * r + (l1sum a : ℝ) * r := add_le_add hx ih'
      _ = ((x.l1 : ℝ) + (l1sum a : ℝ)) * r := by ring

/-! ### Rounding and dyadics -/

lemma ceilDiv_ge (a d : ℤ) (hd : 0 < d) : (a : ℝ) / d ≤ (ceilDiv a d : ℝ) := by
  unfold ceilDiv
  have h := Int.ediv_mul_le (-a) (ne_of_gt hd)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  have : ((-a) / d * d : ℤ) ≤ -a := h
  have : (((-a) / d : ℤ) : ℝ) * d ≤ -a := by exact_mod_cast this
  push_cast
  linarith

/-- Value of a dyadic. -/
noncomputable def Dy.val (a : Dy) : ℝ := (a.m : ℝ) / 2 ^ a.e

lemma Dy.up_val (a : Dy) (E : ℕ) (h : a.e ≤ E) : ((a.up E : ℤ) : ℝ) = a.val * 2 ^ E := by
  unfold Dy.up Dy.val
  push_cast
  rw [show (2 : ℝ) ^ E = 2 ^ (E - a.e) * 2 ^ a.e by rw [← pow_add]; congr 1; omega]
  field_simp

@[simp] lemma Dy.val_add (a b : Dy) : (a.add b).val = a.val + b.val := by
  have h1 := Dy.up_val a (max a.e b.e) (le_max_left _ _)
  have h2 := Dy.up_val b (max a.e b.e) (le_max_right _ _)
  show ((a.up (max a.e b.e) + b.up (max a.e b.e) : ℤ) : ℝ) / 2 ^ (max a.e b.e) = a.val + b.val
  push_cast
  rw [h1, h2]
  field_simp

@[simp] lemma Dy.val_neg (a : Dy) : a.neg.val = -a.val := by
  simp [Dy.neg, Dy.val, neg_div]

@[simp] lemma Dy.val_mul (a b : Dy) : (a.mul b).val = a.val * b.val := by
  simp only [Dy.mul, Dy.val]
  push_cast
  rw [pow_add]; field_simp

@[simp] lemma Dy.val_ofInt (z : ℤ) : (Dy.ofInt z).val = z := by simp [Dy.ofInt, Dy.val]

lemma Dy.le_iff (a b : Dy) : a.le b = true ↔ a.val ≤ b.val := by
  unfold Dy.le
  simp only [decide_eq_true_eq]
  have h1 := Dy.up_val a (max a.e b.e) (le_max_left _ _)
  have h2 := Dy.up_val b (max a.e b.e) (le_max_right _ _)
  rw [← Int.cast_le (R := ℝ), h1, h2]
  constructor
  · intro h; exact le_of_mul_le_mul_right h (by positivity)
  · intro h; exact mul_le_mul_of_nonneg_right h (by positivity)

lemma Dy.lt_iff (a b : Dy) : a.lt b = true ↔ a.val < b.val := by
  unfold Dy.lt
  simp only [decide_eq_true_eq]
  have h1 := Dy.up_val a (max a.e b.e) (le_max_left _ _)
  have h2 := Dy.up_val b (max a.e b.e) (le_max_right _ _)
  rw [← Int.cast_lt (R := ℝ), h1, h2]
  constructor
  · intro h; exact lt_of_mul_lt_mul_right h (by positivity)
  · intro h; exact mul_lt_mul_of_pos_right h (by positivity)

lemma Dy.val_min (a b : Dy) : (Dy.min a b).val = Min.min a.val b.val := by
  unfold Dy.min
  split
  · rename_i h; rw [Dy.le_iff] at h; exact (min_eq_left h).symm
  · rename_i h
    rw [Bool.not_eq_true, ← Bool.not_eq_true, Dy.le_iff, not_le] at h
    exact (min_eq_right h.le).symm

lemma Dy.pos_iff (a : Dy) : a.pos = true ↔ 0 < a.val := by
  unfold Dy.pos Dy.val
  simp only [decide_eq_true_eq]
  constructor
  · intro h; exact div_pos (by exact_mod_cast h) (by positivity)
  · intro h
    have := (div_pos_iff_of_pos_right (show (0 : ℝ) < 2 ^ a.e by positivity)).mp h
    exact_mod_cast this

lemma Dy.divUp_ge (a b : Dy) (k : ℕ) (hb : 0 < b.m) : a.val / b.val ≤ (Dy.divUp a b k).val := by
  unfold Dy.divUp Dy.val
  simp only
  have hd : (0 : ℤ) < b.m * ((2 ^ a.e : ℕ) : ℤ) := mul_pos hb (by positivity)
  have h := ceilDiv_ge (a.m * ((2 ^ (b.e + k) : ℕ) : ℤ)) (b.m * ((2 ^ a.e : ℕ) : ℤ)) hd
  have hbm : (0 : ℝ) < b.m := by exact_mod_cast hb
  calc (a.m : ℝ) / 2 ^ a.e / ((b.m : ℝ) / 2 ^ b.e)
      = ((a.m * ((2 ^ (b.e + k) : ℕ) : ℤ) : ℤ) : ℝ) / ((b.m * ((2 ^ a.e : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ k := by
        push_cast; rw [pow_add]; field_simp
    _ ≤ (ceilDiv (a.m * ((2 ^ (b.e + k) : ℕ) : ℤ)) (b.m * ((2 ^ a.e : ℕ) : ℤ)) : ℝ) / 2 ^ k := by
        gcongr

lemma Dy.val_mid (a b : Dy) : (Dy.mid a b).val = (a.val + b.val) / 2 := by
  have := Dy.val_add a b
  unfold Dy.mid
  simp only [Dy.val] at this ⊢
  rw [pow_succ, ← this]; field_simp

/-! ### Integer square root and factorial -/

lemma sqrtUp_spec (n : ℕ) : n ≤ sqrtUp n * sqrtUp n := by
  unfold sqrtUp
  simp only
  split
  · assumption
  · split
    · assumption
    · rcases n with _ | n
      · simp
      · exact Nat.le_mul_self _

lemma fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial_succ, ih]

end Erdos513.Certificates.IntervalKernel
