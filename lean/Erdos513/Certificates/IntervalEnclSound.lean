/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modifications (24 November 2026): dedicated certificate namespace and narrow
local imports. The arithmetic and soundness proofs are otherwise preserved.
-/
/-
Soundness of the enclosures of Mt51aCert.Encl: products with outward rounding, and the Taylor enclosures of
`e^{ix}` and `e^{x}` (remainder from `Complex.exp_bound'`).
-/
import Erdos513.Certificates.IntervalBasic
import Erdos513.Certificates.IntervalEncl
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Erdos513.Certificates.IntervalKernel

open Complex

/-- `e` encloses the complex number `z` at scale `2^-E` (componentwise). -/
def CE.Encl (E : ℕ) (e : CE) (z : ℂ) : Prop :=
  |z.re - (e.c.re : ℝ) / 2 ^ E| ≤ (e.r : ℝ) / 2 ^ E ∧ |z.im - (e.c.im : ℝ) / 2 ^ E| ≤ (e.r : ℝ) / 2 ^ E

/-- `e` encloses the real number `x` at scale `2^-E`. -/
def RE.Encl (E : ℕ) (e : RE) (x : ℝ) : Prop := |x - (e.c : ℝ) / 2 ^ E| ≤ (e.r : ℝ) / 2 ^ E

/-- Floor division by `2^E`: `|a / 2^{2E} - ⌊a / 2^E⌋ / 2^E| ≤ 1 / 2^E`. -/
lemma floor_div_pow (E : ℕ) (a : ℤ) :
    |(a : ℝ) / 2 ^ E / 2 ^ E - ((a / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E| ≤ 1 / 2 ^ E := by
  have hp : (0 : ℤ) < ((2 ^ E : ℕ) : ℤ) := by positivity
  have h1 := Int.ediv_mul_le a (ne_of_gt hp)
  have h2 := Int.lt_ediv_add_one_mul_self a hp
  set q : ℤ := a / ((2 ^ E : ℕ) : ℤ)
  have c1 : (q : ℝ) * 2 ^ E ≤ a := by exact_mod_cast h1
  have c2 : (a : ℝ) < ((q : ℝ) + 1) * 2 ^ E := by exact_mod_cast h2
  have hP : (0 : ℝ) < 2 ^ E := by positivity
  have key : (a : ℝ) / 2 ^ E / 2 ^ E - q / 2 ^ E = ((a : ℝ) - q * 2 ^ E) / (2 ^ E * 2 ^ E) := by
    field_simp
  rw [key, abs_le]
  constructor
  · have : 0 ≤ ((a : ℝ) - q * 2 ^ E) / (2 ^ E * 2 ^ E) := div_nonneg (by linarith) (by positivity)
    have : (0 : ℝ) ≤ 1 / 2 ^ E := by positivity
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) / 2 ^ E * (2 ^ E * 2 ^ E) = 2 ^ E := by field_simp
    rw [this]; linarith

/-- `x / 2^E ≤ ⌊x / 2^E⌋ + 1` for naturals. -/
lemma nat_div_pow_le (E : ℕ) (x : ℕ) : (x : ℝ) / 2 ^ E ≤ ((x / 2 ^ E : ℕ) : ℝ) + 1 := by
  have hp : 0 < 2 ^ E := by positivity
  have h1 := Nat.div_add_mod x (2 ^ E)
  have h2 := Nat.mod_lt x hp
  have hx : (x : ℝ) = 2 ^ E * ((x / 2 ^ E : ℕ) : ℝ) + ((x % 2 ^ E : ℕ) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) h1
    push_cast at this
    linarith
  have h2' : ((x % 2 ^ E : ℕ) : ℝ) < 2 ^ E := by exact_mod_cast h2
  rw [div_le_iff₀ (by positivity), hx]
  nlinarith

/-- Error of a product of two approximated numbers. -/
lemma prod_err (x y X Y rx ry : ℝ) (hx : |x - X| ≤ rx) (hy : |y - Y| ≤ ry) :
    |x * y - X * Y| ≤ |X| * ry + |Y| * rx + rx * ry := by
  have e : x * y - X * Y = X * (y - Y) + (x - X) * Y + (x - X) * (y - Y) := by ring
  rw [e]
  have h1 : |X * (y - Y)| ≤ |X| * ry := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have h2 : |(x - X) * Y| ≤ |Y| * rx := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h3 : |(x - X) * (y - Y)| ≤ rx * ry := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
  calc |X * (y - Y) + (x - X) * Y + (x - X) * (y - Y)| ≤ |X * (y - Y)| + |(x - X) * Y| + |(x - X) * (y - Y)| :=
        le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

lemma CE.mul_encl (E : ℕ) (a b : CE) (z w : ℂ) (ha : a.Encl E z) (hb : b.Encl E w) :
    (CE.mul E a b).Encl E (z * w) := by
  obtain ⟨har, hai⟩ := ha
  obtain ⟨hbr, hbi⟩ := hb
  set P : ℝ := 2 ^ E with hP
  have hP0 : (0 : ℝ) < P := by positivity
  set Ar : ℝ := (a.c.re : ℝ) / P
  set Ai : ℝ := (a.c.im : ℝ) / P
  set Br : ℝ := (b.c.re : ℝ) / P
  set Bi : ℝ := (b.c.im : ℝ) / P
  set ra : ℝ := (a.r : ℝ) / P
  set rb : ℝ := (b.r : ℝ) / P
  have p1 := prod_err z.re w.re Ar Br ra rb har hbr
  have p2 := prod_err z.im w.im Ai Bi ra rb hai hbi
  have p3 := prod_err z.re w.im Ar Bi ra rb har hbi
  have p4 := prod_err z.im w.re Ai Br ra rb hai hbr
  have hl1a : |Ar| + |Ai| = (a.c.l1 : ℝ) / P := by
    simp only [Ar, Ai, abs_div, abs_of_pos hP0, GI.l1_cast]; ring
  have hl1b : |Br| + |Bi| = (b.c.l1 : ℝ) / P := by
    simp only [Br, Bi, abs_div, abs_of_pos hP0, GI.l1_cast]; ring
  have hsum : (a.c.l1 : ℝ) / P * rb + (b.c.l1 : ℝ) / P * ra + 2 * ra * rb =
      ((a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r : ℕ) : ℝ) / P / P := by
    simp only [ra, rb]; push_cast; field_simp
  have hR := nat_div_pow_le E (a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r)
  have hR' : ((a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r : ℕ) : ℝ) / P / P ≤
      (((a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r) / 2 ^ E : ℕ) + 1 : ℝ) / P := by
    rw [div_le_div_iff_of_pos_right hP0]; exact hR
  unfold CE.mul CE.Encl
  simp only [GI.mul]
  constructor
  · have hfl := floor_div_pow E (a.c.re * b.c.re - a.c.im * b.c.im)
    have hc : ((a.c.re * b.c.re - a.c.im * b.c.im : ℤ) : ℝ) / 2 ^ E / 2 ^ E = Ar * Br - Ai * Bi := by
      simp only [Ar, Br, Ai, Bi, P]; push_cast; field_simp
    rw [hc] at hfl
    rw [Complex.mul_re]
    calc |z.re * w.re - z.im * w.im - (((a.c.re * b.c.re - a.c.im * b.c.im) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E|
        ≤ |(z.re * w.re - Ar * Br) - (z.im * w.im - Ai * Bi)| +
          |Ar * Br - Ai * Bi - (((a.c.re * b.c.re - a.c.im * b.c.im) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E| := by
          rw [show z.re * w.re - z.im * w.im - (((a.c.re * b.c.re - a.c.im * b.c.im) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E
            = ((z.re * w.re - Ar * Br) - (z.im * w.im - Ai * Bi)) +
              (Ar * Br - Ai * Bi - (((a.c.re * b.c.re - a.c.im * b.c.im) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E) by ring]
          exact abs_add_le _ _
      _ ≤ (|Ar| * rb + |Br| * ra + ra * rb) + (|Ai| * rb + |Bi| * ra + ra * rb) + 1 / P :=
          add_le_add (le_trans (abs_sub _ _) (add_le_add p1 p2)) hfl
      _ = (|Ar| + |Ai|) * rb + (|Br| + |Bi|) * ra + 2 * ra * rb + 1 / P := by ring
      _ = ((a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r : ℕ) : ℝ) / P / P + 1 / P := by rw [hl1a, hl1b, hsum]
      _ ≤ (((a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r) / 2 ^ E : ℕ) + 1 : ℝ) / P + 1 / P := by gcongr
      _ = ((((a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r) / 2 ^ E + 2 : ℕ)) : ℝ) / 2 ^ E := by
          push_cast; simp only [P]; ring
  · have hfl := floor_div_pow E (a.c.re * b.c.im + a.c.im * b.c.re)
    have hc : ((a.c.re * b.c.im + a.c.im * b.c.re : ℤ) : ℝ) / 2 ^ E / 2 ^ E = Ar * Bi + Ai * Br := by
      simp only [Ar, Br, Ai, Bi, P]; push_cast; field_simp
    rw [hc] at hfl
    rw [Complex.mul_im]
    calc |z.re * w.im + z.im * w.re - (((a.c.re * b.c.im + a.c.im * b.c.re) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E|
        ≤ |(z.re * w.im - Ar * Bi) + (z.im * w.re - Ai * Br)| +
          |Ar * Bi + Ai * Br - (((a.c.re * b.c.im + a.c.im * b.c.re) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E| := by
          rw [show z.re * w.im + z.im * w.re - (((a.c.re * b.c.im + a.c.im * b.c.re) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E
            = ((z.re * w.im - Ar * Bi) + (z.im * w.re - Ai * Br)) +
              (Ar * Bi + Ai * Br - (((a.c.re * b.c.im + a.c.im * b.c.re) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E) by ring]
          exact abs_add_le _ _
      _ ≤ (|Ar| * rb + |Bi| * ra + ra * rb) + (|Ai| * rb + |Br| * ra + ra * rb) + 1 / P :=
          add_le_add (le_trans (abs_add_le _ _) (add_le_add p3 p4)) hfl
      _ = (|Ar| + |Ai|) * rb + (|Br| + |Bi|) * ra + 2 * ra * rb + 1 / P := by ring
      _ = ((a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r : ℕ) : ℝ) / P / P + 1 / P := by rw [hl1a, hl1b, hsum]
      _ ≤ (((a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r) / 2 ^ E : ℕ) + 1 : ℝ) / P + 1 / P := by gcongr
      _ = ((((a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r) / 2 ^ E + 2 : ℕ)) : ℝ) / 2 ^ E := by
          push_cast; simp only [P]; ring

lemma RE.mul_encl (E : ℕ) (a b : RE) (x y : ℝ) (ha : a.Encl E x) (hb : b.Encl E y) :
    (RE.mul E a b).Encl E (x * y) := by
  unfold RE.Encl at ha hb
  set P : ℝ := 2 ^ E with hP
  have hP0 : (0 : ℝ) < P := by positivity
  have p := prod_err x y ((a.c : ℝ) / P) ((b.c : ℝ) / P) ((a.r : ℝ) / P) ((b.r : ℝ) / P) ha hb
  have hfl := floor_div_pow E (a.c * b.c)
  have hc : ((a.c * b.c : ℤ) : ℝ) / 2 ^ E / 2 ^ E = (a.c : ℝ) / P * ((b.c : ℝ) / P) := by
    simp only [P]; push_cast; field_simp
  rw [hc] at hfl
  have hsum : |(a.c : ℝ) / P| * ((b.r : ℝ) / P) + |(b.c : ℝ) / P| * ((a.r : ℝ) / P) + (a.r : ℝ) / P * ((b.r : ℝ) / P)
      = ((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r : ℕ) : ℝ) / P / P := by
    simp only [abs_div, abs_of_pos hP0]; push_cast
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]; field_simp
  have hR := nat_div_pow_le E (a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r)
  have hR' : ((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r : ℕ) : ℝ) / P / P ≤
      (((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) / 2 ^ E : ℕ) + 1 : ℝ) / P := by
    rw [div_le_div_iff_of_pos_right hP0]; exact hR
  unfold RE.mul RE.Encl
  simp only
  calc |x * y - (((a.c * b.c) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E|
      ≤ |x * y - (a.c : ℝ) / P * ((b.c : ℝ) / P)| +
        |(a.c : ℝ) / P * ((b.c : ℝ) / P) - (((a.c * b.c) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E| := by
        rw [show x * y - (((a.c * b.c) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E =
          (x * y - (a.c : ℝ) / P * ((b.c : ℝ) / P)) +
          ((a.c : ℝ) / P * ((b.c : ℝ) / P) - (((a.c * b.c) / ((2 ^ E : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E) by ring]
        exact abs_add_le _ _
    _ ≤ ((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r : ℕ) : ℝ) / P / P + 1 / P := by
        rw [← hsum]; exact add_le_add p hfl
    _ ≤ (((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) / 2 ^ E : ℕ) + 1 : ℝ) / P + 1 / P := by gcongr
    _ = ((((a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) / 2 ^ E + 2 : ℕ)) : ℝ) / 2 ^ E := by
        push_cast; simp only [P]; ring

/-! ### Taylor enclosures -/

/-- The complex number `s0 - s2 + i (s1 - s3)` of the four bins. -/
noncomputable def binC (s : ℤ × ℤ × ℤ × ℤ) : ℂ := ((s.1 - s.2.2.1 : ℤ) : ℂ) + ((s.2.1 - s.2.2.2 : ℤ) : ℂ) * I

/-- The real number `s0 + s1 + s2 + s3`. -/
noncomputable def binR (s : ℤ × ℤ × ℤ × ℤ) : ℝ := ((s.1 + s.2.1 + s.2.2.1 + s.2.2.2 : ℤ) : ℝ)

lemma I_pow_mod (m : ℕ) : I ^ m = I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- One step of `taylorTerms` adds `i^j · term` to `binC` and `term` to `binR`. -/
lemma binAdd_spec (j : ℕ) (term : ℤ) (acc : ℤ × ℤ × ℤ × ℤ) :
    binC (binAdd j term acc) = binC acc + I ^ j * (term : ℂ) ∧ binR (binAdd j term acc) = binR acc + (term : ℝ) := by
  obtain ⟨s0, s1, s2, s3⟩ := acc
  rw [I_pow_mod]
  have h4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · simp only [binAdd, h, binC, binR]
    constructor
    · push_cast; ring
    · push_cast; ring
  · simp only [binAdd, h, binC, binR]
    constructor
    · push_cast; ring
    · push_cast; ring
  · simp only [binAdd, h, binC, binR]
    constructor
    · push_cast; rw [Complex.I_sq]; ring
    · push_cast; ring
  · simp only [binAdd, h, binC, binR]
    constructor
    · push_cast; rw [pow_succ, Complex.I_sq]; ring
    · push_cast; ring

lemma taylorTerms_spec (p : ℤ) (q n : ℕ) (hq : 0 < q) :
    ∀ (m f : ℕ) (acc : ℤ × ℤ × ℤ × ℤ), m ≤ n → (1 ≤ m → f * (m - 1).factorial = (n - 1).factorial) →
      binC (taylorTerms p q n m f acc) = binC acc + ((q : ℂ) ^ (n - 1) * (n - 1).factorial) *
          ∑ k ∈ Finset.range m, (I * ((p : ℂ) / q)) ^ k / k.factorial ∧
      binR (taylorTerms p q n m f acc) = binR acc + ((q : ℝ) ^ (n - 1) * (n - 1).factorial) *
          ∑ k ∈ Finset.range m, ((p : ℝ) / q) ^ k / k.factorial := by
  intro m
  induction m with
  | zero => intro f acc _ _; simp [taylorTerms]
  | succ m ih =>
    intro f acc hmn hf
    have hf' : f * m.factorial = (n - 1).factorial := by simpa using hf (by omega)
    have hst := binAdd_spec m (p ^ m * ((q ^ (n - 1 - m) * f : ℕ) : ℤ)) acc
    simp only [taylorTerms]
    obtain ⟨ih1, ih2⟩ := ih (f * m) _ (by omega) (fun h1 => by
      rw [Nat.mul_assoc, Nat.mul_factorial_pred (by omega : m ≠ 0)]; exact hf')
    rw [ih1, ih2, hst.1, hst.2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hfR : (f : ℝ) = ((n - 1).factorial : ℝ) / m.factorial := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast hf'
    have hpow : (q : ℝ) ^ (n - 1 - m) = (q : ℝ) ^ (n - 1) / (q : ℝ) ^ m := by
      rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
    constructor
    · have hqC : (q : ℂ) ^ (n - 1 - m) = (q : ℂ) ^ (n - 1) / (q : ℂ) ^ m := by
        rw [eq_div_iff (by exact_mod_cast pow_ne_zero _ hq.ne'), ← pow_add]; congr 1; omega
      have hfC : (f : ℂ) = ((n - 1).factorial : ℂ) / m.factorial := by
        rw [eq_div_iff (by exact_mod_cast (Nat.factorial_pos m).ne')]; exact_mod_cast hf'
      push_cast
      rw [hqC, hfC, mul_pow, div_pow]
      have : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      ring
    · push_cast
      rw [hpow, hfR, div_pow]
      field_simp
      ring

/-- `|a / D - ⌊a 2^E / D⌋ / 2^E| ≤ 1 / 2^E` for `D > 0`. -/
lemma floor_div_scale (E : ℕ) (a : ℤ) (D : ℕ) (hD : 0 < D) :
    |(a : ℝ) / D - ((a * ((2 ^ E : ℕ) : ℤ) / (D : ℤ) : ℤ) : ℝ) / 2 ^ E| ≤ 1 / 2 ^ E := by
  have hD' : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have h1 := Int.ediv_mul_le (a * ((2 ^ E : ℕ) : ℤ)) (ne_of_gt hD')
  have h2 := Int.lt_ediv_add_one_mul_self (a * ((2 ^ E : ℕ) : ℤ)) hD'
  set q : ℤ := a * ((2 ^ E : ℕ) : ℤ) / (D : ℤ)
  have c1 : (q : ℝ) * D ≤ a * 2 ^ E := by exact_mod_cast h1
  have c2 : (a : ℝ) * 2 ^ E < ((q : ℝ) + 1) * D := by exact_mod_cast h2
  have hP : (0 : ℝ) < 2 ^ E := by positivity
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hP (by positivity)]
    nlinarith
  · rw [sub_le_iff_le_add, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hDr (by positivity)]
    nlinarith

/-- The Taylor remainder bound in the form used by the radius. -/
lemma taylor_rem_le (E : ℕ) (p : ℤ) (q n : ℕ) (hq : 0 < q) :
    ((|(p : ℝ)| / q) ^ n / n.factorial * 2) ≤
      (((2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * fact n) : ℕ) + 1 : ℝ) / 2 ^ E := by
  rw [fact_eq]
  have hden : 0 < q ^ n * n.factorial := Nat.mul_pos (pow_pos hq n) (Nat.factorial_pos n)
  have h1 := Nat.div_add_mod (2 * p.natAbs ^ n * 2 ^ E) (q ^ n * n.factorial)
  have h2 := Nat.mod_lt (2 * p.natAbs ^ n * 2 ^ E) hden
  set Q := (2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * n.factorial)
  set R := (2 * p.natAbs ^ n * 2 ^ E) % (q ^ n * n.factorial)
  have e1 : ((2 * p.natAbs ^ n * 2 ^ E : ℕ) : ℝ) = (q ^ n * n.factorial : ℕ) * (Q : ℝ) + R := by
    have := congrArg (Nat.cast (R := ℝ)) h1; push_cast at this ⊢; linarith
  have e2 : (R : ℝ) < (q ^ n * n.factorial : ℕ) := by exact_mod_cast h2
  have hP : (0 : ℝ) < 2 ^ E := by positivity
  have hdr : (0 : ℝ) < ((q ^ n * n.factorial : ℕ) : ℝ) := by exact_mod_cast hden
  rw [le_div_iff₀ hP]
  have habs : |(p : ℝ)| = ((p.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs, div_pow]
  have key : ((p.natAbs : ℕ) : ℝ) ^ n / (q : ℝ) ^ n / n.factorial * 2 * 2 ^ E =
      ((2 * p.natAbs ^ n * 2 ^ E : ℕ) : ℝ) / ((q ^ n * n.factorial : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [key, div_le_iff₀ hdr, e1]
  nlinarith

/-- **Taylor enclosure of `e^{ix}`**, `x = p/q`, valid when `2|p| ≤ (n+1) q`. -/
theorem cisTaylor_encl (E : ℕ) (p : ℤ) (q n : ℕ) (hq : 0 < q) (hn : 1 ≤ n) (hpq : 2 * |p| ≤ ((n + 1 : ℕ) : ℤ) * q) :
    (cisTaylor E p q n).Encl E (exp (((p : ℝ) / q : ℝ) * I)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set x : ℝ := (p : ℝ) / q with hx
  have hnorm : ‖(x : ℂ) * I‖ = |(p : ℝ)| / q := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hx, abs_div,
      abs_of_pos hqR]
  have hb := Complex.exp_bound' (x := (x : ℂ) * I) (n := n) (by
    rw [hnorm, div_div, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) * |(p : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) * q := by
      have := hpq; rw [← Int.cast_abs] at *; exact_mod_cast this
    push_cast at this ⊢; nlinarith)
  rw [hnorm] at hb
  obtain ⟨hs1, -⟩ := taylorTerms_spec p q n hq n 1 (0, 0, 0, 0) le_rfl (fun _ => by simp)
  rcases hT : taylorTerms p q n n 1 (0, 0, 0, 0) with ⟨s0, s1, s2, s3⟩
  rw [hT] at hs1
  have hD : 0 < q ^ (n - 1) * fact (n - 1) := Nat.mul_pos (pow_pos hq _) (by rw [fact_eq]; exact Nat.factorial_pos _)
  have hDC : ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℂ) = (q : ℂ) ^ (n - 1) * (n - 1).factorial := by
    push_cast; rw [fact_eq]
  set S := ∑ k ∈ Finset.range n, (I * ((p : ℂ) / q)) ^ k / k.factorial
  have hS : ∑ m ∈ Finset.range n, ((x : ℂ) * I) ^ m / m.factorial = S := by
    simp only [S, hx]; congr 1; funext k; push_cast; ring_nf
  rw [hS] at hb
  have hbin : binC (s0, s1, s2, s3) = ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℂ) * S := by
    rw [hs1, hDC]; simp [binC]
  have hDR : (0 : ℝ) < ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℝ) := by exact_mod_cast hD
  have hSre : S.re = ((s0 - s2 : ℤ) : ℝ) / ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℝ) := by
    have := congrArg Complex.re hbin
    simp only [binC, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, mul_one, Complex.natCast_re, Complex.natCast_im, zero_mul] at this
    rw [eq_div_iff hDR.ne']; push_cast at this ⊢; linarith
  have hSim : S.im = ((s1 - s3 : ℤ) : ℝ) / ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℝ) := by
    have := congrArg Complex.im hbin
    simp only [binC, Complex.add_im, Complex.intCast_re, Complex.mul_im, Complex.intCast_im, Complex.I_re,
      Complex.I_im, mul_zero, add_zero, mul_one, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_add] at this
    rw [eq_div_iff hDR.ne']; push_cast at this ⊢; linarith
  have hrem := taylor_rem_le E p q n hq
  unfold cisTaylor CE.Encl
  rw [hT]
  simp only
  constructor
  · have hfl := floor_div_scale E (s0 - s2) (q ^ (n - 1) * fact (n - 1)) hD
    rw [← hSre] at hfl
    have hre : |(exp ((x : ℂ) * I)).re - S.re| ≤ (|(p : ℝ)| / q) ^ n / n.factorial * 2 :=
      le_trans (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _) hb
    calc |(exp ((x : ℂ) * I)).re - ((((s0 - s2) * ((2 ^ E : ℕ) : ℤ)) / ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E|
        ≤ |(exp ((x : ℂ) * I)).re - S.re| + |S.re - ((((s0 - s2) * ((2 ^ E : ℕ) : ℤ)) /
            ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E| := abs_sub_le _ _ _
      _ ≤ (((2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * fact n) : ℕ) + 1 : ℝ) / 2 ^ E + 1 / 2 ^ E :=
          add_le_add (le_trans hre hrem) (by exact_mod_cast hfl)
      _ = ((((2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * fact n) + 2 : ℕ)) : ℝ) / 2 ^ E := by push_cast; ring
  · have hfl := floor_div_scale E (s1 - s3) (q ^ (n - 1) * fact (n - 1)) hD
    rw [← hSim] at hfl
    have him : |(exp ((x : ℂ) * I)).im - S.im| ≤ (|(p : ℝ)| / q) ^ n / n.factorial * 2 :=
      le_trans (by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _) hb
    calc |(exp ((x : ℂ) * I)).im - ((((s1 - s3) * ((2 ^ E : ℕ) : ℤ)) / ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E|
        ≤ |(exp ((x : ℂ) * I)).im - S.im| + |S.im - ((((s1 - s3) * ((2 ^ E : ℕ) : ℤ)) /
            ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E| := abs_sub_le _ _ _
      _ ≤ (((2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * fact n) : ℕ) + 1 : ℝ) / 2 ^ E + 1 / 2 ^ E :=
          add_le_add (le_trans him hrem) (by exact_mod_cast hfl)
      _ = ((((2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * fact n) + 2 : ℕ)) : ℝ) / 2 ^ E := by push_cast; ring

/-- **Taylor enclosure of `e^x`**, `x = p/q`, valid when `2|p| ≤ (n+1) q`. -/
theorem expTaylor_encl (E : ℕ) (p : ℤ) (q n : ℕ) (hq : 0 < q) (hn : 1 ≤ n) (hpq : 2 * |p| ≤ ((n + 1 : ℕ) : ℤ) * q) :
    (expTaylor E p q n).Encl E (Real.exp ((p : ℝ) / q)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set x : ℝ := (p : ℝ) / q with hx
  have hnorm : ‖(x : ℂ)‖ = |(p : ℝ)| / q := by
    rw [Complex.norm_real, Real.norm_eq_abs, hx, abs_div, abs_of_pos hqR]
  have hb := Complex.exp_bound' (x := (x : ℂ)) (n := n) (by
    rw [hnorm, div_div, div_le_iff₀ (by positivity)]
    have : (2 : ℝ) * |(p : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) * q := by
      have := hpq; rw [← Int.cast_abs] at *; exact_mod_cast this
    push_cast at this ⊢; nlinarith)
  rw [hnorm] at hb
  obtain ⟨-, hs2⟩ := taylorTerms_spec p q n hq n 1 (0, 0, 0, 0) le_rfl (fun _ => by simp)
  rcases hT : taylorTerms p q n n 1 (0, 0, 0, 0) with ⟨s0, s1, s2, s3⟩
  rw [hT] at hs2
  have hD : 0 < q ^ (n - 1) * fact (n - 1) := Nat.mul_pos (pow_pos hq _) (by rw [fact_eq]; exact Nat.factorial_pos _)
  have hDR : (0 : ℝ) < ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℝ) := by exact_mod_cast hD
  set S := ∑ k ∈ Finset.range n, ((p : ℝ) / q) ^ k / k.factorial
  have hS : ∑ m ∈ Finset.range n, (x : ℂ) ^ m / m.factorial = (S : ℂ) := by
    simp only [S, hx]; push_cast; rfl
  rw [hS, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb
  have hSv : S = ((s0 + s1 + s2 + s3 : ℤ) : ℝ) / ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℝ) := by
    rw [eq_div_iff hDR.ne']
    have : binR (s0, s1, s2, s3) = ((q : ℝ) ^ (n - 1) * (n - 1).factorial) * S := by rw [hs2]; simp [binR]
    simp only [binR] at this; push_cast at this ⊢; rw [fact_eq]; linarith
  have hfl := floor_div_scale E (s0 + s1 + s2 + s3) (q ^ (n - 1) * fact (n - 1)) hD
  rw [← hSv] at hfl
  have hrem := taylor_rem_le E p q n hq
  unfold expTaylor RE.Encl
  rw [hT]
  simp only
  calc |Real.exp x - ((((s0 + s1 + s2 + s3) * ((2 ^ E : ℕ) : ℤ)) / ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E|
      ≤ |Real.exp x - S| + |S - ((((s0 + s1 + s2 + s3) * ((2 ^ E : ℕ) : ℤ)) /
          ((q ^ (n - 1) * fact (n - 1) : ℕ) : ℤ) : ℤ) : ℝ) / 2 ^ E| := abs_sub_le _ _ _
    _ ≤ (((2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * fact n) : ℕ) + 1 : ℝ) / 2 ^ E + 1 / 2 ^ E :=
        add_le_add (le_trans hb hrem) (by exact_mod_cast hfl)
    _ = ((((2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * fact n) + 2 : ℕ)) : ℝ) / 2 ^ E := by push_cast; ring

end Erdos513.Certificates.IntervalKernel
