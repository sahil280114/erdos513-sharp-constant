/- Rational enclosures of rational powers of positive rationals from exact
rational inequalities: `L ≤ x^(j/k) ≤ U` follows from `L^k ≤ x^j ≤ U^k`, for
any integer `j` (negative exponents included) and `k>0`. These are the
endpoint power enclosures of the fractional monomial factors (paper Section 8,
tex 439-440), used by the ninth Table S model.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos513.SurrogateS9Powers

theorem rpow_div_pow {x : ℝ} (hx : 0<x) (j : ℤ) {k : ℕ} (hk : k≠0) :
    (x^((j:ℝ)/(k:ℝ)))^k=x^j := by
  rw [←Real.rpow_natCast,←Real.rpow_mul hx.le,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk),
    Real.rpow_intCast]

/-- `L ≤ x^(j/k)` from `L^k ≤ x^j`. -/
theorem le_rpow_of_pow_le {x L : ℝ} (hx : 0<x) (hL : 0≤L) (j : ℤ) {k : ℕ} (hk : k≠0)
    (h : L^k≤x^j) : L≤x^((j:ℝ)/(k:ℝ)) :=
  (pow_le_pow_iff_left₀ hL (Real.rpow_pos_of_pos hx _).le hk).mp
    (h.trans_eq (rpow_div_pow hx j hk).symm)

/-- `x^(j/k) ≤ U` from `x^j ≤ U^k`. -/
theorem rpow_le_of_le_pow {x U : ℝ} (hx : 0<x) (hU : 0≤U) (j : ℤ) {k : ℕ} (hk : k≠0)
    (h : x^j≤U^k) : x^((j:ℝ)/(k:ℝ))≤U :=
  (pow_le_pow_iff_left₀ (Real.rpow_pos_of_pos hx _).le hU hk).mp
    ((rpow_div_pow hx j hk).trans_le h)

/-- An integer power of a rational, written with natural powers and one inverse
so that the kernel evaluates it by accelerated arithmetic. -/
def powQ (x : ℚ) (j : ℤ) : ℚ := if 0≤j then x^j.toNat else (x^(-j).toNat)⁻¹

theorem powQ_cast (x : ℚ) (j : ℤ) : ((powQ x j:ℚ):ℝ)=(x:ℝ)^j := by
  unfold powQ
  split_ifs with h
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · obtain ⟨n,rfl⟩ := Int.exists_eq_neg_ofNat (not_le.mp h).le
    simp

/-- The exact rational check of `lo ≤ x^r ≤ hi`: with `r=j/k` in lowest terms,
`0 ≤ lo`, `0 ≤ hi`, `lo^k ≤ x^j` and `x^j ≤ hi^k`. -/
def powerCheck (x r lo hi : ℚ) : Bool :=
  decide (0≤lo ∧ 0≤hi ∧ lo^r.den≤powQ x r.num ∧ powQ x r.num≤hi^r.den)

theorem powerCheck_nonneg {x r lo hi : ℚ} (h : powerCheck x r lo hi=true) : 0≤lo := by
  simp only [powerCheck,decide_eq_true_eq] at h
  exact h.1

/-- An accepted check encloses the genuine real power. -/
theorem powerCheck_sound {x r lo hi : ℚ} (hx : 0<x) (h : powerCheck x r lo hi=true) :
    (lo:ℝ)≤(x:ℝ)^(r:ℝ) ∧ (x:ℝ)^(r:ℝ)≤(hi:ℝ) := by
  simp only [powerCheck,decide_eq_true_eq] at h
  obtain ⟨hlo,hhi,h1,h2⟩ := h
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  have hr : (r:ℝ)=(r.num:ℝ)/(r.den:ℝ) := Rat.cast_def r
  have c1 := (Rat.cast_le (K:=ℝ)).mpr h1
  have c2 := (Rat.cast_le (K:=ℝ)).mpr h2
  rw [Rat.cast_pow,powQ_cast] at c1
  rw [Rat.cast_pow,powQ_cast] at c2
  rw [hr]
  exact ⟨le_rpow_of_pow_le hx' (by exact_mod_cast hlo) r.num r.den_nz c1,
    rpow_le_of_le_pow hx' (by exact_mod_cast hhi) r.num r.den_nz c2⟩

end Erdos513.SurrogateS9Powers
