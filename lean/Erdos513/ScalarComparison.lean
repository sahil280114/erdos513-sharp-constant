/-
Scalar inequalities used in Section12 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.

These are closed scalar/norm inequalities. Their application to the actual
Fourier expansion requires the analytic remainder and spectral estimates.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

namespace Erdos513.ScalarComparison

noncomputable section

/-- The square-retention inequality, in every normed additive commutative group. -/
theorem norm_sq_retention {E : Type*} [NormedAddCommGroup E]
    (x y : E) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) :
    h * ‖x‖ ^ 2 - h / (1 - h) * ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
  have hd : 0 < 1 - h := sub_pos.mpr hh1
  have hn : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    calc
      ‖x‖ = ‖x + y - y‖ := by simp
      _ ≤ ‖x + y‖ + ‖y‖ := norm_sub_le _ _
  have hsq : ‖x‖ ^ 2 ≤ (‖x + y‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x) hn 2
  have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg hh0 hd.le)
  apply (mul_le_mul_iff_right₀ hd).mp
  field_simp
  nlinarith [sq_nonneg ((1 - h) * ‖x + y‖ - h * ‖y‖)]

/-- A pointwise quadratic test is below its cap once the derivative is controlled
by the available deficit and the scalar retention budget is at most one. -/
theorem test_le_cap {C F g K c γ Dmax : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hγ : 0 < γ)
    (hF : F ≤ C) (hD : C - F ≤ Dmax)
    (hg : γ * g ^ 2 ≤ C - F)
    (hbudget : K * Dmax + c / γ ≤ 1) :
    F + K * (F - C) ^ 2 + c * g ^ 2 ≤ C := by
  have hdef : 0 ≤ C - F := sub_nonneg.mpr hF
  have hsq : (C - F) ^ 2 ≤ Dmax * (C - F) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hsq hK
  have h2 := mul_le_mul_of_nonneg_right hbudget hdef
  have hg' : g ^ 2 ≤ (C - F) / γ := (le_div_iff₀ hγ).mpr (by nlinarith [hg])
  have h3 := mul_le_mul_of_nonneg_left hg' hc
  have hcancel : c * ((C - F) / γ) = (c / γ) * (C - F) := by ring
  rw [hcancel] at h3
  nlinarith

/-- Positive determinant and first diagonal certify a real symmetric 2x2 form. -/
theorem quadratic_positive {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    {x y : ℝ} (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
      (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  have hp : 0 < (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := hne.resolve_right (by simpa [hy])
      simp only [hy, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hy))
  rw [← hid] at hp
  exact pos_of_mul_pos_right hp ha.le

/-- Convex combinations preserve a uniform quadratic lower bound. -/
theorem convex_quadratic_bound {u v lower weight : ℝ}
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) (hu : lower ≤ u) (hv : lower ≤ v) :
    lower ≤ weight * u + (1 - weight) * v := by
  have h1 := mul_le_mul_of_nonneg_left hu hw0
  have h2 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hw1)
  nlinarith

def epsilon : ℝ := 101 / 4000
def amplitude : ℝ := 171 / 100
def valueFirst : ℝ := 13 / 5
def derivativeFirst : ℝ := 91 / 10
def valueSecond : ℝ := 211 / 100
def derivativeSecond : ℝ := 111 / 10
def valueThird : ℝ := 161 / 50
def deficitMax : ℝ := 111 / 500
def centralRetention : ℝ := 24 / 25

def gamma (s L : ℝ) : ℝ := s - L * s ^ 2 / 2
def derivativeCap (b : ℝ) : ℝ :=
  2 * epsilon * (amplitude * derivativeFirst + b * valueFirst +
    epsilon * valueFirst * derivativeFirst)
def valueError : ℝ := epsilon * (2 * amplitude * valueSecond + valueFirst ^ 2)
def derivativeError (b : ℝ) : ℝ :=
  2 * epsilon * (amplitude * derivativeSecond + b * valueSecond +
    valueFirst * derivativeFirst)
def errorBudget (K c b p q : ℝ) : ℝ :=
  2 * amplitude * epsilon * valueThird +
  centralRetention / (1 - centralRetention) * (epsilon * valueSecond) ^ 2 +
  K * p / (1 - p) * valueError ^ 2 +
  c * q / (1 - q) * derivativeError b ^ 2

theorem deficit_bound :
    2 * amplitude * valueFirst * epsilon - (valueFirst * epsilon) ^ 2 < deficitMax := by
  norm_num [amplitude, valueFirst, epsilon, deficitMax]

/-- All scalar checks at angle zero, including the reported positive error margin. -/
theorem zero_angle_constants :
    0 < gamma (1 / 6) 6 ∧
    (1 / 6) * derivativeCap 0 < 3 / 20 ∧
    (14 / 5) * deficitMax + (31 / 1000) / gamma (1 / 6) 6 < 1 ∧
    (24721 / 1000000 : ℝ) <
      1 - errorBudget (14 / 5) (31 / 1000) 0 (5 / 8) (1 / 4) := by
  norm_num [gamma, derivativeCap, errorBudget, deficitMax, epsilon, amplitude,
    valueFirst, derivativeFirst, valueSecond, derivativeSecond, valueThird,
    centralRetention, valueError, derivativeError]

/-- All scalar checks at the interior active angles. -/
theorem interior_angle_constants :
    0 < gamma (7 / 100) 14 ∧
    (7 / 100) * derivativeCap (6 / 5) < 7 / 100 ∧
    (1 / 5) * deficitMax + (17 / 500) / gamma (7 / 100) 14 < 1 ∧
    (64883 / 1000000 : ℝ) <
      1 - errorBudget (1 / 5) (17 / 500) (6 / 5) (7 / 10) (3 / 4) := by
  norm_num [gamma, derivativeCap, errorBudget, deficitMax, epsilon, amplitude,
    valueFirst, derivativeFirst, valueSecond, derivativeSecond, valueThird,
    centralRetention, valueError, derivativeError]

end

end Erdos513.ScalarComparison
