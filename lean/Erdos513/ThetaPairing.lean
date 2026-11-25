/-
The bilateral circle profile and the actual theta series R.

This formalizes the pairing of Laurent indices n and -n-1 in Section 2 of
Howe--Huffman--Kohlmeyer--Kruer, using the natural-index representation proved
in ThetaBilateral.lean and the odd-angle recurrence in ThetaTrigonometric.lean.
-/
import Erdos513.ThetaBilateral
import Erdos513.ThetaTrigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Erdos513.Theta

open Filter
open scoped Topology

theorem coefficient_mul_arc_pow (q t : ℝ) (n : ℕ) :
    coefficient q t n * arc t ^ n = ((q : ℂ) * arc t) ^ triangular n := by
  rw [coefficient, mul_assoc, ← pow_add, mul_pow]
  congr 1
  congr 1
  simp [triangular, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

theorem paired_positive_term (q t : ℝ) (n : ℕ) (v : ℂ) :
    v * (coefficient q t n * (arc t * v ^ 2) ^ n) =
      ((q : ℂ) * arc t) ^ triangular n * v ^ (2 * n + 1) := by
  calc
    v * (coefficient q t n * (arc t * v ^ 2) ^ n) =
        (coefficient q t n * arc t ^ n) * (v * (v ^ 2) ^ n) := by
          rw [mul_pow]
          ring
    _ = ((q : ℂ) * arc t) ^ triangular n * v ^ (2 * n + 1) := by
      rw [coefficient_mul_arc_pow]
      congr 1
      rw [pow_add, pow_mul, pow_one]
      ring

/-- The actual bilateral function equals the paired natural-index series. -/
theorem bilateral_pair_nat (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {v : ℂ} (hv : v ≠ 0) :
    v * bilateral q t (arc t * v ^ 2) =
      ∑' n : ℕ, ((q : ℂ) * arc t) ^ triangular n *
        (v ^ (2 * n + 1) + (v⁻¹) ^ (2 * n + 1)) := by
  have he := arc_ne_zero t
  have hfac : v * (arc t / (arc t * v ^ 2)) = v⁻¹ := by field_simp
  have harg : arc t ^ 2 / (arc t * v ^ 2) = arc t * (v⁻¹) ^ 2 := by
    field_simp
  have hs₁ := (summable_entire q t hq hq1 (arc t * v ^ 2)).mul_left v
  have hs₂ := (summable_entire q t hq hq1 (arc t * (v⁻¹) ^ 2)).mul_left v⁻¹
  unfold bilateral negativeTail
  rw [mul_add, ← mul_assoc v, hfac, harg]
  rw [entire, entire, ← tsum_mul_left, ← tsum_mul_left, ← hs₁.tsum_add hs₂]
  apply tsum_congr
  intro n
  rw [paired_positive_term, paired_positive_term]
  ring

theorem exp_odd_pair (x : ℝ) (n : ℕ) :
    Complex.exp ((x : ℂ) * Complex.I) ^ (2 * n + 1) +
      ((Complex.exp ((x : ℂ) * Complex.I))⁻¹) ^ (2 * n + 1) =
        2 * (Real.cos ((2 * (n : ℝ) + 1) * x) : ℂ) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  have ha : ((2 * n + 1 : ℕ) : ℂ) * ((x : ℂ) * Complex.I) =
      (((2 * (n : ℝ) + 1) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hb : ((2 * n + 1 : ℕ) : ℂ) * -((x : ℂ) * Complex.I) =
      -((((2 * (n : ℝ) + 1) * x : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [ha, hb]
  simpa using (Complex.two_cos ((((2 * (n : ℝ) + 1) * x : ℝ) : ℂ))).symm

/-- The phase-adjusted circle profile is precisely the theta series in the target. -/
theorem bilateral_pair_innerSeries (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * bilateral q t
      (arc t * Complex.exp ((x : ℂ) * Complex.I) ^ 2) =
        2 * (Real.cos x : ℂ) * innerSeries q t (Real.cos x ^ 2) := by
  rw [bilateral_pair_nat q t hq hq1 (Complex.exp_ne_zero _)]
  simp_rw [exp_odd_pair, cos_odd, Complex.ofReal_mul]
  rw [innerSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  ring

/-- The circle profile's squared norm is the actual real function `R` in the target. -/
theorem norm_bilateral_sq_eq_squaredValue (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (x : ℝ) :
    ‖bilateral q t (arc t * Complex.exp ((x : ℂ) * Complex.I) ^ 2)‖ ^ 2 =
      squaredValue q t (Real.cos x ^ 2) := by
  have hv : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp]
  have h := congrArg norm (bilateral_pair_innerSeries q t hq hq1 x)
  simp only [norm_mul, hv, one_mul, Complex.norm_ofNat, Complex.norm_real] at h
  rw [h, squaredValue, Complex.normSq_eq_norm_sq]
  rw [mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The parametrization in the pairing formula covers the entire unit circle. -/
theorem exists_pairing_angle (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ x : ℝ, arc t * Complex.exp ((x : ℂ) * Complex.I) ^ 2 = z := by
  have hw : ‖z / arc t‖ = 1 := by simp [hz]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 hw
  refine ⟨θ / 2, ?_⟩
  have hs : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hs, hθ]
  field_simp [arc_ne_zero t]

/-- A bound on the original infinite theta expression yields a bound on the
bilateral circle norm, ready for the genuine entire-function asymptotics. -/
theorem bilateralNorm_le_of_squaredValue_le (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ y ∈ Set.Icc (0 : ℝ) 1, squaredValue q t y ≤ C ^ 2) :
    bilateralNorm q t ≤ C := by
  apply maxModulus_le_of_pointwise (bilateral q t) zero_le_one
  intro z hz
  obtain ⟨x, rfl⟩ := exists_pairing_angle t hz
  have h := hR _ (cos_sq_mem x)
  rw [← norm_bilateral_sq_eq_squaredValue q t hq hq1 x] at h
  nlinarith [norm_nonneg (bilateral q t
    (arc t * Complex.exp ((x : ℂ) * Complex.I) ^ 2))]

theorem norm_bilateral_arc_eq_activeNorm (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ‖bilateral q t (arc t)‖ = activeNorm q t := by
  have h := norm_bilateral_sq_eq_squaredValue q t hq hq1 0
  simpa [activeNorm, Real.sqrt_sq_eq_abs] using congrArg Real.sqrt h

theorem activeNorm_le_bilateralNorm (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    activeNorm q t ≤ bilateralNorm q t := by
  rw [← norm_bilateral_arc_eq_activeNorm q t hq hq1]
  exact norm_le_maxModulus_of_continuousOn (bilateral q t)
    (continuousOn_bilateral_sphere q t hq hq1 zero_lt_one) (norm_arc t)

/-- Once the theta comparison establishes that the endpoint value is globally
maximal, the bilateral norm is exactly the target's `activeNorm`. -/
theorem bilateralNorm_eq_activeNorm_of_le (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hR : ∀ y ∈ Set.Icc (0 : ℝ) 1, squaredValue q t y ≤ squaredValue q t 1) :
    bilateralNorm q t = activeNorm q t := by
  have hR0 : 0 ≤ squaredValue q t 1 := by
    exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  apply le_antisymm _ (activeNorm_le_bilateralNorm q t hq hq1)
  apply bilateralNorm_le_of_squaredValue_le q t hq hq1 (Real.sqrt_nonneg _)
  intro y hy
  simpa only [activeNorm, Real.sq_sqrt hR0] using hR y hy

/-- Compactness upgrades a strict bound on every theta value to a strict bound
on the actual bilateral circle norm. -/
theorem bilateralNorm_lt_of_squaredValue_lt (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {C : ℝ} (hC : 0 < C)
    (hR : ∀ y ∈ Set.Icc (0 : ℝ) 1, squaredValue q t y < C ^ 2) :
    bilateralNorm q t < C := by
  have hc := (continuousOn_bilateral_sphere q t hq hq1 zero_lt_one).norm
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_sSup_image_eq
    ⟨1, by simp⟩ hc
  have hn : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  obtain ⟨x, rfl⟩ := exists_pairing_angle t hn
  change bilateralNorm q t = _ at hmax
  rw [hmax]
  have h := hR _ (cos_sq_mem x)
  rw [← norm_bilateral_sq_eq_squaredValue q t hq hq1 x] at h
  nlinarith [norm_nonneg (bilateral q t
    (arc t * Complex.exp ((x : ℂ) * Complex.I) ^ 2))]

end Erdos513.Theta
