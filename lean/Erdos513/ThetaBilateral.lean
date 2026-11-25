/-
Bilateral scaling for the actual He--Tang family.

The negative Laurent coefficients are represented by a second natural-indexed
entire series. This is the splitting of Section 2 of the Howe--Huffman--
Kohlmeyer--Kruer manuscript, not a formal substitute for the analytic function.
-/
import Erdos513.ThetaAnalytic
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Erdos513.Theta

open Filter
open scoped Topology

/-- The one-sided series satisfies its coefficient recurrence as an actual function. -/
theorem entire_functionalEquation (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    entire q t z = 1 + (q : ℂ) * z * entire q t ((q : ℂ) * arc t * z) := by
  calc
    entire q t z = coefficient q t 0 * z ^ 0 +
        ∑' n : ℕ, coefficient q t (n + 1) * z ^ (n + 1) :=
      (summable_entire q t hq hq1 z).tsum_eq_zero_add
    _ = 1 + (q : ℂ) * z * entire q t ((q : ℂ) * arc t * z) := by
      simp only [coefficient, triangular_zero, Nat.choose_zero_succ, pow_zero, mul_one]
      congr 1
      rw [entire, ← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← coefficient, coefficient_succ]
      simp only [mul_pow, pow_succ]
      ring

/-- The negative Laurent tail, with the index `-n-1` written using `n : ℕ`. -/
noncomputable def negativeTail (q t : ℝ) (z : ℂ) : ℂ :=
  arc t / z * entire q t ((arc t) ^ 2 / z)

/-- The bilateral family on the punctured plane, split into two convergent series. -/
noncomputable def bilateral (q t : ℝ) (z : ℂ) : ℂ :=
  entire q t z + negativeTail q t z

theorem hasSum_negativeTail (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    HasSum (fun n : ℕ => arc t / z *
      (coefficient q t n * ((arc t) ^ 2 / z) ^ n)) (negativeTail q t z) :=
  (hasSum_entire q t hq hq1 _).mul_left _

theorem summable_negativeTail (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (fun n : ℕ => arc t / z *
      (coefficient q t n * ((arc t) ^ 2 / z) ^ n)) :=
  (hasSum_negativeTail q t hq hq1 z).summable

theorem differentiableAt_negativeTail (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ (negativeTail q t) z := by
  apply DifferentiableAt.mul
  · exact (differentiableAt_const _).div differentiableAt_id hz
  · exact (differentiable_entire q t hq hq1 _).comp z
      ((differentiableAt_const _).div differentiableAt_id hz)

theorem differentiableAt_bilateral (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ (bilateral q t) z :=
  (differentiable_entire q t hq hq1 z).add
    (differentiableAt_negativeTail q t hq hq1 hz)

/-- The basic bilateral scaling law, valid on the punctured plane. -/
theorem bilateral_functionalEquation (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : z ≠ 0) :
    bilateral q t ((q : ℂ)⁻¹ * z) = z * bilateral q t (arc t * z) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have he0 := arc_ne_zero t
  have harg : (q : ℂ) * arc t * ((q : ℂ)⁻¹ * z) = arc t * z := by
    field_simp
  have hfac : (q : ℂ) * ((q : ℂ)⁻¹ * z) = z := by
    field_simp
  have h := entire_functionalEquation q t hq hq1 ((q : ℂ)⁻¹ * z)
  rw [harg, hfac] at h
  have h' := entire_functionalEquation q t hq hq1 (arc t / z)
  have ha : arc t / (arc t * z) = z⁻¹ := by field_simp
  have hb : arc t ^ 2 / (arc t * z) = arc t / z := by field_simp
  have hc : arc t / ((q : ℂ)⁻¹ * z) = (q : ℂ) * (arc t / z) := by
    field_simp
  have hd : arc t ^ 2 / ((q : ℂ)⁻¹ * z) = (q : ℂ) * arc t * (arc t / z) := by
    field_simp
  unfold bilateral negativeTail
  rw [h, ha, hb, hc, hd, h']
  field_simp
  ring

/-- Iterating the scaling law gives the exact phase and magnitude at every knot. -/
theorem bilateral_scale_pow (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (m : ℕ)
    {z : ℂ} (hz : z ≠ 0) :
    bilateral q t (((q : ℂ)⁻¹) ^ m * z) =
      ((q : ℂ)⁻¹) ^ (m.choose 2) * arc t ^ (m.choose 2) * z ^ m *
        bilateral q t (arc t ^ m * z) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
      have hzn : ((q : ℂ)⁻¹) ^ m * z ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (inv_ne_zero hq0)) hz
      calc
        bilateral q t (((q : ℂ)⁻¹) ^ (m + 1) * z) =
            bilateral q t ((q : ℂ)⁻¹ * (((q : ℂ)⁻¹) ^ m * z)) := by
              congr 1
              rw [pow_succ]
              ring
        _ = (((q : ℂ)⁻¹) ^ m * z) *
            bilateral q t (arc t * (((q : ℂ)⁻¹) ^ m * z)) :=
              bilateral_functionalEquation q t hq hq1 hzn
        _ = (((q : ℂ)⁻¹) ^ m * z) *
            bilateral q t (((q : ℂ)⁻¹) ^ m * (arc t * z)) := by
              congr 1
              congr 1
              ring
        _ = (((q : ℂ)⁻¹) ^ m * z) *
            (((q : ℂ)⁻¹) ^ (m.choose 2) * arc t ^ (m.choose 2) *
              (arc t * z) ^ m * bilateral q t (arc t ^ m * (arc t * z))) := by
                rw [ih (mul_ne_zero (arc_ne_zero t) hz)]
        _ = _ := by
          simp only [Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_pow,
            pow_succ, mul_assoc]
          ring

/-- On a unit circle the factors in the scaling identity have exactly the
maximum-term magnitude computed in `ThetaAnalytic`. -/
theorem norm_bilateral_knot (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖bilateral q t ((knotRadius q k : ℂ) * z)‖ =
      (q ^ triangular k)⁻¹ * ‖bilateral q t (arc t ^ (k + 1) * z)‖ := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have harg : (knotRadius q k : ℂ) = ((q : ℂ)⁻¹) ^ (k + 1) := by
    simp [knotRadius]
  rw [harg, bilateral_scale_pow q t hq hq1 (k + 1) hz0]
  simp [norm_pow, hz, Complex.norm_real, abs_of_pos hq, triangular]

/-- A geometric majorant for the entire function inside the unit disk. -/
theorem norm_entire_le_geometric (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖entire q t z‖ ≤ (1 - ‖z‖)⁻¹ := by
  apply tsum_of_norm_bounded (hasSum_geometric_of_lt_one (norm_nonneg z) hz)
  intro n
  rw [norm_mul, norm_coefficient q t hq.le, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) _) (pow_le_one₀ hq.le hq1.le)

/-- The discarded negative Laurent part is uniformly small outside a large circle. -/
theorem norm_negativeTail_le (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : 1 < ‖z‖) : ‖negativeTail q t z‖ ≤ (‖z‖ - 1)⁻¹ := by
  have hn : 0 < ‖z‖ := lt_trans zero_lt_one hz
  have harg : ‖arc t ^ 2 / z‖ = ‖z‖⁻¹ := by simp [norm_pow]
  have hi : ‖z‖⁻¹ < 1 := (inv_lt_one₀ hn).2 hz
  have hb := norm_entire_le_geometric q t hq hq1 (z := arc t ^ 2 / z) (by rwa [harg])
  rw [harg] at hb
  calc
    ‖negativeTail q t z‖ = ‖z‖⁻¹ * ‖entire q t (arc t ^ 2 / z)‖ := by
      simp [negativeTail]
    _ ≤ ‖z‖⁻¹ * (1 - ‖z‖⁻¹)⁻¹ :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hn.le)
    _ = (‖z‖ - 1)⁻¹ := by field_simp

theorem norm_bilateral_sub_entire_le (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : 1 < ‖z‖) :
    ‖bilateral q t z - entire q t z‖ ≤ (‖z‖ - 1)⁻¹ := by
  simpa only [bilateral, add_sub_cancel_left] using norm_negativeTail_le q t hq hq1 hz

theorem one_lt_knotRadius (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    1 < knotRadius q k := by
  apply (one_lt_inv₀ (pow_pos hq _)).2
  exact pow_lt_one₀ hq.le hq1 (by omega)

/-- Uniform comparison of the normalized entire-function profile with the rotated
bilateral profile at a knot. The error bound tends to zero with the knot number. -/
theorem normalized_knot_error (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    |‖entire q t ((knotRadius q k : ℂ) * z)‖ /
      Mt51a.maxTerm (entire q t) (knotRadius q k) -
        ‖bilateral q t (arc t ^ (k + 1) * z)‖| ≤ (knotRadius q k - 1)⁻¹ := by
  have hr := knotRadius_pos hq k
  have hr1 := one_lt_knotRadius q hq hq1 k
  have hnorm : ‖(knotRadius q k : ℂ) * z‖ = knotRadius q k := by
    simp [hz, Complex.norm_real, abs_of_pos hr]
  have he := norm_bilateral_sub_entire_le q t hq hq1
    (z := (knotRadius q k : ℂ) * z) (by rwa [hnorm])
  rw [hnorm, norm_sub_rev] at he
  have hd := (abs_norm_sub_norm_le
    (entire q t ((knotRadius q k : ℂ) * z))
    (bilateral q t ((knotRadius q k : ℂ) * z))).trans he
  rw [norm_bilateral_knot q t hq hq1 k hz] at hd
  have ha : 0 < (q ^ triangular k)⁻¹ := inv_pos.mpr (pow_pos hq _)
  have ha1 : 1 ≤ (q ^ triangular k)⁻¹ :=
    (one_le_inv₀ (pow_pos hq _)).2 (pow_le_one₀ hq.le hq1.le)
  have hd0 : 0 ≤ (knotRadius q k - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [maxTerm_knot q t hq hq1]
  calc
    |‖entire q t ((knotRadius q k : ℂ) * z)‖ / (q ^ triangular k)⁻¹ -
        ‖bilateral q t (arc t ^ (k + 1) * z)‖| =
      |‖entire q t ((knotRadius q k : ℂ) * z)‖ -
        (q ^ triangular k)⁻¹ * ‖bilateral q t (arc t ^ (k + 1) * z)‖| /
          (q ^ triangular k)⁻¹ := by
        rw [← abs_of_pos ha, ← abs_div]
        congr 1
        rw [abs_of_pos ha]
        field_simp
    _ ≤ (knotRadius q k - 1)⁻¹ := by
      apply (div_le_iff₀ ha).2
      exact hd.trans (le_mul_of_one_le_right hd0 ha1)

/-- A pointwise circle bound bounds the supremum in the actual `maxModulus`. -/
theorem maxModulus_le_of_pointwise (f : ℂ → ℂ) {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ C) : Mt51a.maxModulus f r ≤ C := by
  apply csSup_le
  · refine ⟨‖f (r : ℂ)‖, (r : ℂ), ?_, rfl⟩
    simp [Complex.norm_real, abs_of_nonneg hr]
  · rintro _ ⟨z, hz, rfl⟩
    exact h z (by simpa [Metric.mem_sphere] using hz)

theorem norm_le_maxModulus_of_continuousOn (f : ℂ → ℂ) {r : ℝ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) r)) {z : ℂ} (hz : ‖z‖ = r) :
    ‖f z‖ ≤ Mt51a.maxModulus f r := by
  apply le_csSup
  · exact ((isCompact_sphere (0 : ℂ) r).image_of_continuousOn hf.norm).bddAbove
  · exact ⟨z, by simpa [Metric.mem_sphere] using hz, rfl⟩

theorem continuousOn_bilateral_sphere (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {r : ℝ} (hr : 0 < r) : ContinuousOn (bilateral q t) (Metric.sphere (0 : ℂ) r) := by
  intro z hz
  apply (differentiableAt_bilateral q t hq hq1 _).continuousAt.continuousWithinAt
  intro heq
  subst z
  simp only [Metric.mem_sphere, dist_self] at hz
  linarith

/-- The bilateral unit-circle norm is the limiting maximum-modulus ratio. -/
noncomputable def bilateralNorm (q t : ℝ) : ℝ := Mt51a.maxModulus (bilateral q t) 1

/-- Passing the uniform pointwise bound to both circle suprema loses no error. -/
theorem maxModulus_knot_error (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    |Mt51a.maxModulus (entire q t) (knotRadius q k) /
      Mt51a.maxTerm (entire q t) (knotRadius q k) - bilateralNorm q t| ≤
        (knotRadius q k - 1)⁻¹ := by
  have hr := knotRadius_pos hq k
  have hr0 : (knotRadius q k : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hμ : 0 < Mt51a.maxTerm (entire q t) (knotRadius q k) := by
    rw [maxTerm_knot q t hq hq1]
    exact inv_pos.mpr (pow_pos hq _)
  have hb := continuousOn_bilateral_sphere q t hq hq1 (r := 1) zero_lt_one
  have hf : ContinuousOn (entire q t) (Metric.sphere (0 : ℂ) (knotRadius q k)) :=
    (differentiable_entire q t hq hq1).continuous.continuousOn
  apply abs_le.mpr
  constructor
  · have hl : bilateralNorm q t ≤
        Mt51a.maxModulus (entire q t) (knotRadius q k) /
          Mt51a.maxTerm (entire q t) (knotRadius q k) + (knotRadius q k - 1)⁻¹ := by
      apply maxModulus_le_of_pointwise (bilateral q t) zero_le_one
      intro z hz
      let u := z / arc t ^ (k + 1)
      have hu : ‖u‖ = 1 := by simp [u, norm_pow, hz]
      have harg : arc t ^ (k + 1) * u = z := by
        dsimp [u]
        field_simp [arc_ne_zero t]
      have he := (abs_le.mp (normalized_knot_error q t hq hq1 k hu)).1
      rw [harg] at he
      have hc : ‖(knotRadius q k : ℂ) * u‖ = knotRadius q k := by
        simp [hu, Complex.norm_real, abs_of_pos hr]
      have hp := div_le_div_of_nonneg_right
        (norm_le_maxModulus_of_continuousOn (entire q t) hf hc) hμ.le
      linarith
    linarith
  · have hu : Mt51a.maxModulus (entire q t) (knotRadius q k) ≤
        (bilateralNorm q t + (knotRadius q k - 1)⁻¹) *
          Mt51a.maxTerm (entire q t) (knotRadius q k) := by
      apply maxModulus_le_of_pointwise (entire q t) hr.le
      intro z hz
      let u := z / (knotRadius q k : ℂ)
      have hu : ‖u‖ = 1 := by
        simp [u, hz, Complex.norm_real, abs_of_pos hr, hr.ne']
      have harg : (knotRadius q k : ℂ) * u = z := by
        dsimp [u]
        field_simp
      have he := (abs_le.mp (normalized_knot_error q t hq hq1 k hu)).2
      rw [harg] at he
      have hv : ‖arc t ^ (k + 1) * u‖ = 1 := by simp [norm_pow, hu]
      have hp := norm_le_maxModulus_of_continuousOn (bilateral q t) hb hv
      change _ ≤ bilateralNorm q t at hp
      apply (div_le_iff₀ hμ).1
      linarith
    have hd := (div_le_iff₀ hμ).2 hu
    linarith

theorem tendsto_knot_error_zero (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun k : ℕ => (knotRadius q k - 1)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_knotRadius_atTop q hq hq1).eventually
    (eventually_ge_atTop (b + 1))] with k hk
  linarith

/-- The exact maximum-modulus ratio converges to the bilateral circle norm
along the cofinal knot radii. -/
theorem tendsto_maxModulus_div_maxTerm_knots (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun k : ℕ => Mt51a.maxModulus (entire q t) (knotRadius q k) /
      Mt51a.maxTerm (entire q t) (knotRadius q k)) atTop (𝓝 (bilateralNorm q t)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (maxModulus_knot_error q t hq hq1)
    (tendsto_knot_error_zero q hq hq1)

theorem one_le_bilateralNorm (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    1 ≤ bilateralNorm q t := by
  apply ge_of_tendsto' (tendsto_maxModulus_div_maxTerm_knots q t hq hq1)
  intro k
  have hμ : 0 < Mt51a.maxTerm (entire q t) (knotRadius q k) := by
    rw [maxTerm_knot q t hq hq1]
    exact inv_pos.mpr (pow_pos hq _)
  apply (one_le_div hμ).2
  exact Mt51a.maxTerm_le_maxModulus (differentiable_entire q t hq hq1) (knotRadius_pos hq k)

theorem bilateralNorm_pos (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    0 < bilateralNorm q t := lt_of_lt_of_le zero_lt_one (one_le_bilateralNorm q t hq hq1)

/-- The ratio used in the Erdős target has the reciprocal limit at the knots. -/
theorem tendsto_ratio_knots (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun k : ℕ => Erdos513.Analytic.ratio (entire q t) (knotRadius q k))
      atTop (𝓝 (bilateralNorm q t)⁻¹) := by
  have h := (tendsto_maxModulus_div_maxTerm_knots q t hq hq1).inv₀
    (bilateralNorm_pos q t hq hq1).ne'
  simpa only [Erdos513.Analytic.ratio, inv_div] using h

end Erdos513.Theta
