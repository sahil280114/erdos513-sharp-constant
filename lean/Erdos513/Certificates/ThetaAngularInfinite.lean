/-
Seven actual angular derivative signs in Section 4 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.

Every independent coordinate error in the finite graph is here instantiated
with the remainder of the genuine differentiated infinite theta series.
-/
import Erdos513.Certificates.ThetaAngularFinite
import Erdos513.Certificates.ThetaAngularIdentity

namespace Erdos513.Certificates.ThetaAngular

open Erdos513.ThetaAngularJets

noncomputable def actualEnvironment (q t y : ℝ) (i : ℕ) : ℝ :=
  let w := (q : ℂ) * Theta.arc t
  if i = 0 then q else if i = 1 then t else if i = 2 then y else
  if i = 3 then (error 0 w y).re else if i = 4 then (error 0 w y).im else
  if i = 5 then (error 1 w y).re else if i = 6 then (error 1 w y).im else
  if i = 7 then (error 2 w y).re else if i = 8 then (error 2 w y).im else 0

theorem actual_environment_domain (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000 : ℝ) (28040/100000))
    (ht : t ∈ Set.Icc (43450/100000 : ℝ) (43472/100000))
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : BaseDomain (actualEnvironment q t y) := by
  have hw : ‖(q : ℂ) * Theta.arc t‖ ≤ 3 / 10 := by
    have hq0 : 0 ≤ q := by linarith [hq.1]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
      Theta.norm_arc, mul_one]
    linarith [hq.2]
  have he (order : Fin 3) := error_coordinates order hw hy
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [actualEnvironment] using hq.1
  · simpa [actualEnvironment] using hq.2
  · simpa [actualEnvironment] using ht.1
  · simpa [actualEnvironment] using ht.2
  · intro i hi hlo
    interval_cases i
    · simpa [actualEnvironment] using (abs_le.mp (he 0).1.le)
    · simpa [actualEnvironment] using (abs_le.mp (he 0).2.le)
    · simpa [actualEnvironment] using (abs_le.mp (he 1).1.le)
    · simpa [actualEnvironment] using (abs_le.mp (he 1).2.le)
    · simpa [actualEnvironment] using (abs_le.mp (he 2).1.le)
    · simpa [actualEnvironment] using (abs_le.mp (he 2).2.le)
  · intro i hi
    dsimp only [actualEnvironment]
    split_ifs <;> first | rfl | omega

theorem actual_raw (q t y : ℝ) (k : Fin 35) (order : Fin 3) :
    finiteInputRaw order (augment (actualEnvironment q t y) k) =
      full order ((q : ℂ) * Theta.arc t) y := by
  rw [full_eq_finite_add_error]
  fin_cases order <;>
    simp [finiteInputRaw,inputCurvature,augment,actualEnvironment,Complex.ext_iff]

theorem actual_first (q t y : ℝ) (k : Fin 35) :
    finiteFirst (augment (actualEnvironment q t y) k) =
      firstSquared ((q : ℂ) * Theta.arc t) y := by
  rw [finiteFirst,actual_raw,actual_raw]
  simp [firstSquared,augment,actualEnvironment]

theorem actual_second (q t y : ℝ) (k : Fin 35) :
    finiteSecond (augment (actualEnvironment q t y) k) =
      secondSquared ((q : ℂ) * Theta.arc t) y := by
  rw [finiteSecond,actual_raw,actual_raw,actual_raw]
  simp [secondSquared,augment,actualEnvironment]

theorem actual_signed_derivative (kind : Fin 7) (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000 : ℝ) (28040/100000))
    (ht : t ∈ Set.Icc (43450/100000 : ℝ) (43472/100000))
    (hy : ((regionRange kind).1 : ℝ) ≤ y ∧ y ≤ ((regionRange kind).2 : ℝ)) :
    0 < ((multipliers kind).1 : ℝ) * deriv (Theta.squaredValue q t) y +
      ((multipliers kind).2 : ℝ) * deriv (deriv (Theta.squaredValue q t)) y := by
  obtain ⟨k,hkind,hcover⟩ := cover kind y hy
  have hd := actual_environment_domain q t y hq ht (region_subset_unit kind hy)
  have hcov : WithinLeaf k (actualEnvironment q t y 2) := by
    simpa [actualEnvironment] using hcover
  have h := finite_test_positive (actualEnvironment q t y) hd k hcov
  rw [graph_test_identity,actual_first,actual_second] at h
  have hq0 : 0 < q := by linarith [hq.1]
  have hq1 : q < 1 := by linarith [hq.2]
  rw [firstSquared_eq_deriv q t y hq0 hq1,secondSquared_eq_deriv q t y hq0 hq1] at h
  simpa [augment,hkind] using h

theorem first_positive_left (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000 : ℝ) (28040/100000))
    (ht : t ∈ Set.Icc (43450/100000 : ℝ) (43472/100000))
    (hy : y ∈ Set.Icc (0 : ℝ) (62/100)) :
    0 < deriv (Theta.squaredValue q t) y := by
  have h := actual_signed_derivative 0 q t y hq ht (by norm_num [regionRange,regionRanges] at hy ⊢; exact hy)
  norm_num [multipliers,regionMultipliers] at h
  exact h

theorem second_negative_central (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000 : ℝ) (28040/100000))
    (ht : t ∈ Set.Icc (43450/100000 : ℝ) (43472/100000))
    (hy : y ∈ Set.Icc (62/100 : ℝ) (66/100)) :
    deriv (deriv (Theta.squaredValue q t)) y < 0 := by
  have h := actual_signed_derivative 1 q t y hq ht (by norm_num [regionRange,regionRanges] at hy ⊢; exact hy)
  norm_num [multipliers,regionMultipliers] at h
  exact h

theorem first_negative_middle (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000 : ℝ) (28040/100000))
    (ht : t ∈ Set.Icc (43450/100000 : ℝ) (43472/100000))
    (hy : y ∈ Set.Icc (66/100 : ℝ) (86/100)) :
    deriv (Theta.squaredValue q t) y < 0 := by
  have h := actual_signed_derivative 2 q t y hq ht (by norm_num [regionRange,regionRanges] at hy ⊢; exact hy)
  norm_num [multipliers,regionMultipliers] at h
  exact h

theorem second_positive_right (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000 : ℝ) (28040/100000))
    (ht : t ∈ Set.Icc (43450/100000 : ℝ) (43472/100000))
    (hy : y ∈ Set.Icc (86/100 : ℝ) (90/100)) :
    0 < deriv (deriv (Theta.squaredValue q t)) y := by
  have h := actual_signed_derivative 3 q t y hq ht (by norm_num [regionRange,regionRanges] at hy ⊢; exact hy)
  norm_num [multipliers,regionMultipliers] at h
  exact h

theorem first_positive_right (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000 : ℝ) (28040/100000))
    (ht : t ∈ Set.Icc (43450/100000 : ℝ) (43472/100000))
    (hy : y ∈ Set.Icc (90/100 : ℝ) 1) :
    0 < deriv (Theta.squaredValue q t) y := by
  have h := actual_signed_derivative 4 q t y hq ht (by norm_num [regionRange,regionRanges] at hy ⊢; exact hy)
  norm_num [multipliers,regionMultipliers] at h
  exact h

theorem first_positive_at_left (q t : ℝ)
    (hq : q ∈ Set.Icc (28010/100000 : ℝ) (28040/100000))
    (ht : t ∈ Set.Icc (43450/100000 : ℝ) (43472/100000)) :
    0 < deriv (Theta.squaredValue q t) (633/1000) := by
  have h := actual_signed_derivative 5 q t (633/1000) hq ht (by norm_num [regionRange,regionRanges])
  norm_num [multipliers,regionMultipliers] at h
  exact h

theorem first_negative_at_right (q t : ℝ)
    (hq : q ∈ Set.Icc (28010/100000 : ℝ) (28040/100000))
    (ht : t ∈ Set.Icc (43450/100000 : ℝ) (43472/100000)) :
    deriv (Theta.squaredValue q t) (643/1000) < 0 := by
  have h := actual_signed_derivative 6 q t (643/1000) hq ht (by norm_num [regionRange,regionRanges])
  norm_num [multipliers,regionMultipliers] at h
  exact h

end Erdos513.Certificates.ThetaAngular
