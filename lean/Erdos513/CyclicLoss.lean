/-
Finite-probability square-root loss estimates for Section 8 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New algebraic formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

namespace Erdos513.CyclicLoss

/-- The exact loss factor `H` in the manuscript's weighted Jensen identity. -/
noncomputable def lossFactor (z : ℝ) : ℝ :=
  1 / (2 * (1 + Real.sqrt (1 + z)) ^ 2)

theorem lossFactor_pos (z : ℝ) : 0 < lossFactor z := by
  unfold lossFactor
  positivity

/-- The loss factor decreases as the fluctuation increases. -/
theorem lossFactor_antitone : Antitone lossFactor := by
  intro x y hxy
  unfold lossFactor
  apply one_div_le_one_div_of_le (by positivity)
  have hs : Real.sqrt (1 + x) ≤ Real.sqrt (1 + y) :=
    Real.sqrt_le_sqrt (by linarith)
  have hx := Real.sqrt_nonneg (1 + x)
  have hy := Real.sqrt_nonneg (1 + y)
  nlinarith

/-- An exact rationalized identity, including the boundary `z=-1`. -/
theorem sqrt_loss_identity {z : ℝ} (hz : -1 ≤ z) :
    1 + z / 2 - Real.sqrt (1 + z) = z ^ 2 * lossFactor z := by
  let s := Real.sqrt (1 + z)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + z := Real.sq_sqrt (by linarith)
  have hz' : z = s ^ 2 - 1 := by linarith
  have hs1 : 1 + s ≠ 0 := by linarith
  unfold lossFactor
  change 1 + z / 2 - s = z ^ 2 * (1 / (2 * (1 + s) ^ 2))
  rw [hz']
  field_simp
  ring

/-- A global supporting-line bound at every interior point of the domain.
The proof is algebraic and does not assume convexity or differentiate `H`. -/
theorem lossFactor_tangent_lower {x t : ℝ} (hx : -1 ≤ x) (ht : -1 < t) :
    lossFactor t - (x - t) /
      (2 * Real.sqrt (1 + t) * (1 + Real.sqrt (1 + t)) ^ 3) ≤ lossFactor x := by
  let a := Real.sqrt (1 + x)
  let b := Real.sqrt (1 + t)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hx' : x = a ^ 2 - 1 := by linarith
  have ht' : t = b ^ 2 - 1 := by linarith
  have ha1 : 1 + a ≠ 0 := by linarith
  have hb1 : 1 + b ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  let D := 2 * b * (1 + b) ^ 3 * (1 + a) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hfactor : D * (lossFactor x - lossFactor t + (x - t) / (2 * b * (1 + b) ^ 3)) =
      (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 2 * a + b ^ 2 + 3 * b + 1) := by
    unfold lossFactor
    change D * (1 / (2 * (1 + a) ^ 2) - 1 / (2 * (1 + b) ^ 2) +
      (x - t) / (2 * b * (1 + b) ^ 3)) = _
    rw [hx', ht']
    dsimp [D]
    field_simp
    ring
  have hp : 0 ≤ D * (lossFactor x - lossFactor t + (x - t) / (2 * b * (1 + b) ^ 3)) := by
    rw [hfactor]
    positivity
  have hn := nonneg_of_mul_nonneg_right hp hD
  change lossFactor t - (x - t) / (2 * b * (1 + b) ^ 3) ≤ lossFactor x
  linarith only [hn]

/-- The cubic Taylor polynomial is an upper bound on the entire real domain
of `sqrt (1 + z)`. -/
theorem sqrt_le_cubic {z : ℝ} (hz : -1 ≤ z) :
    Real.sqrt (1 + z) ≤ 1 + z / 2 - z ^ 2 / 8 + z ^ 3 / 16 := by
  let s := Real.sqrt (1 + z)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + z := Real.sq_sqrt (by linarith)
  have hz' : z = s ^ 2 - 1 := by linarith
  have hfactor : 16 * (1 + z / 2 - z ^ 2 / 8 + z ^ 3 / 16 - s) =
      (s - 1) ^ 4 * (s ^ 2 + 4 * s + 5) := by
    rw [hz']
    ring
  have hp : 0 ≤ 16 * (1 + z / 2 - z ^ 2 / 8 + z ^ 3 / 16 - s) := by
    rw [hfactor]
    positivity
  change s ≤ _
  linarith only [hp]

/-- The fifth-degree Taylor upper bound also holds on all of `[-1,∞)`. -/
theorem sqrt_le_quintic {z : ℝ} (hz : -1 ≤ z) :
    Real.sqrt (1 + z) ≤
      1 + z / 2 - z ^ 2 / 8 + z ^ 3 / 16 - 5 * z ^ 4 / 128 + 7 * z ^ 5 / 256 := by
  let s := Real.sqrt (1 + z)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + z := Real.sq_sqrt (by linarith)
  have hz' : z = s ^ 2 - 1 := by linarith
  have hfactor : 256 *
      (1 + z / 2 - z ^ 2 / 8 + z ^ 3 / 16 - 5 * z ^ 4 / 128 + 7 * z ^ 5 / 256 - s) =
      (s - 1) ^ 6 * (7 * s ^ 4 + 42 * s ^ 3 + 102 * s ^ 2 + 122 * s + 63) := by
    rw [hz']
    ring
  have hp : 0 ≤ 256 *
      (1 + z / 2 - z ^ 2 / 8 + z ^ 3 / 16 - 5 * z ^ 4 / 128 + 7 * z ^ 5 / 256 - s) := by
    rw [hfactor]
    positivity
  change s ≤ _
  linarith only [hp]

section FiniteProbability

variable {ι : Type*} [Fintype ι]

/-- Finite Jensen inequality for the exact loss factor, including probability
laws supported at the singular-derivative boundary `-1`. -/
theorem weighted_lossFactor_jensen (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i) :
    lossFactor (∑ i, w i * z i) ≤ ∑ i, w i * lossFactor (z i) := by
  classical
  let t := ∑ i, w i * z i
  have ht : -1 ≤ t := by
    calc
      -1 = ∑ i, w i * (-1) := by rw [← Finset.sum_mul, hw1]; ring
      _ ≤ t := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hz i) (hw i))
  by_cases heq : t = -1
  · have hzero : ∑ i, w i * (z i + 1) = 0 := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
      change t + ∑ i, w i = 0
      rw [heq, hw1]
      ring
    have hterm (i : ι) : w i * (z i + 1) = 0 := by
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => w j * (z j + 1))
        (fun j _ => mul_nonneg (hw j) (by linarith [hz j])) (Finset.mem_univ i)
      rw [hzero] at hle
      exact le_antisymm hle (mul_nonneg (hw i) (by linarith [hz i]))
    have hi (i : ι) : w i * lossFactor (z i) = w i * lossFactor (-1) := by
      rcases mul_eq_zero.mp (hterm i) with hw0 | hz0
      · simp [hw0]
      · have hzi : z i = -1 := by linarith
        rw [hzi]
    change lossFactor t ≤ _
    rw [heq]
    simp only [hi, ← Finset.sum_mul, hw1, one_mul, le_refl]
  · have ht' : -1 < t := lt_of_le_of_ne ht (Ne.symm heq)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (lossFactor_tangent_lower (hz i) ht') (hw i))
    have hcenter : ∑ i, w i * (z i - t) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      exact sub_self t
    have he : (∑ i, w i * (lossFactor t - (z i - t) /
        (2 * Real.sqrt (1 + t) * (1 + Real.sqrt (1 + t)) ^ 3))) = lossFactor t := by
      calc
        _ = (∑ i, w i) * lossFactor t - (∑ i, w i * (z i - t)) /
            (2 * Real.sqrt (1 + t) * (1 + Real.sqrt (1 + t)) ^ 3) := by
          simp only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib,
            ← Finset.sum_div, Finset.sum_mul]
        _ = _ := by rw [hw1, hcenter]; ring
    rwa [he] at h

/-- The finite weighted version of the exact tangent identity. -/
theorem weighted_sqrt_loss_identity (w z : ι → ℝ)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i) (hmean : ∑ i, w i * z i = 0) :
    1 - ∑ i, w i * Real.sqrt (1 + z i) = ∑ i, w i * (z i) ^ 2 * lossFactor (z i) := by
  have hi : ∀ i, w i * (1 + z i / 2 - Real.sqrt (1 + z i)) =
      w i * (z i) ^ 2 * lossFactor (z i) := by
    intro i
    rw [sqrt_loss_identity (hz i)]
    ring
  have he := congrArg (fun g : ι → ℝ => ∑ i, g i) (funext hi)
  simp only [mul_sub, mul_add, mul_one, ← mul_div_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, hw1, hmean,
    zero_div, add_zero] at he
  exact he

/-- Reweighting by `wᵢ zᵢ² / v₂` gives the exact moment-sensitive Jensen bound.
All probability normalization and moment identities are proved here. -/
theorem weighted_jensen_loss_of_pos (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i) (hmean : ∑ i, w i * z i = 0)
    (hv2 : 0 < ∑ i, w i * (z i) ^ 2) :
    (∑ i, w i * (z i) ^ 2) *
        lossFactor ((∑ i, w i * (z i) ^ 3) / (∑ i, w i * (z i) ^ 2)) ≤
      1 - ∑ i, w i * Real.sqrt (1 + z i) := by
  let V := ∑ i, w i * (z i) ^ 2
  have hV : 0 < V := hv2
  let Q : ι → ℝ := fun i => (w i * (z i) ^ 2) / V
  have hQ : ∀ i, 0 ≤ Q i := fun i => div_nonneg (mul_nonneg (hw i) (sq_nonneg _)) hV.le
  have hQ1 : ∑ i, Q i = 1 := by
    change (∑ i, (w i * (z i) ^ 2) / V) = 1
    rw [← Finset.sum_div]
    exact div_self hV.ne'
  have hQmean : (∑ i, Q i * z i) = (∑ i, w i * (z i) ^ 3) / V := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [Q]
    ring
  have hJ := weighted_lossFactor_jensen Q z hQ hQ1 hz
  rw [hQmean] at hJ
  have h := mul_le_mul_of_nonneg_left hJ hV.le
  have he : V * (∑ i, Q i * lossFactor (z i)) =
      1 - ∑ i, w i * Real.sqrt (1 + z i) := by
    calc
      _ = ∑ i, w i * (z i) ^ 2 * lossFactor (z i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [Q]
        field_simp
      _ = _ := (weighted_sqrt_loss_identity w z hw1 hz hmean).symm
  rwa [he] at h

/-- The mean-zero square-root loss is nonnegative for every finite probability law. -/
theorem weighted_loss_nonneg (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i) (hmean : ∑ i, w i * z i = 0) :
    0 ≤ 1 - ∑ i, w i * Real.sqrt (1 + z i) := by
  rw [weighted_sqrt_loss_identity w z hw1 hz hmean]
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (lossFactor_pos _).le)

/-- Zero variance gives zero loss, with no division by the variance. -/
theorem weighted_loss_eq_zero_of_variance_eq_zero (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i) (hmean : ∑ i, w i * z i = 0)
    (hv2 : ∑ i, w i * (z i) ^ 2 = 0) :
    1 - ∑ i, w i * Real.sqrt (1 + z i) = 0 := by
  have hi (i : ι) : w i * (z i) ^ 2 = 0 := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => w j * (z j) ^ 2)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ i)
    rw [hv2] at hle
    exact le_antisymm hle (mul_nonneg (hw i) (sq_nonneg _))
  rw [weighted_sqrt_loss_identity w z hw1 hz hmean]
  simp only [hi, zero_mul, Finset.sum_const_zero]

/-- Complete moment-sensitive Jensen loss, including zero variance. With
Lean's total real division the zero-variance correction evaluates to zero. -/
theorem weighted_jensen_loss (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i) (hmean : ∑ i, w i * z i = 0) :
    (∑ i, w i * (z i) ^ 2) *
        lossFactor ((∑ i, w i * (z i) ^ 3) / (∑ i, w i * (z i) ^ 2)) ≤
      1 - ∑ i, w i * Real.sqrt (1 + z i) := by
  by_cases hv2 : ∑ i, w i * (z i) ^ 2 = 0
  · rw [hv2, zero_mul]
    exact weighted_loss_nonneg w z hw hw1 hz hmean
  · apply weighted_jensen_loss_of_pos w z hw hw1 hz hmean
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)))
      (Ne.symm hv2)

/-- The cubic variance/skewness loss for an arbitrary finite probability law. -/
theorem weighted_cubic_loss (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i) (hmean : ∑ i, w i * z i = 0) :
    (∑ i, w i * (z i) ^ 2) / 8 - (∑ i, w i * (z i) ^ 3) / 16 ≤
      1 - ∑ i, w i * Real.sqrt (1 + z i) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (sqrt_le_cubic (hz i)) (hw i))
  have he : (∑ i, w i * (1 + z i / 2 - (z i) ^ 2 / 8 + (z i) ^ 3 / 16)) =
      (∑ i, w i) + (∑ i, w i * z i) / 2 -
        (∑ i, w i * (z i) ^ 2) / 8 + (∑ i, w i * (z i) ^ 3) / 16 := by
    simp only [mul_add, mul_sub, mul_div_assoc, mul_one,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
  rw [he, hw1, hmean] at h
  linarith

/-- Fifth-degree finite-probability loss, retaining all moment terms. -/
theorem weighted_quintic_loss (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i) (hmean : ∑ i, w i * z i = 0) :
    (∑ i, w i * (z i) ^ 2) / 8 - (∑ i, w i * (z i) ^ 3) / 16 +
        5 * (∑ i, w i * (z i) ^ 4) / 128 - 7 * (∑ i, w i * (z i) ^ 5) / 256 ≤
      1 - ∑ i, w i * Real.sqrt (1 + z i) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (sqrt_le_quintic (hz i)) (hw i))
  have he : (∑ i, w i *
      (1 + z i / 2 - (z i) ^ 2 / 8 + (z i) ^ 3 / 16 -
        5 * (z i) ^ 4 / 128 + 7 * (z i) ^ 5 / 256)) =
      (∑ i, w i) + (∑ i, w i * z i) / 2 -
        (∑ i, w i * (z i) ^ 2) / 8 + (∑ i, w i * (z i) ^ 3) / 16 -
        5 * (∑ i, w i * (z i) ^ 4) / 128 + 7 * (∑ i, w i * (z i) ^ 5) / 256 := by
    calc
      _ = ∑ i, (w i + (w i * z i) / 2 - (w i * (z i) ^ 2) / 8 +
          (w i * (z i) ^ 3) / 16 - 5 * (w i * (z i) ^ 4) / 128 +
          7 * (w i * (z i) ^ 5) / 256) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div,
          Finset.mul_sum]
  rw [he, hw1, hmean] at h
  linarith

/-- Vanishing odd moments through degree five leave the second- and
fourth-moment corrections used by the extra two-component surrogate. -/
theorem weighted_even_moment_loss (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i)
    (hmean : ∑ i, w i * z i = 0) (h3 : ∑ i, w i * (z i) ^ 3 = 0)
    (h5 : ∑ i, w i * (z i) ^ 5 = 0) :
    (∑ i, w i * (z i) ^ 2) / 8 + 5 * (∑ i, w i * (z i) ^ 4) / 128 ≤
      1 - ∑ i, w i * Real.sqrt (1 + z i) := by
  simpa only [h3, h5, zero_div, mul_zero, sub_zero] using
    weighted_quintic_loss w z hw hw1 hz hmean

/-- The paper's extra two-component coefficients follow from the stated
second/fourth moment identities and vanishing odd moments. The character
identities themselves remain explicit hypotheses of this specialization. -/
theorem two_component_moment_loss (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, -1 ≤ z i)
    (hmean : ∑ i, w i * z i = 0) (h3 : ∑ i, w i * (z i) ^ 3 = 0)
    (h5 : ∑ i, w i * (z i) ^ 5 = 0) (X Y : ℝ)
    (h2 : ∑ i, w i * (z i) ^ 2 = 2 * X * Y)
    (h4 : ∑ i, w i * (z i) ^ 4 = 6 * (X * Y) ^ 2) :
    X * Y / 4 + 15 * (X * Y) ^ 2 / 64 ≤
      1 - ∑ i, w i * Real.sqrt (1 + z i) := by
  have h := weighted_even_moment_loss w z hw hw1 hz hmean h3 h5
  rw [h2, h4] at h
  linarith

end FiniteProbability

/-- Convexity of the exact loss factor on its whole domain, obtained from the
proved finite Jensen inequality rather than assumed in it. -/
theorem lossFactor_convexOn : ConvexOn ℝ (Set.Ici (-1 : ℝ)) lossFactor := by
  refine ⟨convex_Ici (-1), ?_⟩
  intro x hx y hy a b ha hb hab
  have hw : ∀ i : Fin 2, 0 ≤ (![a, b] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
  have hz : ∀ i : Fin 2, -1 ≤ (![x, y] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := weighted_lossFactor_jensen (![a, b]) (![x, y]) hw
    (by simpa [Fin.sum_univ_two] using hab) hz
  simpa [Fin.sum_univ_two, smul_eq_mul] using h

end Erdos513.CyclicLoss
