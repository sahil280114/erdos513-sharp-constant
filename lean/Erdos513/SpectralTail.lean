/-
The scalar infinite-tail majorant in Section12 of the sharp maximum-term paper.
Its application to every raw spectral series still requires the corresponding
coefficient bounds. This file proves the actual infinite scalar inequality.
-/
import Erdos513.Theta
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

namespace Erdos513.SpectralTail

open scoped BigOperators

noncomputable section

def radius : ℝ := 153 / 500

def majorant (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1) ^ 6 * (2 * (n : ℝ) + 1) ^ 2 *
    radius ^ (Theta.triangular n - 3)

theorem radius_pos : 0 < radius := by norm_num [radius]
theorem radius_lt_one : radius < 1 := by norm_num [radius]
theorem radius_ratio : 16 * radius ^ 10 < (1 / 2 : ℝ) := by norm_num [radius]

theorem majorant_nonneg (n : ℕ) : 0 ≤ majorant n := by
  unfold majorant
  have := radius_pos
  positivity

theorem polynomial_step (n : ℕ) (hn : 9 ≤ n) :
    ((n : ℝ) + 2) ^ 6 * (2 * (n : ℝ) + 3) ^ 2 ≤
      16 * (((n : ℝ) + 1) ^ 6 * (2 * (n : ℝ) + 1) ^ 2) := by
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) + 2 ≤ (4 / 3 : ℝ) * ((n : ℝ) + 1) := by linarith
  have h2 : 2 * (n : ℝ) + 3 ≤ (4 / 3 : ℝ) * (2 * (n : ℝ) + 1) := by linarith
  have hp1 := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) + 2) h1 6
  have hp2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (n : ℝ) + 3) h2 2
  have hp := mul_le_mul hp1 hp2 (by positivity) (by positivity)
  rw [mul_pow, mul_pow] at hp
  have hc : (4 / 3 : ℝ)^6 * (4 / 3 : ℝ)^2 ≤ 16 := by norm_num
  have hb : 0 ≤ ((n : ℝ) + 1)^6 * (2*(n : ℝ)+1)^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc hb]

theorem majorant_step (n : ℕ) (hn : 9 ≤ n) :
    majorant (n + 1) ≤ (1 / 2 : ℝ) * majorant n := by
  have ht : 3 ≤ Theta.triangular n := (by omega : 3 ≤ n).trans (Theta.le_triangular n)
  have hexp : Theta.triangular (n + 1) - 3 = (Theta.triangular n - 3) + (n + 1) := by
    rw [Theta.triangular_succ]
    omega
  have hp : radius^(n+1) ≤ radius^10 :=
    pow_le_pow_of_le_one radius_pos.le radius_lt_one.le (by omega)
  have hpoly := polynomial_step n hn
  have hbase : 0 ≤ radius^(Theta.triangular n - 3) := pow_nonneg radius_pos.le _
  have hratio : 16 * radius^(n+1) ≤ (1/2:ℝ) := by
    nlinarith [radius_ratio]
  unfold majorant
  push_cast
  rw [hexp, pow_add]
  have hprod := mul_le_mul_of_nonneg_right hpoly
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg hbase (pow_nonneg radius_pos.le (n+1))))
  have hlast := mul_le_mul_of_nonneg_right hratio
    (show 0 ≤ 2*((n:ℝ)+1)^6*(2*(n:ℝ)+1)^2*radius^(Theta.triangular n-3) by positivity)
  nlinarith

theorem majorant_shift_le (k : ℕ) :
    majorant (k + 9) ≤ majorant 9 * (1/2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hs := majorant_step (k + 9) (by omega)
      have hm := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ)≤1/2)
      rw [pow_succ]
      have heq : k + 1 + 9 = k + 9 + 1 := by omega
      rw [heq]
      nlinarith

theorem summable_majorant_shift : Summable (fun k : ℕ => majorant (k + 9)) := by
  apply Summable.of_nonneg_of_le (fun k => majorant_nonneg _) majorant_shift_le
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left (majorant 9)

theorem twice_initial_lt : 2 * majorant 9 < (1 / 10^12 : ℝ) := by
  norm_num [majorant, radius, Theta.triangular, Nat.choose]

/-- An actual convergent infinite series is less than the raw-tail allowance. -/
theorem majorant_tail_lt :
    (∑' k : ℕ, majorant (k + 9)) < (1 / 10^12 : ℝ) := by
  have hgeom : Summable (fun k : ℕ => majorant 9 * (1/2:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)).mul_left (majorant 9)
  have hb := summable_majorant_shift.tsum_le_tsum majorant_shift_le hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)] at hb
  norm_num at hb
  exact hb.trans_lt (by simpa [mul_comm] using twice_initial_lt)

def firstVariationTerm (j n : ℕ) : ℝ :=
  2 * (2 * (n : ℝ) + 1) ^ j * (Theta.triangular n : ℝ) *
    radius ^ (Theta.triangular n - 1)

def secondVariationTerm (j n : ℕ) : ℝ :=
  2 * (2 * (n : ℝ) + 1) ^ j * ((Theta.triangular n).choose 2 : ℝ) *
    radius ^ (Theta.triangular n - 2)

def thirdVariationTerm (n : ℕ) : ℝ :=
  2 * ((Theta.triangular n).choose 3 : ℝ) * radius ^ (Theta.triangular n - 3)

def variationTerm (j k n : ℕ) : ℝ :=
  2 * (2 * (n : ℝ) + 1) ^ j * ((Theta.triangular n).choose k : ℝ) *
    radius ^ (Theta.triangular n - k)

theorem variationTerm_nonneg (j k n : ℕ) : 0 ≤ variationTerm j k n := by
  unfold variationTerm
  have := radius_pos
  positivity

theorem variationTerm_le_majorant {j k : ℕ} (hj : j ≤ 2) (hk : k ≤ 3) (n : ℕ) :
    variationTerm j k n ≤ majorant n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 := radius_pos
  have htri : (Theta.triangular n : ℝ) ≤ ((n : ℝ) + 1)^2 := by
    exact_mod_cast (Nat.choose_le_pow (n + 1) 2)
  have hc : ((Theta.triangular n).choose k : ℝ) ≤ ((n : ℝ) + 1)^6 := by
    calc
      _ ≤ (Theta.triangular n : ℝ)^k := by exact_mod_cast (Nat.choose_le_pow (Theta.triangular n) k)
      _ ≤ (((n : ℝ)+1)^2)^k := pow_le_pow_left₀ (by positivity) htri k
      _ = ((n : ℝ)+1)^(2*k) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith : (1:ℝ)≤(n:ℝ)+1) (by omega)
  have hfreq : (2*(n:ℝ)+1)^j ≤ (2*(n:ℝ)+1)^2 :=
    pow_le_pow_right₀ (by linarith : (1:ℝ)≤2*(n:ℝ)+1) hj
  have hrad : radius^(Theta.triangular n-k) ≤ radius^(Theta.triangular n-3) :=
    pow_le_pow_of_le_one radius_pos.le radius_lt_one.le (by omega)
  unfold variationTerm majorant
  calc
    _ ≤ 2*(2*(n:ℝ)+1)^2*((n:ℝ)+1)^6*radius^(Theta.triangular n-3) := by
      gcongr
    _ = _ := by ring

theorem summable_variation_tail {j k : ℕ} (hj : j ≤ 2) (hk : k ≤ 3) :
    Summable (fun n : ℕ => variationTerm j k (n + 9)) :=
  Summable.of_nonneg_of_le (fun _ => variationTerm_nonneg _ _ _)
    (fun n => variationTerm_le_majorant hj hk (n+9)) summable_majorant_shift

theorem variation_tail_lt {j k : ℕ} (hj : j ≤ 2) (hk : k ≤ 3) :
    (∑' n : ℕ, variationTerm j k (n + 9)) < (1/10^12:ℝ) :=
  ((summable_variation_tail hj hk).tsum_le_tsum
    (fun n => variationTerm_le_majorant hj hk (n+9)) summable_majorant_shift).trans_lt
    majorant_tail_lt

theorem variation_sum_lt_of_finite_bound {j k : ℕ} (hj : j ≤ 2) (hk : k ≤ 3)
    {C : ℝ} (hfinite : (∑ n ∈ Finset.range 8, variationTerm j k (n+1)) + (1/10^12:ℝ) < C) :
    (∑' n : ℕ, variationTerm j k (n+1)) < C := by
  have hs : Summable (fun n : ℕ => variationTerm j k (n+1)) := by
    apply (summable_nat_add_iff 8).mp
    simpa [Nat.add_assoc] using summable_variation_tail hj hk
  have heq := hs.sum_add_tsum_nat_add 8
  have ht := variation_tail_lt hj hk
  simp only [Nat.add_assoc] at heq
  linarith

/-- Exact finite parts of the six derivative/remainder budgets, with the full
raw-tail allowance included. The analytic product estimates remain separate. -/
theorem six_finite_variation_budgets :
    (∑ n ∈ Finset.range 8, firstVariationTerm 0 (n + 1)) + (1/10^12:ℝ) < 13/5 ∧
    (∑ n ∈ Finset.range 8, firstVariationTerm 1 (n + 1)) + (1/10^12:ℝ) < 91/10 ∧
    (∑ n ∈ Finset.range 8, firstVariationTerm 2 (n + 1)) + (1/10^12:ℝ) < 34 ∧
    (∑ n ∈ Finset.range 8, secondVariationTerm 0 (n + 1)) + (1/10^12:ℝ) < 211/100 ∧
    (∑ n ∈ Finset.range 8, secondVariationTerm 1 (n + 1)) + (1/10^12:ℝ) < 111/10 ∧
    (∑ n ∈ Finset.range 8, thirdVariationTerm (n + 1)) + (1/10^12:ℝ) < 161/50 := by
  norm_num [firstVariationTerm, secondVariationTerm, thirdVariationTerm, radius,
    Theta.triangular, Finset.sum_range_succ, Nat.choose]

/-- All six actual infinite derivative/remainder majorant series satisfy the
constants used in the paper. No external interval result is used here. -/
theorem six_infinite_variation_budgets :
    (∑' n : ℕ, firstVariationTerm 0 (n+1)) < 13/5 ∧
    (∑' n : ℕ, firstVariationTerm 1 (n+1)) < 91/10 ∧
    (∑' n : ℕ, firstVariationTerm 2 (n+1)) < 34 ∧
    (∑' n : ℕ, secondVariationTerm 0 (n+1)) < 211/100 ∧
    (∑' n : ℕ, secondVariationTerm 1 (n+1)) < 111/10 ∧
    (∑' n : ℕ, thirdVariationTerm (n+1)) < 161/50 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := six_finite_variation_budgets
  have hv1 (j n : ℕ) : variationTerm j 1 n = firstVariationTerm j n := by
    simp [variationTerm, firstVariationTerm]
  have hv2 (j n : ℕ) : variationTerm j 2 n = secondVariationTerm j n := rfl
  have hv3 (n : ℕ) : variationTerm 0 3 n = thirdVariationTerm n := by
    simp [variationTerm, thirdVariationTerm]
  constructor
  · simpa only [hv1] using variation_sum_lt_of_finite_bound (j:=0) (k:=1) (by omega) (by omega)
      (by simpa only [hv1] using h0)
  constructor
  · simpa only [hv1] using variation_sum_lt_of_finite_bound (j:=1) (k:=1) (by omega) (by omega)
      (by simpa only [hv1] using h1)
  constructor
  · simpa only [hv1] using variation_sum_lt_of_finite_bound (j:=2) (k:=1) (by omega) (by omega)
      (by simpa only [hv1] using h2)
  constructor
  · simpa only [hv2] using variation_sum_lt_of_finite_bound (j:=0) (k:=2) (by omega) (by omega) h3
  constructor
  · simpa only [hv2] using variation_sum_lt_of_finite_bound (j:=1) (k:=2) (by omega) (by omega) h4
  · simpa only [hv3] using variation_sum_lt_of_finite_bound (j:=0) (k:=3) (by omega) (by omega)
      (by simpa only [hv3] using h5)

end
end Erdos513.SpectralTail
