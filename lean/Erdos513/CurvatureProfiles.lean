/-
Arbitrary bilateral curvature profiles from Sections 11--12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.

The curvature sequence is arbitrary and may contain zeros. This file does not
assert that an arbitrary entire function has produced such a limiting profile.
-/
import Erdos513.ThetaPairing
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Compactness.Compact

namespace Erdos513.CurvatureProfiles

open Filter
open scoped Topology BigOperators

abbrev Curvatures := ℤ → ℂ

def boundedBy (w : Curvatures) (R : ℝ) : Prop := ∀ j : ℤ, ‖w j‖ ≤ R

noncomputable def positiveProduct (w : Curvatures) (k : ℤ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.range n, w (k + (r : ℤ)) ^ (n - r)

noncomputable def negativeProduct (w : Curvatures) (k : ℤ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.range n, w (k - 1 - (r : ℤ)) ^ (n - r)

noncomputable def phase (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp ((((2 * (n : ℝ) + 1) * x : ℝ) : ℂ) * Complex.I)

noncomputable def profileTerm (w : Curvatures) (k : ℤ) (x : ℝ) (n : ℕ) : ℂ :=
  phase n x * positiveProduct w k n + phase n (-x) * negativeProduct w k n

noncomputable def profile (w : Curvatures) (k : ℤ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, profileTerm w k x n

noncomputable def truncatedProfile (w : Curvatures) (k : ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, profileTerm w k x n

/-- The exact Gaussian tail allowance for truncation before term `N`. -/
noncomputable def tailBound (R : ℝ) (N : ℕ) : ℝ :=
  2 * R ^ Theta.triangular N / (1 - R ^ (N + 1))

theorem sum_weights (n : ℕ) :
    ∑ r ∈ Finset.range n, (n - r) = Theta.triangular n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hsum : ∑ r ∈ Finset.range n, (n + 1 - r) =
          ∑ r ∈ Finset.range n, ((n - r) + 1) := by
        apply Finset.sum_congr rfl
        intro r hr
        have h := Finset.mem_range.mp hr
        omega
      rw [hsum, Finset.sum_add_distrib, ih, Theta.triangular_succ]
      simp [Nat.add_assoc]

@[simp] theorem norm_phase (n : ℕ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem norm_positiveProduct_le {w : Curvatures} {R : ℝ} (_hR : 0 ≤ R)
    (hw : boundedBy w R) (k : ℤ) (n : ℕ) :
    ‖positiveProduct w k n‖ ≤ R ^ Theta.triangular n := by
  calc
    ‖positiveProduct w k n‖ = ∏ r ∈ Finset.range n, ‖w (k + (r : ℤ))‖ ^ (n - r) := by
      simp [positiveProduct, norm_prod, norm_pow]
    _ ≤ ∏ r ∈ Finset.range n, R ^ (n - r) := by
      apply Finset.prod_le_prod₀
      · intro r _
        exact pow_nonneg (norm_nonneg _) _
      · intro r _
        exact pow_le_pow_left₀ (norm_nonneg _) (hw _) _
    _ = R ^ Theta.triangular n := by rw [Finset.prod_pow_eq_pow_sum, sum_weights]

theorem norm_negativeProduct_le {w : Curvatures} {R : ℝ} (_hR : 0 ≤ R)
    (hw : boundedBy w R) (k : ℤ) (n : ℕ) :
    ‖negativeProduct w k n‖ ≤ R ^ Theta.triangular n := by
  calc
    ‖negativeProduct w k n‖ = ∏ r ∈ Finset.range n, ‖w (k - 1 - (r : ℤ))‖ ^ (n - r) := by
      simp [negativeProduct, norm_prod, norm_pow]
    _ ≤ ∏ r ∈ Finset.range n, R ^ (n - r) := by
      apply Finset.prod_le_prod₀
      · intro r _
        exact pow_nonneg (norm_nonneg _) _
      · intro r _
        exact pow_le_pow_left₀ (norm_nonneg _) (hw _) _
    _ = R ^ Theta.triangular n := by rw [Finset.prod_pow_eq_pow_sum, sum_weights]

theorem norm_profileTerm_le {w : Curvatures} {R : ℝ} (hR : 0 ≤ R)
    (hw : boundedBy w R) (k : ℤ) (x : ℝ) (n : ℕ) :
    ‖profileTerm w k x n‖ ≤ 2 * R ^ Theta.triangular n := by
  calc
    ‖profileTerm w k x n‖ ≤ ‖phase n x * positiveProduct w k n‖ +
        ‖phase n (-x) * negativeProduct w k n‖ := norm_add_le _ _
    _ = ‖positiveProduct w k n‖ + ‖negativeProduct w k n‖ := by simp
    _ ≤ 2 * R ^ Theta.triangular n := by
      linarith [norm_positiveProduct_le hR hw k n, norm_negativeProduct_le hR hw k n]

theorem norm_profileTerm_le_geometric {w : Curvatures} {R : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hw : boundedBy w R) (k : ℤ) (x : ℝ) (n : ℕ) :
    ‖profileTerm w k x n‖ ≤ 2 * R ^ n :=
  (norm_profileTerm_le hR hw k x n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hR hR1.le (Theta.le_triangular n)) (by norm_num))

theorem summable_profileTerms {w : Curvatures} {R : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hw : boundedBy w R) (k : ℤ) (x : ℝ) :
    Summable (profileTerm w k x) :=
  ((summable_geometric_of_lt_one hR hR1).mul_left 2).of_norm_bounded
    (norm_profileTerm_le_geometric hR hR1 hw k x)

theorem triangular_add_lower (N j : ℕ) :
    Theta.triangular N + (N + 1) * j ≤ Theta.triangular (N + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show N + (j + 1) = (N + j) + 1 by omega, Theta.triangular_succ]
      nlinarith

theorem norm_profileTerm_tail_le {w : Curvatures} {R : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hw : boundedBy w R)
    (k : ℤ) (x : ℝ) (N j : ℕ) :
    ‖profileTerm w k x (j + N)‖ ≤
      (2 * R ^ Theta.triangular N) * (R ^ (N + 1)) ^ j := by
  calc
    ‖profileTerm w k x (j + N)‖ ≤ 2 * R ^ Theta.triangular (j + N) :=
      norm_profileTerm_le hR hw k x _
    _ ≤ 2 * R ^ (Theta.triangular N + (N + 1) * j) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_of_le_one hR hR1.le
      simpa only [Nat.add_comm j N] using triangular_add_lower N j
    _ = _ := by rw [pow_add, pow_mul]; ring

theorem tail_majorant_hasSum {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (N : ℕ) :
    HasSum (fun j : ℕ => (2 * R ^ Theta.triangular N) * (R ^ (N + 1)) ^ j)
      (tailBound R N) := by
  have hr : R ^ (N + 1) < 1 := pow_lt_one₀ hR hR1 (by omega)
  simpa only [tailBound, div_eq_mul_inv] using
    (hasSum_geometric_of_lt_one (pow_nonneg hR _) hr).mul_left (2 * R ^ Theta.triangular N)

/-- The full profile and its finite window differ by a uniform Gaussian tail,
valid also when R=0 or individual curvatures vanish. -/
theorem norm_profile_sub_truncated_le {w : Curvatures} {R : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hw : boundedBy w R) (k : ℤ) (N : ℕ) (x : ℝ) :
    ‖profile w k x - truncatedProfile w k N x‖ ≤ tailBound R N := by
  have hs := (summable_profileTerms hR hR1 hw k x).sum_add_tsum_nat_add N
  change truncatedProfile w k N x + ∑' j : ℕ, profileTerm w k x (j + N) = profile w k x at hs
  have heq : profile w k x - truncatedProfile w k N x =
      ∑' j : ℕ, profileTerm w k x (j + N) := by rw [← hs]; ring
  rw [heq]
  exact tsum_of_norm_bounded (tail_majorant_hasSum hR hR1 N)
    (norm_profileTerm_tail_le hR hR1 hw k x N)

theorem tailBound_nonneg {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (N : ℕ) :
    0 ≤ tailBound R N := by
  apply div_nonneg
  · positivity
  · exact (sub_pos.mpr (pow_lt_one₀ hR hR1 (by omega : N + 1 ≠ 0))).le

theorem tailBound_le_geometric {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (N : ℕ) :
    tailBound R N ≤ (2 / (1 - R)) * R ^ N := by
  have hr : R ^ (N + 1) < 1 := pow_lt_one₀ hR hR1 (by omega)
  have hpow : R ^ (N + 1) ≤ R := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hR hR1.le (by omega : 1 ≤ N + 1)
  calc
    tailBound R N ≤ (2 * R ^ N) / (1 - R ^ (N + 1)) := by
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hR hR1.le (Theta.le_triangular N)) (by norm_num)
    _ ≤ (2 * R ^ N) / (1 - R) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hR1) (by linarith)
    _ = _ := by ring

theorem tendsto_tailBound_zero {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) :
    Tendsto (tailBound R) atTop (𝓝 0) := by
  apply squeeze_zero (tailBound_nonneg hR hR1) (tailBound_le_geometric hR hR1)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hR hR1).const_mul (2 / (1 - R))

@[fun_prop] theorem continuous_positiveProduct (k : ℤ) (n : ℕ) :
    Continuous (fun w : Curvatures => positiveProduct w k n) := by
  unfold positiveProduct
  fun_prop

@[fun_prop] theorem continuous_negativeProduct (k : ℤ) (n : ℕ) :
    Continuous (fun w : Curvatures => negativeProduct w k n) := by
  unfold negativeProduct
  fun_prop

@[fun_prop] theorem continuous_phase (n : ℕ) : Continuous (phase n) := by
  unfold phase
  fun_prop

@[fun_prop] theorem continuous_profileTerm (k : ℤ) (n : ℕ) :
    Continuous (fun p : Curvatures × ℝ => profileTerm p.1 k p.2 n) := by
  unfold profileTerm
  fun_prop

/-- A finite profile is jointly continuous in its finitely many curvature
coordinates and its real angle. -/
@[fun_prop] theorem continuous_truncatedProfile (k : ℤ) (N : ℕ) :
    Continuous (fun p : Curvatures × ℝ => truncatedProfile p.1 k N p.2) := by
  unfold truncatedProfile
  apply continuous_finsetSum
  intro n _
  exact continuous_profileTerm k n

/-- The same geometric majorant works simultaneously for every bounded
curvature sequence and every real angle. -/
theorem tendstoUniformlyOn_truncatedProfile {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1)
    (k : ℤ) :
    TendstoUniformlyOn
      (fun N (p : Curvatures × ℝ) => truncatedProfile p.1 k N p.2)
      (fun p => profile p.1 k p.2) atTop {p | boundedBy p.1 R} := by
  apply tendstoUniformlyOn_tsum_nat_eventually
    ((summable_geometric_of_lt_one hR hR1).mul_left 2)
  exact Eventually.of_forall (fun n p hp => norm_profileTerm_le_geometric hR hR1 hp k p.2 n)

/-- The full profile is jointly continuous on the bounded-curvature domain. -/
theorem continuousOn_profile {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (k : ℤ) :
    ContinuousOn (fun p : Curvatures × ℝ => profile p.1 k p.2)
      {p | boundedBy p.1 R} := by
  apply continuousOn_tsum (fun n => (continuous_profileTerm k n).continuousOn)
    ((summable_geometric_of_lt_one hR hR1).mul_left 2)
  intro n p hp
  exact norm_profileTerm_le_geometric hR hR1 hp k p.2 n

/-- The admissible curvature box is compact in the product topology. -/
theorem isCompact_boundedBy (R : ℝ) : IsCompact {w : Curvatures | boundedBy w R} := by
  have h := isCompact_pi_infinite (fun _ : ℤ => isCompact_closedBall (0 : ℂ) R)
  simpa only [boundedBy, Metric.mem_closedBall, dist_zero_right] using h

theorem phase_pair (n : ℕ) (x : ℝ) :
    phase n x + phase n (-x) = 2 * (Real.cos ((2 * (n : ℝ) + 1) * x) : ℂ) := by
  simpa only [phase, mul_neg, Complex.ofReal_neg, Complex.ofReal_cos] using
    (Complex.two_cos ((((2 * (n : ℝ) + 1) * x : ℝ) : ℂ))).symm

@[simp] theorem positiveProduct_const (w : ℂ) (k : ℤ) (n : ℕ) :
    positiveProduct (fun _ => w) k n = w ^ Theta.triangular n := by
  rw [positiveProduct, Finset.prod_pow_eq_pow_sum, sum_weights]

@[simp] theorem negativeProduct_const (w : ℂ) (k : ℤ) (n : ℕ) :
    negativeProduct (fun _ => w) k n = w ^ Theta.triangular n := by
  rw [negativeProduct, Finset.prod_pow_eq_pow_sum, sum_weights]

theorem profile_const (w : ℂ) (k : ℤ) (x : ℝ) :
    profile (fun _ => w) k x =
      ∑' n : ℕ, 2 * w ^ Theta.triangular n * (Real.cos ((2 * (n : ℝ) + 1) * x) : ℂ) := by
  apply tsum_congr
  intro n
  rw [profileTerm, positiveProduct_const, negativeProduct_const, ← add_mul, phase_pair]
  ring

/-- At constant curvature the arbitrary profile is exactly the original theta
profile, linking the perturbative comparison to its base function. -/
theorem profile_const_theta (q t : ℝ) (k : ℤ) (x : ℝ) :
    profile (fun _ => (q : ℂ) * Theta.arc t) k x =
      2 * (Real.cos x : ℂ) * Theta.innerSeries q t (Real.cos x ^ 2) := by
  rw [profile_const]
  simp_rw [Theta.cos_odd, Complex.ofReal_mul]
  rw [Theta.innerSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  ring

theorem truncatedProfile_congr_window {w v : Curvatures} (k : ℤ) (N : ℕ)
    (h : ∀ j ∈ Set.Icc (k - (N : ℤ)) (k + (N : ℤ)), w j = v j) (x : ℝ) :
    truncatedProfile w k N x = truncatedProfile v k N x := by
  apply Finset.sum_congr rfl
  intro n hn
  have hnN := Finset.mem_range.mp hn
  have hp : positiveProduct w k n = positiveProduct v k n := by
    apply Finset.prod_congr rfl
    intro r hr
    congr 1
    apply h
    have hrn := Finset.mem_range.mp hr
    constructor <;> omega
  have hm : negativeProduct w k n = negativeProduct v k n := by
    apply Finset.prod_congr rfl
    intro r hr
    congr 1
    apply h
    have hrn := Finset.mem_range.mp hr
    constructor <;> omega
  rw [profileTerm, profileTerm, hp, hm]

/-- Agreement on a finite curvature window controls the whole infinite
profile, uniformly in its angle. -/
theorem norm_profile_sub_le_of_window {w v : Curvatures} {R : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hw : boundedBy w R) (hv : boundedBy v R)
    (k : ℤ) (N : ℕ)
    (h : ∀ j ∈ Set.Icc (k - (N : ℤ)) (k + (N : ℤ)), w j = v j) (x : ℝ) :
    ‖profile w k x - profile v k x‖ ≤ 2 * tailBound R N := by
  have ht := truncatedProfile_congr_window k N h x
  have hwerr := norm_profile_sub_truncated_le hR hR1 hw k N x
  have hverr := norm_profile_sub_truncated_le hR hR1 hv k N x
  rw [← ht, norm_sub_rev] at hverr
  calc
    ‖profile w k x - profile v k x‖ =
        ‖(profile w k x - truncatedProfile w k N x) +
          (truncatedProfile w k N x - profile v k x)‖ := by congr 1; ring
    _ ≤
        ‖profile w k x - truncatedProfile w k N x‖ +
          ‖truncatedProfile w k N x - profile v k x‖ := norm_add_le _ _
    _ ≤ 2 * tailBound R N := by linarith

end Erdos513.CurvatureProfiles
