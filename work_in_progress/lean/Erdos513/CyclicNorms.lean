/-
Normalized finite L1 and L2 norms for the Section 12 cyclic comparison.
These definitions apply to any finite index set; permutations give the cyclic
shift invariance used for repeated curvature factors.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Erdos513.CyclicNorms

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def norm2 (f : ι → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ / Real.sqrt (Fintype.card ι)

noncomputable def meanAbs (f : ι → ℂ) : ℝ :=
  (∑ k, ‖f k‖) / (Fintype.card ι : ℝ)

theorem norm2_nonneg (f : ι → ℂ) : 0 ≤ norm2 f := by
  unfold norm2
  positivity

theorem meanAbs_nonneg (f : ι → ℂ) : 0 ≤ meanAbs f := by
  unfold meanAbs
  positivity

@[simp] theorem norm2_zero : norm2 (fun _ : ι => 0) = 0 := by
  simp [norm2]

@[simp] theorem meanAbs_zero : meanAbs (fun _ : ι => 0) = 0 := by
  simp [meanAbs]

theorem norm2_sq (f : ι → ℂ) :
    norm2 f ^ 2 = (∑ k, ‖f k‖ ^ 2) / (Fintype.card ι : ℝ) := by
  simp only [norm2, div_pow, EuclideanSpace.norm_sq_eq, PiLp.toLp_apply,
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem norm2_add_le (f g : ι → ℂ) :
    norm2 (fun k => f k + g k) ≤ norm2 f + norm2 g := by
  change ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι) + WithLp.toLp 2 g‖ / _ ≤ _
  have h := div_le_div_of_nonneg_right
    (norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ ι) (WithLp.toLp 2 g))
    (Real.sqrt_nonneg (Fintype.card ι))
  simpa only [add_div, norm2] using h

theorem meanAbs_add_le (f g : ι → ℂ) :
    meanAbs (fun k => f k + g k) ≤ meanAbs f + meanAbs g := by
  unfold meanAbs
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => norm_add_le _ _)
    (Nat.cast_nonneg _)

theorem norm2_mono {f g : ι → ℂ} (h : ∀ k, ‖f k‖ ≤ ‖g k‖) :
    norm2 f ≤ norm2 g := by
  unfold norm2
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply]
  exact Finset.sum_le_sum fun k _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h k)

theorem norm2_const_mul (c : ℂ) (f : ι → ℂ) :
    norm2 (fun k => c * f k) = ‖c‖ * norm2 f := by
  change ‖c • (WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ / _ = _
  rw [norm_smul, mul_div_assoc]
  rfl

theorem meanAbs_const_mul (c : ℂ) (f : ι → ℂ) :
    meanAbs (fun k => c * f k) = ‖c‖ * meanAbs f := by
  simp only [meanAbs, norm_mul, ← Finset.mul_sum, mul_div_assoc]

theorem norm2_mul_le {f g : ι → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ k, ‖f k‖ ≤ C) :
    norm2 (fun k => f k * g k) ≤ C * norm2 g := by
  calc
    _ ≤ norm2 (fun k => (C : ℂ) * g k) := by
      apply norm2_mono
      intro k
      simp only [norm_mul, Complex.norm_real, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _)
    _ = _ := by rw [norm2_const_mul, Complex.norm_real, abs_of_nonneg hC]

theorem norm2_mul_le_right {f g : ι → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ k, ‖g k‖ ≤ C) :
    norm2 (fun k => f k * g k) ≤ C * norm2 f := by
  simpa only [mul_comm] using norm2_mul_le (g := f) hC hg

theorem meanAbs_mul_le {f g : ι → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ k, ‖f k‖ ≤ C) :
    meanAbs (fun k => f k * g k) ≤ C * meanAbs g := by
  unfold meanAbs
  rw [← mul_div_assoc, ← Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _)

/-- Normalized Cauchy--Schwarz for the mean absolute product. -/
theorem meanAbs_mul_le_norm2_mul (f g : ι → ℂ) :
    meanAbs (fun k => f k * g k) ≤ norm2 f * norm2 g := by
  unfold meanAbs norm2
  rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [EuclideanSpace.norm_eq, PiLp.toLp_apply, norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => ‖f k‖) (fun k => ‖g k‖)

theorem norm2_comp_perm (f : ι → ℂ) (e : Equiv.Perm ι) :
    norm2 (fun k => f (e k)) = norm2 f := by
  apply (sq_eq_sq₀ (norm2_nonneg _) (norm2_nonneg _)).mp
  rw [norm2_sq, norm2_sq, e.sum_comp]

theorem meanAbs_comp_perm (f : ι → ℂ) (e : Equiv.Perm ι) :
    meanAbs (fun k => f (e k)) = meanAbs f := by
  unfold meanAbs
  rw [e.sum_comp]

theorem continuous_norm2 : Continuous (norm2 : (ι → ℂ) → ℝ) := by
  unfold norm2
  exact (PiLp.continuous_toLp 2).norm.div_const _

end Erdos513.CyclicNorms
