/-
Passing the finite probability-normalized remainder estimates to convergent
infinite profile series. Companion to ProductAverages.lean.
-/
import Erdos513.ProductAverages
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Erdos513.ProductAverages

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

@[fun_prop] theorem continuous_l1 : Continuous (l1 : (ι → ℂ) → ℝ) := by
  unfold l1
  fun_prop

@[fun_prop] theorem continuous_l2 : Continuous (l2 : (ι → ℂ) → ℝ) := by
  unfold l2
  fun_prop

@[fun_prop] theorem continuous_rms : Continuous (rms : (ι → ℂ) → ℝ) := by
  unfold rms
  exact continuous_l2.div_const _

@[fun_prop] theorem continuous_meanNorm : Continuous (meanNorm : (ι → ℂ) → ℝ) := by
  unfold meanNorm
  exact continuous_l1.div_const _

@[simp] theorem rms_zero : rms (fun _ : ι => (0:ℂ)) = 0 := by simp [rms]
@[simp] theorem meanNorm_zero : meanNorm (fun _ : ι => (0:ℂ)) = 0 := by simp [meanNorm]

theorem rms_add_le (f g : ι → ℂ) : rms (fun i => f i+g i) ≤ rms f+rms g := by
  unfold rms
  rw [← add_div]
  exact div_le_div_of_nonneg_right (l2_add_le f g) (Real.sqrt_nonneg _)

theorem meanNorm_add_le (f g : ι → ℂ) : meanNorm (fun i => f i+g i) ≤ meanNorm f+meanNorm g := by
  unfold meanNorm
  rw [← add_div]
  exact div_le_div_of_nonneg_right (l1_add_le f g) (Nat.cast_nonneg _)

theorem rms_const_mul_le (c : ℂ) (f : ι → ℂ) : rms (fun i => c*f i) ≤ ‖c‖*rms f := by
  unfold rms
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (l2_mul_le_left (norm_nonneg c) (fun _ => le_rfl))
    (Real.sqrt_nonneg _)

theorem meanNorm_const_mul_le (c : ℂ) (f : ι → ℂ) :
    meanNorm (fun i => c*f i) ≤ ‖c‖*meanNorm f := by
  unfold meanNorm
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (l1_mul_le_left (fun _ => le_rfl)) (Nat.cast_nonneg _)

theorem rms_finset_sum_le {β : Type*} (s : Finset β) (f : β → ι → ℂ) :
    rms (fun i => ∑ n ∈ s, f n i) ≤ ∑ n ∈ s, rms (f n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (rms_add_le _ _).trans (add_le_add le_rfl ih)

theorem meanNorm_finset_sum_le {β : Type*} (s : Finset β) (f : β → ι → ℂ) :
    meanNorm (fun i => ∑ n ∈ s, f n i) ≤ ∑ n ∈ s, meanNorm (f n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (meanNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem rms_tsum_le_of_bound {f : ℕ → ι → ℂ} {b : ℕ → ℝ}
    (hf : ∀ i, Summable (fun n => f n i)) (hb : Summable b)
    (hbound : ∀ n, rms (f n) ≤ b n) :
    rms (fun i => ∑' n, f n i) ≤ ∑' n, b n := by
  have hf' : Summable f := Pi.summable.mpr hf
  have heq : (∑' n, f n) = fun i => ∑' n, f n i := by
    funext i
    exact Pi.tsum_apply hf'
  have hlim := continuous_rms.tendsto (∑' n, f n) |>.comp hf'.hasSum
  rw [heq] at hlim
  apply le_of_tendsto_of_tendsto' hlim hb.hasSum
  intro s
  calc
    rms (∑ n ∈ s, f n) = rms (fun i => ∑ n ∈ s, f n i) := by congr 1; funext i; simp
    _ ≤ ∑ n ∈ s, rms (f n) := rms_finset_sum_le s f
    _ ≤ ∑ n ∈ s, b n := Finset.sum_le_sum (fun n _ => hbound n)

theorem meanNorm_tsum_le_of_bound {f : ℕ → ι → ℂ} {b : ℕ → ℝ}
    (hf : ∀ i, Summable (fun n => f n i)) (hb : Summable b)
    (hbound : ∀ n, meanNorm (f n) ≤ b n) :
    meanNorm (fun i => ∑' n, f n i) ≤ ∑' n, b n := by
  have hf' : Summable f := Pi.summable.mpr hf
  have heq : (∑' n, f n) = fun i => ∑' n, f n i := by
    funext i
    exact Pi.tsum_apply hf'
  have hlim := continuous_meanNorm.tendsto (∑' n, f n) |>.comp hf'.hasSum
  rw [heq] at hlim
  apply le_of_tendsto_of_tendsto' hlim hb.hasSum
  intro s
  calc
    meanNorm (∑ n ∈ s, f n) = meanNorm (fun i => ∑ n ∈ s, f n i) := by congr 1; funext i; simp
    _ ≤ ∑ n ∈ s, meanNorm (f n) := meanNorm_finset_sum_le s f
    _ ≤ ∑ n ∈ s, b n := Finset.sum_le_sum (fun n _ => hbound n)

end Erdos513.ProductAverages
