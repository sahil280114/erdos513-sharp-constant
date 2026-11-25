/-
A proved lifting principle from convex increasing norms on nonnegative
magnitudes to complex component norms, used by Section 8's AP and extra
formulas. New formalization prepared with AI assistance.
-/
import Erdos513.SurrogateNormsComplex

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Explicit properties of an actual magnitude formula. Instantiations below
prove every field from its defining polynomial/radical expression. -/
structure MagnitudeNorm (ι : Type*) [Fintype ι] where
  value : (ι → ℝ) → ℝ
  zero : value 0=0
  nonneg : ∀ x ∈ orthant, 0 ≤ value x
  zero_iff : ∀ x ∈ orthant, value x=0 ↔ x=0
  mul : ∀ (r : ℝ), 0 ≤ r → ∀ x, value (fun i => r*x i)=r*value x
  convex : ConvexOn ℝ orthant value
  monotone : MonotoneOn value orthant
  upper : ∀ x ∈ orthant, value x ≤ Real.sqrt (energy x)
  continuous : Continuous value

namespace MagnitudeNorm

def complex (F : MagnitudeNorm ι) (z : ι → ℂ) : ℝ := F.value (fun i => ‖z i‖)

theorem add_le (F : MagnitudeNorm ι) {x y : ι → ℝ}
    (hx : x ∈ orthant) (hy : y ∈ orthant) : F.value (x+y) ≤ F.value x+F.value y := by
  have h := F.convex.2 hx hy (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  have he : (1/2:ℝ) • x+(1/2:ℝ) • y=(fun i => (1/2:ℝ)*(x+y) i) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,F.mul _ (by norm_num)] at h
  simp only [smul_eq_mul] at h
  linarith

@[simp] theorem complex_zero (F : MagnitudeNorm ι) : F.complex 0=0 := by
  change F.value (fun _ => ‖(0:ℂ)‖)=0
  rw [show (fun _ : ι => ‖(0:ℂ)‖)=(0:ι→ℝ) by funext i; simp]
  exact F.zero

@[simp] theorem complex_neg (F : MagnitudeNorm ι) (z : ι → ℂ) :
    F.complex (-z)=F.complex z := by simp [complex]

theorem complex_add_le (F : MagnitudeNorm ι) (z w : ι → ℂ) :
    F.complex (z+w) ≤ F.complex z+F.complex w := by
  calc
    _ ≤ F.value ((fun i => ‖z i‖)+(fun i => ‖w i‖)) :=
      F.monotone (fun _ => norm_nonneg _)
        (fun i => add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i => norm_add_le _ _)
    _ ≤ _ := F.add_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem complex_smul (F : MagnitudeNorm ι) (c : ℂ) (z : ι → ℂ) :
    F.complex (c • z)=‖c‖*F.complex z := by
  simpa only [complex,Pi.smul_apply,norm_smul] using F.mul ‖c‖ (norm_nonneg c) (fun i => ‖z i‖)

def seminorm (F : MagnitudeNorm ι) : Seminorm ℂ (ι → ℂ) :=
  Seminorm.of F.complex F.complex_add_le F.complex_smul

theorem complex_eq_zero_iff (F : MagnitudeNorm ι) (z : ι → ℂ) :
    F.complex z=0 ↔ z=0 := by
  rw [complex,F.zero_iff _ (fun _ => norm_nonneg _)]
  constructor
  · intro h
    funext i
    exact norm_eq_zero.mp (congrFun h i)
  · rintro rfl
    funext i
    simp

theorem complex_phase (F : MagnitudeNorm ι) (z phase : ι → ℂ)
    (hp : ∀ i, ‖phase i‖=1) : F.complex (fun i => phase i*z i)=F.complex z := by
  simp [complex,hp]

theorem complex_nonneg (F : MagnitudeNorm ι) (z : ι → ℂ) : 0 ≤ F.complex z :=
  F.nonneg _ (fun _ => norm_nonneg _)

theorem complex_le_euclidean (F : MagnitudeNorm ι) (z : ι → ℂ) :
    F.complex z ≤ euclidean z := F.upper _ (fun _ => norm_nonneg _)

theorem abs_complex_sub_le_euclidean (F : MagnitudeNorm ι) (z w : ι → ℂ) :
    |F.complex z-F.complex w| ≤ euclidean (z-w) := by
  have hz := F.complex_add_le (z-w) w
  rw [sub_add_cancel] at hz
  have hw := F.complex_add_le (w-z) z
  rw [sub_add_cancel] at hw
  have he : F.complex (w-z)=F.complex (z-w) := by
    rw [show w-z=-(z-w) by abel,complex_neg]
  rw [he] at hw
  have hb := F.complex_le_euclidean (z-w)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem continuous_complex (F : MagnitudeNorm ι) : Continuous F.complex :=
  F.continuous.comp (continuous_pi fun i => (continuous_apply i).norm)

theorem convexOn_complex (F : MagnitudeNorm ι) : ConvexOn ℝ Set.univ F.complex := by
  refine ⟨convex_univ,?_⟩
  intro z _ w _ a b ha hb _
  have h := F.complex_add_le (a • z) (b • w)
  have hm (r : ℝ) (hr : 0 ≤ r) (v : ι → ℂ) : F.complex (r • v)=r*F.complex v := by
    change F.value (fun i => ‖r • v i‖)=_
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact F.mul r hr _
  rw [hm a ha z,hm b hb w] at h
  exact h

end MagnitudeNorm
end
end Erdos513.SurrogateNorms
