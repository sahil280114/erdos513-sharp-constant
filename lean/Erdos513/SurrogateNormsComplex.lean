/-
Actual complex norm properties of the Section 8 graph surrogate formula.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance.
-/
import Erdos513.SurrogateNormsConvex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

def complexSurrogate (A : ι → ι → ℝ) (eta : ℝ) (z : ι → ℂ) : ℝ :=
  surrogate A eta (fun i => ‖z i‖)

def euclidean (z : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖z i‖^2)

@[simp] theorem complexSurrogate_zero (A : ι → ι → ℝ) (eta : ℝ) :
    complexSurrogate A eta 0=0 := by
  simp [complexSurrogate,surrogate,energy,quartic]

@[simp] theorem complexSurrogate_neg (A : ι → ι → ℝ) (eta : ℝ) (z : ι → ℂ) :
    complexSurrogate A eta (-z)=complexSurrogate A eta z := by
  simp [complexSurrogate]

theorem complexSurrogate_nonneg {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) (z : ι → ℂ) : 0 ≤ complexSurrogate A eta z :=
  surrogate_nonneg hA he0 he1 _

theorem complexSurrogate_le_euclidean {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (z : ι → ℂ) : complexSurrogate A eta z ≤ euclidean z :=
  surrogate_le hA he0 _

theorem complexSurrogate_eq_zero_iff {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) (z : ι → ℂ) :
    complexSurrogate A eta z=0 ↔ z=0 := by
  constructor
  · intro h
    have hl := surrogate_lower hA he0 (fun i => ‖z i‖)
    change (1-eta/2)*Real.sqrt (energy (fun i => ‖z i‖)) ≤ complexSurrogate A eta z at hl
    rw [h] at hl
    have he : Real.sqrt (energy (fun i => ‖z i‖))=0 := by
      have hp : 0<1-eta/2 := by linarith
      nlinarith [Real.sqrt_nonneg (energy (fun i => ‖z i‖))]
    have hz := (energy_eq_zero_iff (fun i => ‖z i‖)).mp
      ((Real.sqrt_eq_zero (energy_nonneg _)).mp he)
    funext i
    exact norm_eq_zero.mp (congrFun hz i)
  · rintro rfl
    exact complexSurrogate_zero _ _

theorem complexSurrogate_mono {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) {z w : ι → ℂ}
    (hzw : ∀ i, ‖z i‖ ≤ ‖w i‖) :
    complexSurrogate A eta z ≤ complexSurrogate A eta w :=
  monotoneOn_surrogate hA he0 he1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hzw

theorem complexSurrogate_phase (A : ι → ι → ℝ) (eta : ℝ) (z phase : ι → ℂ)
    (hp : ∀ i, ‖phase i‖=1) :
    complexSurrogate A eta (fun i => phase i*z i)=complexSurrogate A eta z := by
  simp [complexSurrogate,norm_mul,hp]

/-- The complex triangle inequality follows from the proved real convexity
and monotonicity; it is not an assumed property of a surrogate formula. -/
theorem complexSurrogate_add_le {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) (z w : ι → ℂ) :
    complexSurrogate A eta (z+w) ≤ complexSurrogate A eta z+complexSurrogate A eta w := by
  calc
    _ ≤ surrogate A eta ((fun i => ‖z i‖)+(fun i => ‖w i‖)) :=
      monotoneOn_surrogate hA he0 he1 (fun _ => norm_nonneg _)
        (fun i => add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i => norm_add_le _ _)
    _ ≤ _ := surrogate_add_le hA he0 he1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem complexSurrogate_smul (A : ι → ι → ℝ) (eta : ℝ) (c : ℂ) (z : ι → ℂ) :
    complexSurrogate A eta (c • z)=‖c‖*complexSurrogate A eta z := by
  simpa only [complexSurrogate,Pi.smul_apply,norm_smul] using
    (surrogate_mul (A:=A) (eta:=eta) (norm_nonneg c) (fun i => ‖z i‖))

def complexSeminorm {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) : Seminorm ℂ (ι → ℂ) :=
  Seminorm.of (complexSurrogate A eta) (complexSurrogate_add_le hA he0 he1)
    (complexSurrogate_smul A eta)

/-- Separation makes the bundled seminorm a genuine norm. -/
theorem complexSeminorm_eq_zero_iff {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) (z : ι → ℂ) :
    complexSeminorm hA he0 he1 z=0 ↔ z=0 :=
  complexSurrogate_eq_zero_iff hA he0 he1 z

/-- The exact Euclidean 1-Lipschitz estimate used in angular and parameter
interpolation, written without changing the ambient Pi norm instance. -/
theorem abs_complexSurrogate_sub_le_euclidean {A : ι → ι → ℝ} (hA : admissible A)
    {eta : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) (z w : ι → ℂ) :
    |complexSurrogate A eta z-complexSurrogate A eta w| ≤ euclidean (z-w) := by
  have hz := complexSurrogate_add_le hA he0 he1 (z-w) w
  rw [sub_add_cancel] at hz
  have hw := complexSurrogate_add_le hA he0 he1 (w-z) z
  rw [sub_add_cancel] at hw
  have he : complexSurrogate A eta (w-z)=complexSurrogate A eta (z-w) := by
    rw [show w-z=-(z-w) by abel,complexSurrogate_neg]
  rw [he] at hw
  have hb := complexSurrogate_le_euclidean hA he0 (z-w)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem continuous_complexSurrogate {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) : Continuous (complexSurrogate A eta) := by
  exact (continuous_surrogate hA he0 he1).comp
    (continuous_pi fun i => (continuous_apply i).norm)

/-- Convexity in the underlying real vector space, as needed for interpolation. -/
theorem convexOn_complexSurrogate {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) :
    ConvexOn ℝ Set.univ (complexSurrogate A eta) := by
  refine ⟨convex_univ,?_⟩
  intro z _ w _ a b ha hb _
  have h := complexSurrogate_add_le hA he0 he1 (a • z) (b • w)
  have hm (r : ℝ) (hr : 0 ≤ r) (v : ι → ℂ) :
      complexSurrogate A eta (r • v)=r*complexSurrogate A eta v := by
    change surrogate A eta (fun i => ‖r • v i‖)=_
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact surrogate_mul hr _
  rw [hm a ha z,hm b hb w] at h
  exact h

end
end Erdos513.SurrogateNorms
