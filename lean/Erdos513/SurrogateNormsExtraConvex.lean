/-
Norm and Euclidean interpolation properties of the actual extra two-component
Section 8 formula, deduced from its polynomial Hessian factorization.
Prepared with AI assistance; formula attribution in SurrogateNormsExtra.lean.
-/
import Erdos513.SurrogateNormsExtra
import Erdos513.SurrogateNormsLift

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

theorem extra_mul {r : ℝ} (hr : 0 ≤ r) (x : Fin 2 → ℝ) :
    extra (fun i => r*x i)=r*extra x := by
  have hs : Real.sqrt (energy (fun i => r*x i))=r*Real.sqrt (energy x) := by
    rw [energy_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg hr]
  have hp : extraP (fun i => r*x i)=r^4*extraP x := by unfold extraP; ring
  rw [extra,hs,hp,extra]
  by_cases hz : r=0
  · simp [hz]
  · by_cases hx : energy x=0
    · simp [hx]
    · have hn : Real.sqrt (energy x)≠0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hx))).ne'
      field_simp <;> ring

theorem convexOn_extra_line {x y : Fin 2 → ℝ} (hx : x ∈ orthant) (hy : y ∈ orthant)
    (hne : ¬(x=0 ∧ y=0)) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => extra (line x (fun i => y i-x i) t)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (continuous_extra.comp (continuous_line _ _)).continuousOn
    (f':=fun t => extraFirst (line x (fun i => y i-x i) t) (fun i => y i-x i))
    (f'':=fun t => extraHessian (line x (fun i => y i-x i) t) (fun i => y i-x i))
  · intro t ht
    exact (extra_line_hasDerivAt _ _ t
      (energy_line_between_pos hx hy hne (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
  · intro t ht
    exact (extraFirst_line_hasDerivAt _ _ t
      (energy_line_between_pos hx hy hne (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
  · intro t _
    exact extraHessian_nonneg _ _

theorem convexOn_extra : ConvexOn ℝ orthant extra := by
  refine ⟨convex_orthant,?_⟩
  intro x hx y hy a b ha hb hab
  by_cases hzero : x=0 ∧ y=0
  · rcases hzero with ⟨rfl,rfl⟩
    simp
  · have hc := (convexOn_extra_line hx hy hzero).2
      (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
      ha hb hab
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,line_zero,line_between_one] at hc
    convert hc using 1
    congr 1
    funext i
    change a*x i+b*y i=x i+b*(y i-x i)
    rw [show a=1-b by linarith]
    ring

theorem monotoneOn_extra : MonotoneOn extra orthant := by
  intro x hx y hy hxy
  by_cases hzero : x=0 ∧ y=0
  · rcases hzero with ⟨rfl,rfl⟩
    rfl
  · have hm : MonotoneOn (fun t => extra (line x (fun i => y i-x i) t)) (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (continuous_extra.comp (continuous_line _ _)).continuousOn
        (f':=fun t => extraFirst (line x (fun i => y i-x i) t) (fun i => y i-x i))
      · intro t ht
        exact (extra_line_hasDerivAt _ _ t
          (energy_line_between_pos hx hy hzero (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
      · intro t ht
        have ht' : t ∈ Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
        apply extraFirst_nonneg
        · intro i
          exact add_nonneg (hx i) (mul_nonneg ht'.1.le (sub_nonneg.mpr (hxy i)))
        · exact fun i => sub_nonneg.mpr (hxy i)
    simpa only [line_zero,line_between_one] using
      hm (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)

/-- Every field is now proved for the exact eta=1/4,zeta=15/64 formula. -/
def extraMagnitudeNorm : MagnitudeNorm (Fin 2) where
  value := extra
  zero := extra_zero
  nonneg := fun x _ => extra_nonneg x
  zero_iff := fun x _ => extra_eq_zero_iff x
  mul := fun r hr x => extra_mul hr x
  convex := convexOn_extra
  monotone := monotoneOn_extra
  upper := fun x _ => extra_le x
  continuous := continuous_extra

def complexExtra : (Fin 2 → ℂ) → ℝ := extraMagnitudeNorm.complex

theorem complexExtra_formula (z : Fin 2 → ℂ) :
    complexExtra z = Real.sqrt (‖z 0‖^2+‖z 1‖^2)-
      ‖z 0‖^2*‖z 1‖^2/(4*(Real.sqrt (‖z 0‖^2+‖z 1‖^2))^3)-
      15*(‖z 0‖^2*‖z 1‖^2)^2/(64*(Real.sqrt (‖z 0‖^2+‖z 1‖^2))^7) := by
  simp [complexExtra,extraMagnitudeNorm,MagnitudeNorm.complex,extra,extraP,energy_two]

theorem complexExtra_add_le (z w : Fin 2 → ℂ) :
    complexExtra (z+w) ≤ complexExtra z+complexExtra w :=
  extraMagnitudeNorm.complex_add_le z w

theorem complexExtra_eq_zero_iff (z : Fin 2 → ℂ) : complexExtra z=0 ↔ z=0 :=
  extraMagnitudeNorm.complex_eq_zero_iff z

theorem complexExtra_smul (c : ℂ) (z : Fin 2 → ℂ) :
    complexExtra (c • z)=‖c‖*complexExtra z := extraMagnitudeNorm.complex_smul c z

theorem complexExtra_phase (z phase : Fin 2 → ℂ) (hp : ∀ i, ‖phase i‖=1) :
    complexExtra (fun i => phase i*z i)=complexExtra z := extraMagnitudeNorm.complex_phase z phase hp

theorem complexExtra_le_euclidean (z : Fin 2 → ℂ) : complexExtra z ≤ euclidean z :=
  extraMagnitudeNorm.complex_le_euclidean z

theorem abs_complexExtra_sub_le_euclidean (z w : Fin 2 → ℂ) :
    |complexExtra z-complexExtra w| ≤ euclidean (z-w) :=
  extraMagnitudeNorm.abs_complex_sub_le_euclidean z w

theorem convexOn_complexExtra : ConvexOn ℝ Set.univ complexExtra :=
  extraMagnitudeNorm.convexOn_complex

end
end Erdos513.SurrogateNorms
