/-
Norm and Euclidean interpolation properties of the actual arithmetic-progression
Section 8 formula, deduced from its proved Hessian bound.
Prepared with AI assistance; formula attribution in SurrogateNormsAPCalculus.lean.
-/
import Erdos513.SurrogateNormsAPCalculus
import Erdos513.SurrogateNormsLift

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

theorem ap_mul {r : ℝ} (hr : 0 ≤ r) (x : Fin 3 → ℝ) :
    ap (fun i => r*x i)=r*ap x := by
  have hs : Real.sqrt (energy (fun i => r*x i))=r*Real.sqrt (energy x) := by
    rw [energy_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg hr]
  have hp : apP (fun i => r*x i)=r^4*apP x := by unfold apP; ring
  rw [ap,hs,hp,ap]
  by_cases hz : r=0
  · simp [hz]
  · by_cases hx : energy x=0
    · simp [hx]
    · have hn : Real.sqrt (energy x)≠0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hx))).ne'
      field_simp <;> ring

theorem convexOn_ap_line {x y : Fin 3 → ℝ} (hx : x ∈ orthant) (hy : y ∈ orthant)
    (hne : ¬(x=0 ∧ y=0)) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => ap (line x (fun i => y i-x i) t)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (continuous_ap.comp (continuous_line _ _)).continuousOn
    (f':=fun t => apFirst (line x (fun i => y i-x i) t) (fun i => y i-x i))
    (f'':=fun t => apSecondNumerator (line x (fun i => y i-x i) t) (fun i => y i-x i)/
      (Real.sqrt (energy (line x (fun i => y i-x i) t)))^7)
  · intro t ht
    exact (ap_line_hasDerivAt _ _ t
      (energy_line_between_pos hx hy hne (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
  · intro t ht
    exact (apFirst_line_hasDerivAt _ _ t
      (energy_line_between_pos hx hy hne (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
  · intro t ht
    have ht' : t ∈ Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
    apply div_nonneg (apSecondNumerator_nonneg _ _ ?_) (by positivity)
    intro i
    change 0 ≤ x i+t*(y i-x i)
    have hp := add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.2.le) (hx i))
      (mul_nonneg ht'.1.le (hy i))
    nlinarith only [hp]

theorem convexOn_ap : ConvexOn ℝ orthant ap := by
  refine ⟨convex_orthant,?_⟩
  intro x hx y hy a b ha hb hab
  by_cases hzero : x=0 ∧ y=0
  · rcases hzero with ⟨rfl,rfl⟩
    simp
  · have hc := (convexOn_ap_line hx hy hzero).2
      (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
      ha hb hab
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,line_zero,line_between_one] at hc
    convert hc using 1
    congr 1
    funext i
    change a*x i+b*y i=x i+b*(y i-x i)
    rw [show a=1-b by linarith]
    ring

theorem monotoneOn_ap : MonotoneOn ap orthant := by
  intro x hx y hy hxy
  by_cases hzero : x=0 ∧ y=0
  · rcases hzero with ⟨rfl,rfl⟩
    rfl
  · have hm : MonotoneOn (fun t => ap (line x (fun i => y i-x i) t)) (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (continuous_ap.comp (continuous_line _ _)).continuousOn
        (f':=fun t => apFirst (line x (fun i => y i-x i) t) (fun i => y i-x i))
      · intro t ht
        exact (ap_line_hasDerivAt _ _ t
          (energy_line_between_pos hx hy hzero (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
      · intro t ht
        have ht' : t ∈ Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
        apply apFirst_nonneg
        · intro i
          exact add_nonneg (hx i) (mul_nonneg ht'.1.le (sub_nonneg.mpr (hxy i)))
        · exact fun i => sub_nonneg.mpr (hxy i)
    simpa only [line_zero,line_between_one] using
      hm (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)

/-- Every field is now proved for the exact arithmetic-progression formula. -/
def apMagnitudeNorm : MagnitudeNorm (Fin 3) where
  value := ap
  zero := ap_zero
  nonneg := fun x _ => ap_nonneg x
  zero_iff := fun x _ => ap_eq_zero_iff x
  mul := fun r hr x => ap_mul hr x
  convex := convexOn_ap
  monotone := monotoneOn_ap
  upper := fun x _ => ap_le x
  continuous := continuous_ap

def complexAP : (Fin 3 → ℂ) → ℝ := apMagnitudeNorm.complex

theorem complexAP_formula (z : Fin 3 → ℂ) :
    complexAP z = Real.sqrt (‖z 0‖^2+‖z 1‖^2+‖z 2‖^2)-
      (‖z 1‖^2*‖z 2‖^2/4+‖z 0‖^2*(‖z 1‖-‖z 2‖)^2/16)/
        (Real.sqrt (‖z 0‖^2+‖z 1‖^2+‖z 2‖^2))^3 := by
  simp [complexAP,apMagnitudeNorm,MagnitudeNorm.complex,ap,apP,energy_three]

theorem complexAP_add_le (z w : Fin 3 → ℂ) :
    complexAP (z+w) ≤ complexAP z+complexAP w :=
  apMagnitudeNorm.complex_add_le z w

theorem complexAP_eq_zero_iff (z : Fin 3 → ℂ) : complexAP z=0 ↔ z=0 :=
  apMagnitudeNorm.complex_eq_zero_iff z

theorem complexAP_smul (c : ℂ) (z : Fin 3 → ℂ) :
    complexAP (c • z)=‖c‖*complexAP z := apMagnitudeNorm.complex_smul c z

theorem complexAP_phase (z phase : Fin 3 → ℂ) (hp : ∀ i, ‖phase i‖=1) :
    complexAP (fun i => phase i*z i)=complexAP z := apMagnitudeNorm.complex_phase z phase hp

theorem complexAP_le_euclidean (z : Fin 3 → ℂ) : complexAP z ≤ euclidean z :=
  apMagnitudeNorm.complex_le_euclidean z

theorem abs_complexAP_sub_le_euclidean (z w : Fin 3 → ℂ) :
    |complexAP z-complexAP w| ≤ euclidean (z-w) :=
  apMagnitudeNorm.abs_complex_sub_le_euclidean z w

theorem convexOn_complexAP : ConvexOn ℝ Set.univ complexAP :=
  apMagnitudeNorm.convexOn_complex

end
end Erdos513.SurrogateNorms
