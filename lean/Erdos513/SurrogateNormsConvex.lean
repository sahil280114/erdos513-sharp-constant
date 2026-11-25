/-
Convexity, homogeneity, and coordinate monotonicity for the exact Section 8
graph surrogate formula. Source: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
-/
import Erdos513.SurrogateNormsCalculus

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

def orthant : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem convex_orthant : Convex ℝ (orthant : Set (ι → ℝ)) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem continuous_line (x v : ι → ℝ) : Continuous (line x v) := by
  unfold line
  fun_prop

@[simp] theorem line_zero (x v : ι → ℝ) : line x v 0=x := by
  funext i
  simp [line]

@[simp] theorem line_between_one (x y : ι → ℝ) : line x (fun i => y i-x i) 1=y := by
  funext i
  simp [line]

theorem energy_line_between_pos {x y : ι → ℝ} (hx : x ∈ orthant) (hy : y ∈ orthant)
    (hne : ¬(x=0 ∧ y=0)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < energy (line x (fun i => y i-x i) t) := by
  apply lt_of_le_of_ne (energy_nonneg _) (Ne.symm _)
  intro hz
  have hfun := (energy_eq_zero_iff _).mp hz
  have hpoint (i : ι) : (1-t)*x i+t*y i=0 := by
    have h := congrFun hfun i
    change x i+t*(y i-x i)=0 at h
    nlinarith only [h]
  apply hne
  constructor
  · funext i
    apply le_antisymm _ (hx i)
    by_contra h
    have hp := mul_pos (sub_pos.mpr ht.2) (lt_of_not_ge h)
    nlinarith [mul_nonneg ht.1.le (hy i),hpoint i]
  · funext i
    apply le_antisymm _ (hy i)
    by_contra h
    have hp := mul_pos ht.1 (lt_of_not_ge h)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (hx i),hpoint i]

theorem convexOn_surrogate_line {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) {x y : ι → ℝ}
    (hx : x ∈ orthant) (hy : y ∈ orthant) (hne : ¬(x=0 ∧ y=0)) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => surrogate A eta (line x (fun i => y i-x i) t)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    ((continuous_surrogate hA he0 he1).comp (continuous_line _ _)).continuousOn
    (f':=fun t => firstValue A eta (line x (fun i => y i-x i) t) (fun i => y i-x i))
    (f'':=fun t => secondNumerator A eta (line x (fun i => y i-x i) t) (fun i => y i-x i)/
      (Real.sqrt (energy (line x (fun i => y i-x i) t)))^7)
  · intro t ht
    exact (surrogate_line_hasDerivAt A eta _ _ t
      (energy_line_between_pos hx hy hne (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
  · intro t ht
    exact (firstValue_line_hasDerivAt A eta _ _ t
      (energy_line_between_pos hx hy hne (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
  · intro t _
    exact div_nonneg (secondNumerator_nonneg hA he0 he1 _ _) (by positivity)

/-- Convexity of the actual formula, with no surrogate-convexity premise. -/
theorem convexOn_surrogate {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) : ConvexOn ℝ orthant (surrogate A eta) := by
  refine ⟨convex_orthant,?_⟩
  intro x hx y hy a b ha hb hab
  by_cases hzero : x=0 ∧ y=0
  · rcases hzero with ⟨rfl,rfl⟩
    simp
  · have hc := (convexOn_surrogate_line hA he0 he1 hx hy hzero).2
      (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
      ha hb hab
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,line_zero,line_between_one] at hc
    convert hc using 1
    congr 1
    funext i
    change a*x i+b*y i=x i+b*(y i-x i)
    rw [show a=1-b by linarith]
    ring

theorem energy_mul (x : ι → ℝ) (r : ℝ) : energy (fun i => r*x i)=r^2*energy x := by
  simp [energy,mul_pow,Finset.mul_sum]

theorem quartic_mul (A : ι → ι → ℝ) (x : ι → ℝ) (r : ℝ) :
    quartic A (fun i => r*x i)=r^4*quartic A x := by
  dsimp [quartic]
  rw [← mul_div_assoc]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem surrogate_mul {A : ι → ι → ℝ} {eta r : ℝ} (hr : 0 ≤ r) (x : ι → ℝ) :
    surrogate A eta (fun i => r*x i)=r*surrogate A eta x := by
  have hs : Real.sqrt (energy (fun i => r*x i))=r*Real.sqrt (energy x) := by
    rw [energy_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg hr]
  rw [surrogate,hs,quartic_mul,surrogate]
  by_cases hz : r=0
  · simp [hz]
  · by_cases hx : energy x=0
    · simp [hx]
    · have hn : Real.sqrt (energy x) ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hx))).ne'
      field_simp <;> ring

theorem firstValue_nonneg {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) (x v : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, 0 ≤ v i) : 0 ≤ firstValue A eta x v := by
  by_cases hz : energy x=0
  · simp [firstValue,hz]
  · have hr : 0 < Real.sqrt (energy x) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg x) (Ne.symm hz))
    have hn : Real.sqrt (energy x) ≠ 0 := hr.ne'
    have hb : 0 ≤ pairing x v := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hv i)
    have hp := quartic_nonneg hA x
    have hq := quarticD_le_of_nonneg hA x v hx hv
    have hq' := mul_le_mul_of_nonneg_left hq (mul_nonneg he0 (energy_nonneg x))
    have h1 : 0 ≤ (1-2*eta)*energy x^2*pairing x v :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hb
    have h2 : 0 ≤ 3*eta*quartic A x*pairing x v := by positivity
    have hnum : 0 ≤ pairing x v*energy x^2-eta*energy x*quarticD A x v+
        3*eta*quartic A x*pairing x v := by nlinarith only [h1,h2,hq']
    have heq : firstValue A eta x v =
        (pairing x v*energy x^2-eta*energy x*quarticD A x v+
          3*eta*quartic A x*pairing x v)/(Real.sqrt (energy x))^5 := by
      dsimp [firstValue]
      rw [← Real.sq_sqrt (energy_nonneg x)]
      simp only [Real.sqrt_sq_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      field_simp <;> ring
    rw [heq]
    exact div_nonneg hnum (pow_pos hr 5).le

/-- Increasing any set of component magnitudes can only increase the formula. -/
theorem monotoneOn_surrogate {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) : MonotoneOn (surrogate A eta) orthant := by
  intro x hx y hy hxy
  by_cases hzero : x=0 ∧ y=0
  · rcases hzero with ⟨rfl,rfl⟩
    rfl
  · have hm : MonotoneOn (fun t => surrogate A eta (line x (fun i => y i-x i) t)) (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        ((continuous_surrogate hA he0 he1).comp (continuous_line _ _)).continuousOn
        (f':=fun t => firstValue A eta (line x (fun i => y i-x i) t) (fun i => y i-x i))
      · intro t ht
        exact (surrogate_line_hasDerivAt A eta _ _ t
          (energy_line_between_pos hx hy hzero (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
      · intro t ht
        have ht' : t ∈ Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
        apply firstValue_nonneg hA he0 he1
        · intro i
          exact add_nonneg (hx i) (mul_nonneg ht'.1.le (sub_nonneg.mpr (hxy i)))
        · exact fun i => sub_nonneg.mpr (hxy i)
    simpa only [line_zero,line_between_one] using
      hm (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)

theorem surrogate_add_le {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) {x y : ι → ℝ}
    (hx : x ∈ orthant) (hy : y ∈ orthant) :
    surrogate A eta (x+y) ≤ surrogate A eta x+surrogate A eta y := by
  have hc := (convexOn_surrogate hA he0 he1).2 hx hy
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  have hv : (1/2:ℝ) • x+(1/2:ℝ) • y=(fun i => (1/2:ℝ)*(x+y) i) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hv,surrogate_mul (by norm_num : (0:ℝ) ≤ 1/2)] at hc
  simp only [smul_eq_mul] at hc
  linarith

end
end Erdos513.SurrogateNorms
