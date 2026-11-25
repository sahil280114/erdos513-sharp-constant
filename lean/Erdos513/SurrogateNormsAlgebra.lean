/-
Finite algebra for the Section 8 graph surrogate norms.
Source argument: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The symmetric edge sum is represented by one half of its ordered-pair sum.
The proof works more generally for every real kernel with entries in [0,1].
New formalization prepared with AI assistance at the user's request.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Erdos513.SurrogateNorms

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def energy (x : ι → ℝ) : ℝ := ∑ i, x i^2
def pairing (x v : ι → ℝ) : ℝ := ∑ i, x i*v i

def quartic (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, A i j*x i^2*x j^2)/2

def quarticD (A : ι → ι → ℝ) (x v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*(x i*v i*x j^2+x i^2*x j*v j)

def quarticD2 (A : ι → ι → ℝ) (x v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*(v i^2*x j^2+4*x i*v i*x j*v j+x i^2*v j^2)

def admissible (A : ι → ι → ℝ) : Prop := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

theorem energy_nonneg (x : ι → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_eq_zero_iff (x : ι → ℝ) : energy x=0 ↔ x=0 := by
  constructor
  · intro h
    funext i
    have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (x j))
      (Finset.mem_univ i)
    change x i^2 ≤ energy x at hi
    rw [h] at hi
    simpa using (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
  · rintro rfl
    simp [energy]

theorem pairing_sq_le (x v : ι → ℝ) : pairing x v^2 ≤ energy x*energy v :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x v

theorem sum_product (f g : ι → ℝ) :
    (∑ i, ∑ j, f i*g j) = (∑ i, f i)*(∑ j, g j) := by
  simp only [← Finset.mul_sum,← Finset.sum_mul]

theorem quartic_nonneg {A : ι → ι → ℝ} (hA : admissible A) (x : ι → ℝ) :
    0 ≤ quartic A x := by
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hA i j).1 (sq_nonneg _)) (sq_nonneg _)

theorem quartic_le {A : ι → ι → ℝ} (hA : admissible A) (x : ι → ℝ) :
    quartic A x ≤ energy x^2/2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ i, ∑ j, x i^2*x j^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith [mul_le_mul_of_nonneg_right (hA i j).2
        (mul_nonneg (sq_nonneg (x i)) (sq_nonneg (x j)))]
    _ = _ := by rw [sum_product]; simp only [energy,pow_two]

theorem weighted_product_le {a u v : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a*u*v ≤ (|u| * |v|+u*v)/2 := by
  rw [← abs_mul]
  by_cases h : 0 ≤ u*v
  · rw [abs_of_nonneg h]
    nlinarith [mul_le_mul_of_nonneg_right ha1 h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha0 (le_of_not_ge h)]

theorem kernel_pairing_le {A : ι → ι → ℝ} (hA : admissible A) (u : ι → ℝ) :
    (∑ i, ∑ j, A i j*u i*u j) ≤
      ((∑ i, |u i|)^2+(∑ i, u i)^2)/2 := by
  calc
    _ ≤ ∑ i, ∑ j, (|u i| * |u j|+u i*u j)/2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        weighted_product_le (hA i j).1 (hA i j).2
    _ = ((∑ i, ∑ j, |u i| * |u j|)+(∑ i, ∑ j, u i*u j))/2 := by
      simp only [div_eq_mul_inv,add_mul,Finset.sum_add_distrib,← Finset.sum_mul]
    _ = _ := by rw [sum_product,sum_product]; ring

theorem abs_product_sum_sq_le (x v : ι → ℝ) :
    (∑ i, |x i*v i|)^2 ≤ energy x*energy v := by
  simpa only [abs_mul,sq_abs,energy] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) (fun i => |v i|))

/-- The source's unit tangent bound, in its homogeneous form. -/
theorem quarticD2_le_tangent {A : ι → ι → ℝ} (hA : admissible A)
    (x v : ι → ℝ) (ht : pairing x v=0) :
    quarticD2 A x v ≤ 4*energy x*energy v := by
  have hleft : (∑ i, ∑ j, A i j*v i^2*x j^2) ≤ energy v*energy x := by
    calc
      _ ≤ ∑ i, ∑ j, v i^2*x j^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        nlinarith [mul_le_mul_of_nonneg_right (hA i j).2
          (mul_nonneg (sq_nonneg (v i)) (sq_nonneg (x j)))]
      _ = _ := sum_product _ _
  have hright : (∑ i, ∑ j, A i j*x i^2*v j^2) ≤ energy x*energy v := by
    calc
      _ ≤ ∑ i, ∑ j, x i^2*v j^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        nlinarith [mul_le_mul_of_nonneg_right (hA i j).2
          (mul_nonneg (sq_nonneg (x i)) (sq_nonneg (v j)))]
      _ = _ := sum_product _ _
  have hcross := kernel_pairing_le hA (fun i => x i*v i)
  have hcs := abs_product_sum_sq_le x v
  change (∑ i, ∑ j, A i j*(x i*v i)*(x j*v j)) ≤
    ((∑ i, |x i*v i|)^2+pairing x v^2)/2 at hcross
  rw [ht] at hcross
  have he : quarticD2 A x v =
      (∑ i, ∑ j, A i j*v i^2*x j^2)+
      4*(∑ i, ∑ j, A i j*(x i*v i)*(x j*v j))+
      (∑ i, ∑ j, A i j*x i^2*v j^2) := by
    simp only [quarticD2,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  nlinarith

theorem pairing_linear (x v : ι → ℝ) (a b : ℝ) :
    pairing x (fun i => a*v i-b*x i) = a*pairing x v-b*energy x := by
  simp only [pairing,energy,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem energy_linear (x v : ι → ℝ) (a b : ℝ) :
    energy (fun i => a*v i-b*x i) =
      a^2*energy v-2*a*b*pairing x v+b^2*energy x := by
  simp only [pairing,energy,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quarticD2_linear (A : ι → ι → ℝ) (x v : ι → ℝ) (a b : ℝ) :
    quarticD2 A x (fun i => a*v i-b*x i) =
      a^2*quarticD2 A x v-6*a*b*quarticD A x v+12*b^2*quartic A x := by
  simp only [quarticD2,quarticD,quartic,div_eq_mul_inv,mul_assoc,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def secondNumerator (A : ι → ι → ℝ) (eta : ℝ) (x v : ι → ℝ) : ℝ :=
  (energy x*energy v-pairing x v^2)*energy x^2-
    eta*(energy x^2*quarticD2 A x v-6*energy x*pairing x v*quarticD A x v-
      3*energy x*quartic A x*energy v+15*quartic A x*pairing x v^2)

/-- Positivity of the full directional Hessian numerator, obtained by
projecting away the radial direction without division. -/
theorem secondNumerator_nonneg {A : ι → ι → ℝ} (hA : admissible A)
    {eta : ℝ} (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) (x v : ι → ℝ) :
    0 ≤ secondNumerator A eta x v := by
  let w : ι → ℝ := fun i => energy x*v i-pairing x v*x i
  have hw : pairing x w=0 := by
    rw [show w=(fun i => energy x*v i-pairing x v*x i) from rfl,pairing_linear]
    ring
  have hbound := quarticD2_le_tangent hA x w hw
  rw [show w=(fun i => energy x*v i-pairing x v*x i) from rfl,
    quarticD2_linear,energy_linear] at hbound
  have hD : 0 ≤ energy x*energy v-pairing x v^2 := sub_nonneg.mpr (pairing_sq_le x v)
  have hP := quartic_nonneg hA x
  have h1 : 0 ≤ (1-4*eta)*energy x^2*(energy x*energy v-pairing x v^2) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hD
  have h2 : 0 ≤ 3*eta*quartic A x*(energy x*energy v-pairing x v^2) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hbound he0
  dsimp [secondNumerator]
  nlinarith only [h1,h2,h3]

/-- An upper bound for the quartic directional derivative along an increasing
nonnegative magnitude vector. It gives coordinate monotonicity of the norm. -/
theorem quarticD_le_of_nonneg {A : ι → ι → ℝ} (hA : admissible A)
    (x v : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, 0 ≤ v i) :
    quarticD A x v ≤ 2*energy x*pairing x v := by
  calc
    _ ≤ ∑ i, ∑ j, ((x i*v i)*x j^2+x i^2*(x j*v j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hp : 0 ≤ x i*v i*x j^2+x i^2*x j*v j :=
        add_nonneg (mul_nonneg (mul_nonneg (hx i) (hv i)) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (sq_nonneg _) (hx j)) (hv j))
      have h := mul_le_mul_of_nonneg_right (hA i j).2 hp
      nlinarith only [h]
    _ = 2*energy x*pairing x v := by
      simp only [Finset.sum_add_distrib]
      rw [sum_product,sum_product]
      dsimp [energy,pairing]
      ring

end
end Erdos513.SurrogateNorms
