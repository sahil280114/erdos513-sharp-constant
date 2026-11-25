/-
Polynomial estimates for the arithmetic-progression surrogate of Section 8.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance. Coordinate 0 is the middle
magnitude; coordinates 1 and 2 are endpoint magnitudes.
-/
import Erdos513.SurrogateNormsLift

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

def apP (x : Fin 3 → ℝ) : ℝ := x 1^2*x 2^2/4+x 0^2*(x 1-x 2)^2/16

def apPD (x v : Fin 3 → ℝ) : ℝ :=
  (2*x 1*v 1*x 2^2+2*x 1^2*x 2*v 2)/4+
    (2*x 0*v 0*(x 1-x 2)^2+2*x 0^2*(x 1-x 2)*(v 1-v 2))/16

def productHessian (x y u v : ℝ) : ℝ := 2*u^2*y^2+8*x*u*y*v+2*x^2*v^2

def apPD2 (x v : Fin 3 → ℝ) : ℝ :=
  productHessian (x 1) (x 2) (v 1) (v 2)/4+
    productHessian (x 0) (x 1-x 2) (v 0) (v 1-v 2)/16

theorem energy_three (x : Fin 3 → ℝ) : energy x=x 0^2+x 1^2+x 2^2 := by
  simp [energy,Fin.sum_univ_succ]
  ring

theorem pairing_three (x v : Fin 3 → ℝ) : pairing x v=x 0*v 0+x 1*v 1+x 2*v 2 := by
  simp [pairing,Fin.sum_univ_succ]
  ring

theorem apP_nonneg (x : Fin 3 → ℝ) : 0 ≤ apP x := by unfold apP; positivity

theorem apP_le (x : Fin 3 → ℝ) : apP x ≤ energy x^2/2 := by
  unfold apP
  rw [energy_three]
  have h1 := sq_nonneg (x 1^2-x 2^2)
  have h2 := sq_nonneg (x 1+x 2)
  have h3 := sq_nonneg (x 0^2)
  have h4 := mul_nonneg (sq_nonneg (x 0)) h2
  have h5 := mul_nonneg (sq_nonneg (x 0)) (add_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2)))
  nlinarith only [h1,h3,h4,h5,sq_nonneg (x 1^2+x 2^2)]

theorem productHessian_le (x y u v : ℝ) :
    productHessian x y u v ≤ 3*(x^2+y^2)*(u^2+v^2) := by
  dsimp [productHessian]
  nlinarith only [sq_nonneg (x*u-y*v),sq_nonneg (x*v-y*u)]

theorem productHessian_weighted_le (x y u v : ℝ) :
    productHessian x y u v ≤ (3/2:ℝ)*(2*x^2+y^2)*(2*u^2+v^2) := by
  dsimp [productHessian]
  nlinarith only [sq_nonneg (2*x*u-y*v),sq_nonneg (x*v-y*u)]

/-- The source's 15/16 bound on the whole Hessian, before projection
onto the tangent space. The direction is arbitrary. -/
theorem apPD2_le (x v : Fin 3 → ℝ) (hx : x ∈ orthant) :
    apPD2 x v ≤ (15/16:ℝ)*energy x*energy v := by
  have h0 := productHessian_le (x 1) (x 2) (v 1) (v 2)
  have h1 := productHessian_weighted_le (x 0) (x 1-x 2) (v 0) (v 1-v 2)
  have ha : (x 1-x 2)^2 ≤ x 1^2+x 2^2 := by nlinarith [mul_nonneg (hx 1) (hx 2)]
  have hb : 2*v 0^2+(v 1-v 2)^2 ≤ 2*energy v := by
    rw [energy_three]
    nlinarith [sq_nonneg (v 1+v 2)]
  have hv : v 1^2+v 2^2 ≤ energy v := by rw [energy_three]; nlinarith [sq_nonneg (v 0)]
  have h2 : (2*x 0^2+(x 1-x 2)^2)*(2*v 0^2+(v 1-v 2)^2) ≤
      (2*x 0^2+x 1^2+x 2^2)*(2*energy v) := by
    apply mul_le_mul
    · linarith
    · exact hb
    · positivity
    · positivity
  have h3 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ x 1^2+x 2^2)
  have h4 := mul_nonneg (sq_nonneg (x 0)) (energy_nonneg v)
  dsimp [apPD2]
  rw [energy_three]
  nlinarith only [h0,h1,h2,h3,h4]

theorem apPD2_le_energy (x v : Fin 3 → ℝ) (hx : x ∈ orthant) :
    apPD2 x v ≤ energy x*energy v := by
  have h := apPD2_le x v hx
  have hp := mul_nonneg (energy_nonneg x) (energy_nonneg v)
  nlinarith

theorem apPD_le_of_nonneg (x v : Fin 3 → ℝ) (hx : x ∈ orthant) (hv : v ∈ orthant) :
    apPD x v ≤ energy x*pairing x v := by
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  apply sub_nonneg.mp
  rw [energy_three,pairing_three]
  dsimp [apPD]
  ring_nf
  positivity

theorem apPD2_linear (x v : Fin 3 → ℝ) (a b : ℝ) :
    apPD2 x (fun i => a*v i-b*x i)=
      a^2*apPD2 x v-6*a*b*apPD x v+12*b^2*apP x := by
  dsimp [apPD2,productHessian,apPD,apP]
  ring

def apSecondNumerator (x v : Fin 3 → ℝ) : ℝ :=
  (energy x*energy v-pairing x v^2)*energy x^2-
    (energy x^2*apPD2 x v-6*energy x*pairing x v*apPD x v-
      3*energy x*apP x*energy v+15*apP x*pairing x v^2)

theorem apSecondNumerator_nonneg (x v : Fin 3 → ℝ) (hx : x ∈ orthant) :
    0 ≤ apSecondNumerator x v := by
  let w : Fin 3 → ℝ := fun i => energy x*v i-pairing x v*x i
  have hbound := apPD2_le_energy x w hx
  rw [show w=(fun i => energy x*v i-pairing x v*x i) from rfl,
    apPD2_linear,energy_linear] at hbound
  have hD : 0 ≤ energy x*energy v-pairing x v^2 := sub_nonneg.mpr (pairing_sq_le x v)
  have hP := apP_nonneg x
  have h2 : 0 ≤ 3*apP x*(energy x*energy v-pairing x v^2) := by positivity
  dsimp [apSecondNumerator]
  nlinarith only [hbound,h2]

end
end Erdos513.SurrogateNorms
