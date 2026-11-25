/-
The source Section 6 Schur inequalities from genuine finite multiplier
compressions. This proof uses positive semidefinite Toeplitz Gram matrices
and exact determinant identities, avoiding an unformalized Schwarz-Pick step.
The resulting inequalities are exactly those in Howe--Huffman--Kohlmeyer--
Kruer, Hexagon2611.00583v1, Section 6. Prepared with AI assistance.
-/
import Erdos513.PlateauAnalyticCompression
import Erdos513.PlateauPFormulas

namespace Erdos513.PlateauSchur

open PlateauFourier
open scoped Matrix BigOperators
noncomputable section

def toeplitz (c u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![
  1,0,0,0;
  1,1,0,0;
  c,1,1,0;
  u,c,1,1]

def matrix3 (C c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![
  C^2-2-c^2,-(1+c),-c;
  -(1+c),C^2-2,-1;
  -c,-1,C^2-1]

def matrix4 (C c u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![
  C^2-2-c^2-u^2,-(1+c+c*u),-(c+u),-u;
  -(1+c+c*u),C^2-2-c^2,-(1+c),-c;
  -(c+u),-(1+c),C^2-2,-1;
  -u,-c,-1,C^2-1]

def CompressionBound (C c u : ℝ) : Prop := ∀ x : Fin 4 → ℝ,
  (∑ k, ((toeplitz c u *ᵥ x) k)^2) ≤ C^2*∑ j, (x j)^2

theorem matrix4_quadratic (C c u : ℝ) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ (matrix4 C c u *ᵥ x) =
      C^2*(∑ j, (x j)^2)-∑ k, ((toeplitz c u *ᵥ x) k)^2 := by
  simp [dotProduct,Matrix.mulVec,matrix4,toeplitz,Fin.sum_univ_four,
    Matrix.vecHead,Matrix.vecTail]
  ring

theorem matrix4_posSemidef {C c u : ℝ} (h : CompressionBound C c u) :
    (matrix4 C c u).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix4,Matrix.conjTranspose_apply]
  · rw [matrix4_quadratic]
    exact sub_nonneg.mpr (h x)

theorem matrix3_submatrix (C c u : ℝ) :
    (matrix4 C c u).submatrix Fin.succ Fin.succ=matrix3 C c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix4,matrix3,Matrix.submatrix]

structure InitialCoefficients (G : ℝ → ℂ) (c u : ℝ) : Prop where
  zero : coeff G 0=1
  one : coeff G 1=1
  two : coeff G 2=(c:ℂ)
  three : coeff G 3=(u:ℂ)
  neg_one : coeff G (-1)=0
  neg_two : coeff G (-2)=0
  neg_three : coeff G (-3)=0

theorem compressionBound_of_boundary_cap {G : ℝ → ℂ} (hG : Continuous G)
    {C c u : ℝ} (hcap : ∀ θ, ‖G θ‖ ≤ C)
    (hc : InitialCoefficients G c u) : CompressionBound C c u := by
  intro x
  have hC : 0 ≤ C := (norm_nonneg _).trans (hcap 0)
  have hz : coeff (fun _ : ℝ => (0:ℂ))=fun _ => 0 := by
    funext k
    simp [coeff_eq_integral]
  have h := convolution_energy_le hG (g:=fun _ => (0:ℂ)) continuous_const
    (fun θ => by simpa using (sq_le_sq₀ (norm_nonneg _) hC).mpr (hcap θ))
    (fun j : Fin 4 => (x j:ℂ)) 4
  simp only [hz,mul_zero,Finset.sum_const_zero,norm_zero,zero_pow,add_zero] at h
  norm_num only [Fin.sum_univ_four,Fin.val_zero,Fin.val_one,Fin.val_two,Fin.coe_ofNat_eq_mod,
    Nat.reduceMod,Nat.cast_zero,Nat.cast_one,Int.reduceSub,hc.zero,hc.one,hc.two,hc.three,
    hc.neg_one,hc.neg_two,hc.neg_three,mul_zero,mul_one,add_zero,zero_add,
    ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  simpa [toeplitz,Matrix.mulVec,dotProduct,Fin.sum_univ_four,mul_comm] using h

def k3 : ℝ := (PlateauP.cap^2-PlateauP.cap-1)^2*
  (PlateauP.cap^2+PlateauP.cap-1)^2/(PlateauP.cap^2-1)
def k4 : ℝ := PlateauP.cap^2*(PlateauP.cap^2-PlateauP.cap-1)*
  (PlateauP.cap^2+PlateauP.cap-1)

theorem k3_pos : 0<k3 := by norm_num [k3,PlateauP.cap]
theorem k4_pos : 0<k4 := by norm_num [k4,PlateauP.cap]

theorem determinant3_identity (c : ℝ) :
    (matrix3 PlateauP.cap c).det=k3*(1-(PlateauP.xi c)^2) := by
  norm_num [matrix3,Matrix.det_fin_three,k3,PlateauP.xi,PlateauP.r0,PlateauP.s0,
    PlateauP.schurL,PlateauP.a0,PlateauP.cap]
  ring

set_option maxRecDepth 2000 in
theorem determinant4_identity (c u : ℝ) :
    (matrix4 PlateauP.cap c u).det=
      k4*((PlateauP.allowance c)^2-(u-PlateauP.c2 c)^2) := by
  rw [Matrix.det_succ_row_zero]
  norm_num [matrix4,Matrix.det_fin_three,Matrix.submatrix,Fin.sum_univ_four,Fin.succAbove,k4,
    PlateauP.allowance,PlateauP.c2,PlateauP.xi,PlateauP.r0,PlateauP.s0,
    PlateauP.schurL,PlateauP.a0,PlateauP.cap]
  ring

/-- Both Schur inequalities, obtained solely from the positive multiplier
compression of the actual capped scalar boundary function. -/
theorem schur_of_boundary_cap {G : ℝ → ℂ} (hG : Continuous G) {c u : ℝ}
    (hcap : ∀ θ, ‖G θ‖ ≤ PlateauP.cap) (hc : InitialCoefficients G c u) :
    (PlateauP.xi c)^2 ≤ 1 ∧ |u-PlateauP.c2 c| ≤ PlateauP.allowance c := by
  have h4 := matrix4_posSemidef (compressionBound_of_boundary_cap hG hcap hc)
  have h3 := (h4.submatrix Fin.succ).det_nonneg
  rw [matrix3_submatrix,determinant3_identity] at h3
  have hxi : (PlateauP.xi c)^2 ≤ 1 := by
    have hh := (mul_nonneg_iff_of_pos_left k3_pos).mp h3
    linarith
  have ha : 0 ≤ PlateauP.allowance c :=
    mul_nonneg PlateauP.r0_pos.le (sub_nonneg.mpr hxi)
  have hd := h4.det_nonneg
  rw [determinant4_identity] at hd
  have hh := (mul_nonneg_iff_of_pos_left k4_pos).mp hd
  refine ⟨hxi,?_⟩
  apply (sq_le_sq₀ (abs_nonneg _) ha).mp
  rw [sq_abs]
  linarith

end
end Erdos513.PlateauSchur
