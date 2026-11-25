/-
Finite-coordinate matrix interfaces for validated Newton certificates.
The matrix acts on column vectors, and all norm bounds refer to the actual
induced operator norm for the standard sup norm on Fin n → ℝ.
New formalization prepared with AI assistance.
-/
import Erdos513.ValidatedRoot
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Erdos513.ValidatedMatrix

open scoped BigOperators Matrix

noncomputable def matrixCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin

theorem matrixCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) :
    matrixCLM A x i = ∑ j, A i j*x j := rfl

theorem matrixCLM_one {n : ℕ} :
    matrixCLM (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  ext x i
  change ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i = x i
  rw [Matrix.one_mulVec]

theorem matrixCLM_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixCLM (A-B) = matrixCLM A-matrixCLM B := by
  ext x i
  change ((A-B) *ᵥ x) i = (A *ᵥ x) i-(B *ᵥ x) i
  rw [Matrix.sub_mulVec]
  rfl

theorem matrixCLM_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    matrixCLM (A*B) = (matrixCLM A).comp (matrixCLM B) := by
  ext x i
  change ((A*B) *ᵥ x) i = (A *ᵥ (B *ᵥ x)) i
  rw [Matrix.mulVec_mulVec]

theorem matrixCLM_newton_derivative {n : ℕ} (J A : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousLinearMap.id ℝ (Fin n → ℝ)-(matrixCLM J).comp (matrixCLM A) =
      matrixCLM (1-J*A) := by
  rw [matrixCLM_sub,matrixCLM_one,matrixCLM_mul]

/-- Absolute row-sum bounds control the actual induced sup operator norm. -/
theorem matrixCLM_norm_le_of_rowSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {k : ℝ}
    (hk : 0 ≤ k) (hrow : ∀ i, ∑ j, |A i j| ≤ k) : ‖matrixCLM A‖ ≤ k := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hk (norm_nonneg x))).mpr
  intro i
  rw [matrixCLM_apply,Real.norm_eq_abs]
  calc
    |∑ j, A i j*x j| ≤ ∑ j, |A i j*x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |A i j| * |x j| := by simp only [abs_mul]
    _ ≤ ∑ j, |A i j| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
        (abs_nonneg _)
    _ = (∑ j, |A i j|)*‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ k*‖x‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg x)

/-- In dimension three, the nine bounds |A_ij|≤k/3 imply the operator bound. -/
theorem matrixCLM_norm_le_of_entry_third (A : Matrix (Fin 3) (Fin 3) ℝ) {k : ℝ}
    (hentry : ∀ i j, |A i j| ≤ k/3) : ‖matrixCLM A‖ ≤ k := by
  have hk : 0 ≤ k := by
    have h := hentry 0 0
    linarith [abs_nonneg (A 0 0)]
  apply matrixCLM_norm_le_of_rowSum A hk
  intro i
  calc
    (∑ j, |A i j|) ≤ ∑ _j : Fin 3, k/3 := Finset.sum_le_sum (fun j _ => hentry i j)
    _ = k := by simp; ring

theorem norm_fin_three_le_of_coordinates {x : Fin 3 → ℝ} {eta : ℝ}
    (hcoord : ∀ i, |x i| ≤ eta) : ‖x‖ ≤ eta := by
  have heta : 0 ≤ eta := (abs_nonneg (x 0)).trans (hcoord 0)
  apply (pi_norm_le_iff_of_nonneg heta).mpr
  intro i
  simpa only [Real.norm_eq_abs] using hcoord i

/-- Complete dimension-three certificate interface. It takes the true
Fréchet derivative, three residual coordinate bounds and nine Jacobian-error
entry bounds, and proves a unique genuine root in the actual coordinate box. -/
theorem existsUnique_root_fin_three
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {c : Fin 3 → ℝ} {r eta k : ℝ}
    (hr : 0 ≤ r)
    (hF : ∀ x, (∀ i, |x i-c i| ≤ r) → HasFDerivAt F (matrixCLM (A x)) x)
    (hres : ∀ i, |(J *ᵥ F c) i| ≤ eta)
    (hD : ∀ x, (∀ i, |x i-c i| ≤ r) → ∀ i j, |(1-J*A x) i j| ≤ k/3)
    (hk : k < 1) (hbox : eta+k*r ≤ r) :
    ∃! x, (∀ i, |x i-c i| ≤ r) ∧ F x = 0 := by
  apply ValidatedRoot.existsUnique_root_fin_box (J:=matrixCLM J) hr hF
    (norm_fin_three_le_of_coordinates hres) _ hk hbox
  intro x hx
  rw [matrixCLM_newton_derivative]
  exact matrixCLM_norm_le_of_entry_third _ (hD x hx)

end Erdos513.ValidatedMatrix
