/-
The exact finite multiplication compression used in Section6 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. The matrix and its
principal minors are mathematical definitions, independent of a certificate.
New formalization prepared with AI assistance.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace Erdos513.PlateauGram

noncomputable section
open scoped Matrix BigOperators

@[ext] structure Row where
  g : ℝ
  a0 : ℝ
  a1 : ℝ
  b0 : ℝ
  b1 : ℝ
  f0 : ℝ
  f1 : ℝ

def d2 (C : ℝ) (r : Row) : ℝ := C^2-r.g^2-(r.a0^2+r.a1^2)
def d1 (C : ℝ) (r : Row) : ℝ := d2 C r-(r.b0^2+r.b1^2)
def d0 (C : ℝ) (r : Row) : ℝ := d1 C r-(r.f0^2+r.f1^2)
def o12 (r : Row) : ℝ := r.g*r.a1+r.a0*r.b0+r.a1*r.b1
def o01 (r : Row) : ℝ := o12 r+r.b0*r.f0+r.b1*r.f1
def o02 (r : Row) : ℝ := r.g*r.b1+r.a0*r.f0+r.a1*r.f1
def minor01 (C : ℝ) (r : Row) : ℝ := d0 C r*d1 C r-(o01 r)^2
def minor02 (C : ℝ) (r : Row) : ℝ := d0 C r*d2 C r-(o02 r)^2
def minor12 (C : ℝ) (r : Row) : ℝ := d1 C r*d2 C r-(o12 r)^2
def determinant (C : ℝ) (r : Row) : ℝ :=
  d0 C r*d1 C r*d2 C r-2*o01 r*o02 r*o12 r-
    d0 C r*(o12 r)^2-d1 C r*(o02 r)^2-d2 C r*(o01 r)^2

def tests (C : ℝ) (r : Row) : Fin 7 → ℝ :=
  ![d0 C r,d1 C r,d2 C r,minor01 C r,minor02 C r,minor12 C r,determinant C r]

def Necessary (C : ℝ) (r : Row) : Prop := ∀ i, 0 ≤ tests C r i

/-- Output frequencies are listed in the order (0,first),(0,second),
(1,first),(1,second),...,(3,second). -/
def compression (r : Row) : Matrix (Fin 8) (Fin 3) ℝ := !![
  0,0,0;
  r.g,0,0;
  r.a0,0,0;
  r.a1,r.g,0;
  r.b0,r.a0,0;
  r.b1,r.a1,r.g;
  r.f0,r.b0,r.a0;
  r.f1,r.b1,r.a1]

def capMatrix (C : ℝ) (r : Row) : Matrix (Fin 3) (Fin 3) ℝ := !![
  d0 C r,-o01 r,-o02 r;
  -o01 r,d1 C r,-o12 r;
  -o02 r,-o12 r,d2 C r]

def CompressionBound (C : ℝ) (r : Row) : Prop :=
  ∀ u : Fin 3 → ℝ, (∑ k, ((compression r *ᵥ u) k)^2) ≤ C^2*∑ j, (u j)^2

theorem capMatrix_eq_identity_sub_gram (C : ℝ) (r : Row) :
    capMatrix C r = C^2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)-
      (compression r).transpose*compression r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [capMatrix,compression,d0,d1,d2,o01,o02,o12,Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

theorem capMatrix_isHermitian (C : ℝ) (r : Row) : (capMatrix C r).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [capMatrix,Matrix.conjTranspose_apply]

theorem capMatrix_quadratic (C : ℝ) (r : Row) (u : Fin 3 → ℝ) :
    star u ⬝ᵥ (capMatrix C r *ᵥ u) =
      C^2*(∑ j, (u j)^2)-∑ k, ((compression r *ᵥ u) k)^2 := by
  simp [dotProduct,Matrix.mulVec,capMatrix,compression,d0,d1,d2,o01,o02,o12,
    Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail]
  ring

theorem capMatrix_posSemidef {C : ℝ} {r : Row} (h : CompressionBound C r) :
    (capMatrix C r).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨capMatrix_isHermitian C r,?_⟩
  intro u
  rw [capMatrix_quadratic]
  exact sub_nonneg.mpr (h u)

theorem determinant_eq_det (C : ℝ) (r : Row) :
    determinant C r = (capMatrix C r).det := by
  simp [capMatrix,Matrix.det_fin_three,determinant]
  ring

theorem necessary_of_posSemidef {C : ℝ} {r : Row} (h : (capMatrix C r).PosSemidef) :
    Necessary C r := by
  have h0 := h.diag_nonneg (i:=0)
  have h1 := h.diag_nonneg (i:=1)
  have h2 := h.diag_nonneg (i:=2)
  have h01 := (h.submatrix (![0,1] : Fin 2 → Fin 3)).det_nonneg
  have h02 := (h.submatrix (![0,2] : Fin 2 → Fin 3)).det_nonneg
  have h12 := (h.submatrix (![1,2] : Fin 2 → Fin 3)).det_nonneg
  have hd := h.det_nonneg
  rw [← determinant_eq_det] at hd
  intro i
  fin_cases i <;> simp only [tests,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
  · simpa [capMatrix] using h0
  · simpa [capMatrix] using h1
  · simpa [capMatrix] using h2
  · rw [Matrix.det_fin_two] at h01
    simpa [capMatrix,Matrix.submatrix,minor01,pow_two] using h01
  · rw [Matrix.det_fin_two] at h02
    simpa [capMatrix,Matrix.submatrix,minor02,pow_two] using h02
  · rw [Matrix.det_fin_two] at h12
    simpa [capMatrix,Matrix.submatrix,minor12,pow_two] using h12
  · exact hd

theorem necessary_of_compressionBound {C : ℝ} {r : Row} (h : CompressionBound C r) :
    Necessary C r := necessary_of_posSemidef (capMatrix_posSemidef h)

end
end Erdos513.PlateauGram
