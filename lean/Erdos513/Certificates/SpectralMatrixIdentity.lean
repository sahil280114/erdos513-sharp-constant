import Erdos513.Certificates.SpectralData

/-! Algebraic interpretation of the two determinant output nodes. These
identities are proved for the actual real graph semantics; they do not depend
on the interval certificates or on a witness-generating program. -/

namespace Erdos513.Certificates.Spectral
open Erdos513.Certificates.IntervalKernel

deriving instance DecidableEq for Instr

theorem determinant_first_identity (env : ℕ → ℝ) :
    Annotated.value graph env 2031 =
      Annotated.value graph env 2026 * Annotated.value graph env 2027 -
      Annotated.value graph env 2021 ^ 2 := by
  have ha := Annotated.value_at graph env 2031 (.add 2028 2030)
    (by decide +kernel) (by intro j hj; simp [Instr.refs] at hj; omega)
  have hm := Annotated.value_at graph env 2028 (.mul 2026 2027)
    (by decide +kernel) (by intro j hj; simp [Instr.refs] at hj; omega)
  have hn := Annotated.value_at graph env 2030 (.neg 2029)
    (by decide +kernel) (by intro j hj; simp [Instr.refs] at hj; omega)
  have hp := Annotated.value_at graph env 2029 (.pow 2021 2)
    (by decide +kernel) (by intro j hj; simp [Instr.refs] at hj; omega)
  simp only [Instr.value] at ha hm hn hp
  rw [ha, hm, hn, hp]
  ring

theorem determinant_second_identity (env : ℕ → ℝ) :
    Annotated.value graph env 2049 =
      Annotated.value graph env 2044 * Annotated.value graph env 2045 -
      Annotated.value graph env 2042 ^ 2 := by
  have ha := Annotated.value_at graph env 2049 (.add 2046 2048)
    (by decide +kernel) (by intro j hj; simp [Instr.refs] at hj; omega)
  have hm := Annotated.value_at graph env 2046 (.mul 2044 2045)
    (by decide +kernel) (by intro j hj; simp [Instr.refs] at hj; omega)
  have hn := Annotated.value_at graph env 2048 (.neg 2047)
    (by decide +kernel) (by intro j hj; simp [Instr.refs] at hj; omega)
  have hp := Annotated.value_at graph env 2047 (.pow 2042 2)
    (by decide +kernel) (by intro j hj; simp [Instr.refs] at hj; omega)
  simp only [Instr.value] at ha hm hn hp
  rw [ha, hm, hn, hp]
  ring

theorem quadratic_positive_of_det (a b c x y : ℝ) (ha : 0 < a)
    (hd : 0 < a*c-b^2) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < a*x^2 + 2*b*x*y + c*y^2 := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (by simpa [hy])
    subst y
    simpa using mul_pos ha (sq_pos_of_ne_zero hx)
  · have hh := mul_pos hd (sq_pos_of_ne_zero hy)
    have he : a*(a*x^2 + 2*b*x*y + c*y^2) =
        (a*x+b*y)^2 + (a*c-b^2)*y^2 := by ring
    have hprod : 0 < a*(a*x^2 + 2*b*x*y + c*y^2) := by
      rw [he]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hh
    exact (mul_pos_iff_of_pos_left ha).mp hprod

end Erdos513.Certificates.Spectral
