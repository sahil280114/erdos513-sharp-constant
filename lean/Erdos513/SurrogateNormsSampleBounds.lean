/-
Algebraic directed bounds for Section8 sample norms. A rational upper square
root and a rational lower correction suffice; every inequality is checked
against the actual norm formula. No floating-point computation is trusted.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsProductInterpolation

namespace Erdos513.SurrogateSamples

open SurrogateNorms
open scoped BigOperators

noncomputable section

def correctedRoot (S P Q : ℝ) : ℝ :=
  Real.sqrt S-P/(Real.sqrt S)^3-Q/(Real.sqrt S)^7

theorem correctedRoot_factor {S : ℝ} (hS : 0<S) (P Q : ℝ) :
    correctedRoot S P Q=Real.sqrt S*(1-P/S^2-Q/S^4) := by
  have hr : Real.sqrt S≠0 := (Real.sqrt_pos.mpr hS).ne'
  have hs : (Real.sqrt S)^2=S := Real.sq_sqrt hS.le
  calc
    _ = Real.sqrt S*(1-P/((Real.sqrt S)^2)^2-Q/((Real.sqrt S)^2)^4) := by
      unfold correctedRoot
      field_simp
      <;> ring
    _ = _ := by rw [hs]

/-- A sample upper bound uses only polynomial inequalities, after providing
an upper root R and lower normalized correction L. The correction lower bound
may be coarsened by any exact rational arithmetic procedure. -/
theorem correctedRoot_le {S P Q R L : ℝ} (hS : 0<S)
    (hR : 0 ≤ R) (hroot : S ≤ R^2) (hL : L ≤ 1)
    (hcorrection : L*S^4 ≤ P*S^2+Q) :
    correctedRoot S P Q ≤ R*(1-L) := by
  have hs4 : 0<S^4 := pow_pos hS 4
  have hc : L ≤ P/S^2+Q/S^4 := by
    rw [← div_le_div_iff_of_pos_right hs4] at hcorrection
    convert hcorrection using 1 <;> field_simp <;> ring
  have hr : Real.sqrt S ≤ R := Real.sqrt_le_iff.mpr ⟨hR,hroot⟩
  rw [correctedRoot_factor hS]
  calc
    _ ≤ Real.sqrt S*(1-L) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    _ ≤ R*(1-L) := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hL)

variable {ι : Type*} [Fintype ι]

theorem complexSurrogate_eq_correctedRoot (A : ι → ι → ℝ) (eta : ℝ) (z : ι → ℂ) :
    complexSurrogate A eta z=correctedRoot (∑ i, ‖z i‖^2)
      (eta*quartic A (fun i => ‖z i‖)) 0 := by
  simp only [complexSurrogate,surrogate,correctedRoot,energy,zero_div,sub_zero]

/-- Directed sample bound for every graph surrogate used by S and D. -/
theorem graph_sample_le (A : ι → ι → ℝ) (eta : ℝ) (z : ι → ℂ)
    {R L : ℝ} (hS : 0<(∑ i, ‖z i‖^2)) (hR : 0 ≤ R)
    (hroot : (∑ i, ‖z i‖^2) ≤ R^2) (hL : L ≤ 1)
    (hcorrection : L*(∑ i, ‖z i‖^2)^2 ≤ eta*quartic A (fun i => ‖z i‖)) :
    complexSurrogate A eta z ≤ R*(1-L) := by
  rw [complexSurrogate_eq_correctedRoot]
  apply correctedRoot_le hS hR hroot hL
  have h := mul_le_mul_of_nonneg_right hcorrection (sq_nonneg (∑ i, ‖z i‖^2))
  convert h using 1 <;> ring

theorem complexExtra_eq_correctedRoot (z : Fin 2 → ℂ) :
    complexExtra z=correctedRoot (‖z 0‖^2+‖z 1‖^2)
      ((1/4:ℝ)*(‖z 0‖^2*‖z 1‖^2))
      ((15/64:ℝ)*(‖z 0‖^2*‖z 1‖^2)^2) := by
  rw [complexExtra_formula]
  simp only [correctedRoot,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Directed eta=1/4,zeta=15/64 sample bound. -/
theorem extra_sample_le (z : Fin 2 → ℂ) {R L : ℝ}
    (hS : 0<‖z 0‖^2+‖z 1‖^2) (hR : 0 ≤ R)
    (hroot : ‖z 0‖^2+‖z 1‖^2 ≤ R^2) (hL : L ≤ 1)
    (hcorrection : L*(‖z 0‖^2+‖z 1‖^2)^4 ≤
      (1/4:ℝ)*(‖z 0‖^2*‖z 1‖^2)*(‖z 0‖^2+‖z 1‖^2)^2+
        (15/64:ℝ)*(‖z 0‖^2*‖z 1‖^2)^2) :
    complexExtra z ≤ R*(1-L) := by
  rw [complexExtra_eq_correctedRoot]
  exact correctedRoot_le hS hR hroot hL hcorrection

/-- A directed upper bound U for sqrt(YZ) gives the required lower bound
for the AP squared magnitude gap. A negative lower estimate is clipped at 0. -/
theorem ap_gap_lower {y z U : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hU : 0 ≤ U) (hroot : y^2*z^2 ≤ U^2) :
    max 0 (y^2+z^2-2*U) ≤ (y-z)^2 := by
  have hp : y*z ≤ U := by
    nlinarith [mul_nonneg hy hz]
  exact max_le (sq_nonneg _) (by nlinarith)

/-- Directed AP sample bound, including the extra square-root comparison for
the endpoint magnitude difference. -/
theorem ap_sample_le (z : Fin 3 → ℂ) {R L U : ℝ}
    (hS : 0<‖z 0‖^2+‖z 1‖^2+‖z 2‖^2) (hR : 0 ≤ R)
    (hroot : ‖z 0‖^2+‖z 1‖^2+‖z 2‖^2 ≤ R^2) (hL : L ≤ 1)
    (hU : 0 ≤ U) (hUroot : ‖z 1‖^2*‖z 2‖^2 ≤ U^2)
    (hcorrection : L*(‖z 0‖^2+‖z 1‖^2+‖z 2‖^2)^2 ≤
      ‖z 1‖^2*‖z 2‖^2/4+
        ‖z 0‖^2*max 0 (‖z 1‖^2+‖z 2‖^2-2*U)/16) :
    complexAP z ≤ R*(1-L) := by
  have hg := ap_gap_lower (norm_nonneg (z 1)) (norm_nonneg (z 2)) hU hUroot
  have hc : L*(‖z 0‖^2+‖z 1‖^2+‖z 2‖^2)^2 ≤
      ‖z 1‖^2*‖z 2‖^2/4+‖z 0‖^2*(‖z 1‖-‖z 2‖)^2/16 := by
    have hm := mul_le_mul_of_nonneg_left hg (sq_nonneg ‖z 0‖)
    linarith
  have hb := correctedRoot_le (P:=‖z 1‖^2*‖z 2‖^2/4+
      ‖z 0‖^2*(‖z 1‖-‖z 2‖)^2/16) (Q:=0) hS hR hroot hL (by
    have h := mul_le_mul_of_nonneg_right hc (sq_nonneg (‖z 0‖^2+‖z 1‖^2+‖z 2‖^2))
    convert h using 1 <;> ring)
  simpa only [correctedRoot,zero_div,sub_zero,complexAP_formula] using hb

end
end Erdos513.SurrogateSamples
