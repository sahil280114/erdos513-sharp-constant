/- Scalar circle quadrature with the source's coefficient second-derivative bound.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedEuclideanQuadrature

namespace Erdos513.MixedScalarQuadrature
open Complex MeasureTheory SurrogateGrid MixedEuclideanQuadrature MixedFourier
open scoped Real BigOperators
noncomputable section

variable {α : Type*} [Fintype α] {N : ℕ} [NeZero N]

theorem sqrt_energy_le (c : α → ℂ) (frequency : α → ℤ) :
    Real.sqrt (∑ a,‖c a‖^2*(frequency a:ℝ)^4)≤∑ a,‖c a‖*(frequency a:ℝ)^2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)),?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ)
    (f:=fun a => ‖c a‖*(frequency a:ℝ)^2) (fun a _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  simpa only [mul_pow,←pow_mul] using h

theorem scalar_norm (z : Fin 1 → ℂ) : (euclideanMagnitudeNorm (Fin 1)).complex z=‖z 0‖ := by
  rw [euclideanMagnitudeNorm_complex]
  simp [Fin.sum_univ_succ,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem quadrature {M : ℕ} (c : Fin M → ℂ) (frequency : Fin M → ℤ)
    (hfreq : Function.Injective (fun a => (frequency a:ZMod N))) :
    Mt51a.l1 (MixedFourier.polynomial frequency c)≤
      (∑ k : ZMod N,‖MixedFourier.polynomial frequency c (gridStep N*(k.val:ℝ))‖)/(N:ℝ)+
        (gridStep N)^2*(∑ a,‖c a‖*(frequency a:ℝ)^2)/12 := by
  have h := angular_quadrature_bound (N:=N) (euclideanMagnitudeNorm (Fin 1))
    (fun _ : Fin 1 => c) (fun _ : Fin 1 => frequency) (fun _ => hfreq)
  simp only [scalar_norm,SurrogateGrid.polynomial,spectralEnergy,Fin.sum_univ_succ,
    Fin.sum_univ_zero,add_zero] at h
  have he := sqrt_energy_le c frequency
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (sq_nonneg (gridStep N))) (by norm_num : (0:ℝ)≤12)
  exact h.trans (add_le_add le_rfl hh)

theorem quadrature_bound {M : ℕ} (c : Fin M → ℂ) (frequency : Fin M → ℤ)
    (hfreq : Function.Injective (fun a => (frequency a:ZMod N))) {D : ℝ}
    (hD : (∑ a,‖c a‖*(frequency a:ℝ)^2)≤D) :
    Mt51a.l1 (MixedFourier.polynomial frequency c)≤
      (∑ k : ZMod N,‖MixedFourier.polynomial frequency c (gridStep N*(k.val:ℝ))‖)/(N:ℝ)+
        (10/3)*D/(N:ℝ)^2 := by
  have hd0 : 0≤D := (Finset.sum_nonneg (fun a _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans hD
  have hpi : π^2≤10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have herr : (gridStep N)^2*(∑ a,‖c a‖*(frequency a:ℝ)^2)/12≤(10/3)*D/(N:ℝ)^2 := by
    have h0 := mul_le_mul_of_nonneg_left hD (sq_nonneg (gridStep N))
    have h1 := mul_le_mul_of_nonneg_right hpi hd0
    dsimp [gridStep] at h0
    apply (le_div_iff₀ (sq_pos_of_pos hN)).mpr
    have he : (((2*π)/(N:ℝ))^2*D/12)*(N:ℝ)^2=π^2*D/3 := by field_simp; ring
    have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h0 (by norm_num : (0:ℝ)≤12)) (sq_nonneg (N:ℝ))
    rw [he] at h
    dsimp [gridStep]
    nlinarith only [h,h1]
  exact (quadrature c frequency hfreq).trans (add_le_add le_rfl herr)

end
end Erdos513.MixedScalarQuadrature
