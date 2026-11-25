/-
Connecting directed angular certificates to the actual coefficient-space
functional used by the S/D parameter-box margin. Negative Laurent offsets
are harmless independent phases and are explicitly handled below.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsProductInterpolation

namespace Erdos513.SurrogateCoefficientMean

open Set MeasureTheory Complex SurrogateNorms SurrogateGrid SurrogateParameter
open scoped BigOperators Real

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {M J : ℕ} [NeZero J]

theorem finite_frequency_injective (hM : M<J) :
    Function.Injective (fun n : Fin M => ((n:ℤ):ZMod J)) := by
  refine injective_mod_of_span (fun n : Fin M => (n:ℤ)) ?_ 0 M ?_ ?_
  · intro a b h
    apply Fin.ext
    change (a.val:ℤ)=(b.val:ℤ) at h
    exact_mod_cast h
  · intro n
    constructor
    · exact_mod_cast Nat.zero_le n.val
    · exact_mod_cast n.isLt.le
  · simpa only [sub_zero] using (show (M:ℤ)<(J:ℤ) by exact_mod_cast hM)

theorem evaluate_eq_polynomial (p : Coefficients ι M) (θ : ℝ) :
    evaluate p θ=polynomial (fun i n => p (i,n)) (fun _ n => (n:ℤ)) θ := rfl

/-- The actual angular value is unchanged by independently shifting each
component's Laurent index origin. -/
theorem value_eq_laurent_mean (F : MagnitudeNorm ι) (p : Coefficients ι M) (shift : ι → ℤ) :
    value F p=(2*π)⁻¹*(∫ θ : ℝ in 0..2*π,
      F.complex (polynomial (fun i n => p (i,n)) (fun i n => (n:ℤ)-shift i) θ)) := by
  unfold value
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [evaluate_eq_polynomial]
  exact (complex_polynomial_shift F (fun i n => p (i,n)) (fun _ n => (n:ℤ)) shift θ).symm

/-- Exact directed certificate for the genuine coefficient angular mean.
The samples may be rounded, with explicitly certified Euclidean errors. -/
theorem directed_value_bound (F : MagnitudeNorm ι) (p : Coefficients ι M)
    (hM : M<J) (shift : ι → ℤ)
    (rounded : ZMod J → ι → ℂ) (U e : ZMod J → ℝ)
    (hU : ∀ k, F.complex (rounded k) ≤ U k)
    (he : ∀ k, euclidean (evaluate p (gridStep J*(k.val:ℝ))-rounded k) ≤ e k)
    {D : ℝ} (hD : 0 ≤ D)
    (henergy : (∑ i, ∑ n, ‖p (i,n)‖^2*((n:ℝ)-(shift i:ℝ))^4) ≤ D^2) :
    value F p ≤ (∑ k : ZMod J, (U k+e k))/(J:ℝ)+((44/7:ℝ)/(J:ℝ))^2*D/12 := by
  apply directed_angular_quadrature_bound F (fun i n => p (i,n)) (fun _ n => (n:ℤ)) shift
    (fun _ => finite_frequency_injective hM) rounded U e hU he hD
  simpa only [Int.cast_natCast,Fin.coe_cast] using henergy

/-- A rational or real directed upper bound at each knot and a lower bound
on the transported numerator certify the actual corner margin. -/
theorem directed_margin_lower (F : MagnitudeNorm ι) (P : κ → Coefficients ι M)
    {N lower C : ℝ} (hC : 0 ≤ C) (hN : lower ≤ N)
    (upper : κ → ℝ) (hupper : ∀ k, value F (P k) ≤ upper k) :
    lower-C*∑ k, upper k ≤ coefficientMargin F C N P := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hupper k)
  have hm := mul_le_mul_of_nonneg_left h hC
  unfold coefficientMargin
  linarith

end
end Erdos513.SurrogateCoefficientMean
