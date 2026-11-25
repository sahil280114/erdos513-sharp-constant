/- Actual Fourier inversion for the continuous periodic scalar profiles
used in Section 6 of Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.PlateauFourier

namespace Erdos513.PlateauFourierExpansion

open Complex PlateauFourier
open scoped Real
noncomputable section

local instance : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩

theorem fourier_eq_character (k : ℤ) (θ : ℝ) :
    fourier k (θ:AddCircle (2*π))=Fejer.character k θ := by
  rw [fourier_coe_apply]
  unfold Fejer.character
  congr 1
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem coeff_lift {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) (k : ℤ) :
    fourierCoeff hp.lift k=coeff F k := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,coeff_eq_integral]
  simp only [one_div,Complex.real_smul,zero_add,Function.Periodic.lift_coe,smul_eq_mul,
    fourier_eq_character]

theorem hasSum_fourier {F : ℝ → ℂ} (hF : Continuous F)
    (hp : Function.Periodic F (2*π)) (hs : Summable (coeff F)) (θ : ℝ) :
    HasSum (fun k : ℤ => coeff F k*Fejer.character k θ) (F θ) := by
  let G : C(AddCircle (2*π),ℂ) := ⟨hp.lift,continuous_coinduced_dom.mpr hF⟩
  have hc : fourierCoeff (G: AddCircle (2*π) → ℂ)=coeff F := funext (coeff_lift hp)
  have h := has_pointwise_sum_fourier_series_of_summable (f:=G) (hc ▸ hs)
    (θ:AddCircle (2*π))
  simpa only [G,ContinuousMap.coe_mk,Function.Periodic.lift_coe,coeff_lift hp,smul_eq_mul,
    fourier_eq_character] using h

/-- The analytic Fourier series converges to the actual boundary function
when its nonnegative coefficients are summable and its negative ones vanish. -/
theorem hasSum_nonnegative_fourier {F : ℝ → ℂ} (hF : Continuous F)
    (hp : Function.Periodic F (2*π))
    (hn : ∀ k : ℤ, k<0 → coeff F k=0)
    (hs : Summable (fun k : ℕ => coeff F (k:ℤ))) (θ : ℝ) :
    HasSum (fun k : ℕ => coeff F (k:ℤ)*Fejer.character (k:ℤ) θ) (F θ) := by
  have hz (k : ℕ) : coeff F (-((k:ℤ)+1))=0 := hn _ (by omega)
  have hall : Summable (coeff F) := Summable.of_nat_of_neg_add_one hs (by
    simpa only [hz] using (summable_zero : Summable (fun _ : ℕ => (0:ℂ))))
  have h := (hasSum_fourier hF hp hall θ).nat_add_neg_add_one
  simpa only [hz,zero_mul,add_zero] using h

end
end Erdos513.PlateauFourierExpansion
