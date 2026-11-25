/- Finite Fourier duality for the two-sided tests at actual double knots.
Sections 5 and 7, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance; the integral conventions and actual Taylor
coefficients are from the attributed Tomar development. -/
import Erdos513.PlateauEntireProjection
import Erdos513.PlateauBoundaryOperations

namespace Erdos513.MixedFourier

open Complex MeasureTheory intervalIntegral PlateauFourier
open scoped Real BigOperators
noncomputable section

def polynomial {m : ℕ} (k : Fin m → ℤ) (a : Fin m → ℂ) (θ : ℝ) : ℂ :=
  ∑ j, a j*Fejer.character (k j) θ

def pairing {m : ℕ} (F : ℝ → ℂ) (k : Fin m → ℤ) (a : Fin m → ℂ) : ℂ :=
  ∑ j, coeff F (k j)*star (a j)

theorem continuous_polynomial {m : ℕ} (k : Fin m → ℤ) (a : Fin m → ℂ) :
    Continuous (polynomial k a) :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (Fejer.continuous_character _))

theorem periodic_polynomial {m : ℕ} (k : Fin m → ℤ) (a : Fin m → ℂ) :
    Function.Periodic (polynomial k a) (2*π) := by
  intro θ
  simp only [polynomial,Fejer.periodic_character _ θ]

theorem star_character (k : ℤ) (θ : ℝ) :
    star (Fejer.character k θ)=Fejer.character (-k) θ := by
  simpa only [zero_sub,Fejer.character_zero,one_mul] using
    (Fejer.character_sub 0 k θ).symm

set_option maxHeartbeats 800000 in
theorem pairing_eq_integral {m : ℕ} {F : ℝ → ℂ} (hF : Continuous F)
    (k : Fin m → ℤ) (a : Fin m → ℂ) :
    pairing F k a=((2*π)⁻¹:ℝ)*∫ θ in (0:ℝ)..2*π, F θ*star (polynomial k a θ) := by
  simp only [pairing,coeff_eq_integral,polynomial,star_sum,star_mul,star_character,
    Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,←intervalIntegral.integral_mul_const]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  · intro j _
    exact (hF.mul ((Fejer.continuous_character (-k j)).mul continuous_const)).intervalIntegrable (μ:=volume) (0:ℝ) (2*π)

theorem norm_pairing_le {m : ℕ} {F : ℝ → ℂ} (hF : Continuous F)
    {C : ℝ} (hcap : ∀ θ, ‖F θ‖≤C) (k : Fin m → ℤ) (a : Fin m → ℂ) :
    ‖pairing F k a‖≤C*Mt51a.l1 (polynomial k a) := by
  rw [pairing_eq_integral hF,norm_mul]
  have hT := continuous_polynomial k a
  have hB : ‖∫ θ in (0:ℝ)..2*π, F θ*star (polynomial k a θ)‖≤
      ∫ θ in (0:ℝ)..2*π, C*‖polynomial k a θ‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    apply intervalIntegral.integral_mono_on (by positivity)
      ((hF.mul hT.star).norm.intervalIntegrable _ _) ((continuous_const.mul hT.norm).intervalIntegrable _ _)
    intro θ _
    change ‖F θ*star (polynomial k a θ)‖≤C*‖polynomial k a θ‖
    rw [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_right (hcap θ) (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hB
  have hπ : ‖(((2*π)⁻¹:ℝ):ℂ)‖=(2*π)⁻¹ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hπ]
  calc
    _ ≤ (2*π)⁻¹*(C*∫ θ in (0:ℝ)..2*π, ‖polynomial k a θ‖) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by unfold Mt51a.l1; ring

theorem re_pairing_le {m : ℕ} {F : ℝ → ℂ} (hF : Continuous F)
    {C : ℝ} (hcap : ∀ θ, ‖F θ‖≤C) (k : Fin m → ℤ) (a : Fin m → ℂ) :
    (pairing F k a).re≤C*Mt51a.l1 (polynomial k a) :=
  (Complex.re_le_norm _).trans (norm_pairing_le hF hcap k a)

def coefficient (f : ℂ → ℂ) (r : ℝ) (n : ℕ) (j : ℤ) : ℂ :=
  Mt51a.cc f r ((n:ℤ)+j)/Mt51a.cc f r (n:ℤ)

def boundary (f : ℂ → ℂ) (r : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  Fejer.character (-(n:ℤ)) θ*PlateauEntireProjection.boundary f r (Mt51a.cc f r (n:ℤ)) θ

theorem continuous_boundary {f : ℂ → ℂ} (hf : Continuous f) (r : ℝ) (n : ℕ) :
    Continuous (boundary f r n) :=
  (Fejer.continuous_character _).mul (PlateauEntireProjection.continuous_boundary hf _ _)

theorem coeff_boundary {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r)
    (n : ℕ) (j : ℤ) : coeff (boundary f r n) j=coefficient f r n j := by
  unfold boundary
  rw [coeff_character_mul,PlateauEntireProjection.coeff_boundary hf hr]
  simp only [coefficient,sub_neg_eq_add,add_comm]

theorem boundary_cap {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0<r)
    {n : ℕ} (hn : Mt51a.IsMax f r n) {C : ℝ}
    (hcap : Mt51a.maxModulus f r≤C*Mt51a.maxTerm f r) (θ : ℝ) :
    ‖boundary f r n θ‖≤C := by
  rw [boundary,norm_mul,Fejer.norm_character,one_mul]
  apply PlateauEntireProjection.norm_boundary_le hf hr.le (Analytic.cc_ne_zero_of_isMax hr hn)
  simpa only [Analytic.norm_cc_eq_maxTerm_of_isMax hr.le hn] using hcap

theorem coefficient_zero {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {n : ℕ}
    (hn : Mt51a.IsMax f r n) : coefficient f r n 0=1 := by
  simp only [coefficient,add_zero]
  exact div_self (Analytic.cc_ne_zero_of_isMax hr hn)

theorem norm_coefficient_le_one {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {n : ℕ}
    (hn : Mt51a.IsMax f r n) (j : ℤ) : ‖coefficient f r n j‖≤1 :=
  Analytic.norm_normalizedCoefficient_le_one hr hn _

theorem norm_coefficient_eq_one {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {n m : ℕ}
    (hn : Mt51a.IsMax f r n) (hm : Mt51a.IsMax f r m) :
    ‖coefficient f r n ((m:ℤ)-(n:ℤ))‖=1 := by
  rw [coefficient,show (n:ℤ)+((m:ℤ)-(n:ℤ))=(m:ℤ) by omega,norm_div,
    Analytic.norm_cc_eq_maxTerm_of_isMax hr.le hn,
    Analytic.norm_cc_eq_maxTerm_of_isMax hr.le hm]
  have hp : 0<Mt51a.maxTerm f r := by
    rw [Mt51a.maxTerm_eq_of_isMax hn]
    exact Mt51a.term_pos hr hn.1
  exact div_self hp.ne'

end
end Erdos513.MixedFourier
