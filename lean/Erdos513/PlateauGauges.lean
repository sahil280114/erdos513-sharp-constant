/- Simultaneous unit phase gauges and real coefficient averaging for the
Section 6 plateau profiles. Source: Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.PlateauBoundaryOperations

namespace Erdos513.PlateauGauges

open Complex PlateauFourier PlateauBoundaryOperations
open scoped Real
noncomputable section

theorem exists_character_angle {z : ℂ} (hz : ‖z‖=1) :
    ∃ β : ℝ, Fejer.character 1 β=z := by
  refine ⟨z.arg,?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  simpa [hz,Fejer.character] using h

/-- One rotation and two independent unit component phases fix all three
displayed ties simultaneously. They can then be used at both radii. -/
theorem simultaneous_gauges {A B D : ℂ} (hA : ‖A‖=1) (hB : ‖B‖=1) (hD : ‖D‖=1) :
    ∃ α δ : ℂ, ∃ β : ℝ, ‖α‖=1 ∧ ‖δ‖=1 ∧ α*A=1 ∧
      α*(Fejer.character 1 β*B)=1 ∧ δ*(Fejer.character 1 β*D)=1 := by
  have hA0 : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; norm_num)
  have hB0 : B ≠ 0 := norm_ne_zero_iff.mp (by rw [hB]; norm_num)
  have hD0 : D ≠ 0 := norm_ne_zero_iff.mp (by rw [hD]; norm_num)
  have hAB : ‖A/B‖=1 := by simp [norm_div,hA,hB]
  obtain ⟨β,hβ⟩ := exists_character_angle hAB
  refine ⟨A⁻¹,(Fejer.character 1 β*D)⁻¹,β,?_,?_,?_,?_,?_⟩
  · simp [norm_inv,hA]
  · simp [norm_inv,norm_mul,hD]
  · exact inv_mul_cancel₀ hA0
  · rw [hβ]
    field_simp
  · apply inv_mul_cancel₀
    apply mul_ne_zero _ hD0
    exact norm_ne_zero_iff.mp (by simp)

def prepared (F : ℝ → ℂ) (z : ℂ) (β : ℝ) : ℝ → ℂ := realify (gauge F z β)

theorem continuous_prepared {F : ℝ → ℂ} (hF : Continuous F) (z : ℂ) (β : ℝ) :
    Continuous (prepared F z β) := continuous_realify (continuous_gauge hF z β)

theorem periodic_prepared {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) (z : ℂ) (β : ℝ) :
    Function.Periodic (prepared F z β) (2*π) := periodic_realify (periodic_gauge hp z β)

theorem coeff_prepared {F : ℝ → ℂ} (hF : Continuous F)
    (hp : Function.Periodic F (2*π)) (z : ℂ) (β : ℝ) (k : ℤ) :
    coeff (prepared F z β) k=((z*(Fejer.character k β*coeff F k)).re:ℂ) := by
  rw [prepared,coeff_realify (continuous_gauge hF z β) (periodic_gauge hp z β),coeff_gauge hp]

theorem coeff_prepared_eq_real {F : ℝ → ℂ} (hF : Continuous F)
    (hp : Function.Periodic F (2*π)) (z : ℂ) (β : ℝ) (k : ℤ) {a : ℝ}
    (ha : z*(Fejer.character k β*coeff F k)=(a:ℂ)) :
    coeff (prepared F z β) k=(a:ℂ) := by
  rw [coeff_prepared hF hp,ha,Complex.ofReal_re]

theorem norm_coeff_prepared_le {F : ℝ → ℂ} (hF : Continuous F)
    (hp : Function.Periodic F (2*π)) {z : ℂ} (hz : ‖z‖=1) (β : ℝ) (k : ℤ) :
    ‖coeff (prepared F z β) k‖ ≤ ‖coeff F k‖ := by
  rw [coeff_prepared hF hp]
  calc
    _ = |(z*(Fejer.character k β*coeff F k)).re| := by rw [Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ‖z*(Fejer.character k β*coeff F k)‖ := Complex.abs_re_le_norm _
    _ = _ := by simp [norm_mul,hz]

/-- Real averaging commutes with every real radial transport factor. -/
theorem coeff_prepared_transport {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (hpF : Function.Periodic F (2*π)) (hpG : Function.Periodic G (2*π))
    (z : ℂ) (β : ℝ) (k : ℤ) (ρ : ℝ) (ht : coeff G k=(ρ:ℂ)*coeff F k) :
    coeff (prepared G z β) k=(ρ:ℂ)*coeff (prepared F z β) k := by
  rw [coeff_prepared hG hpG,coeff_prepared hF hpF,ht]
  have he : z*(Fejer.character k β*((ρ:ℂ)*coeff F k))=
      (ρ:ℂ)*(z*(Fejer.character k β*coeff F k)) := by ring
  rw [he]
  simp

theorem prepared_two_cap {F G : ℝ → ℂ} {C : ℝ}
    (hcap : ∀ θ, ‖F θ‖^2+‖G θ‖^2 ≤ C^2)
    {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (β θ : ℝ) :
    ‖prepared F z β θ‖^2+‖prepared G w β θ‖^2 ≤ C^2 :=
  realify_two_cap (fun θ => gauge_two_cap hcap hz hw β θ) θ

end
end Erdos513.PlateauGauges
