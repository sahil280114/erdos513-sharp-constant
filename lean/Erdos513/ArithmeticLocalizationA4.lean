/- First positive curvature floor from the actual synchronized model.
Section 11/Table A4, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticA4Analytic
import Erdos513.CurvaturePhaseSynchronization
import Erdos513.Certificates.ArithmeticA4

namespace Erdos513.ArithmeticLocalizationA4
open CurvatureProfiles ArithmeticA4 ArithmeticRows
noncomputable section

theorem norm_gt {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) : 1/10<‖w j‖ := by
  by_contra hn
  have hx : ‖w j‖∈Set.Icc 0 (1/10) := ⟨norm_nonneg _,le_of_not_gt hn⟩
  obtain ⟨t,ht,hu⟩ := hphase j
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA4.exists_rows_lower_gt ‖w j‖ t hx ht
  have hu' : w (j+1-1)=(‖w j‖:ℂ)*(chi t)^2 := by simpa using hu
  have hle := ArithmeticA4Analytic.rowLower_le_cap hw hcap hphase (j+1)
    ⟨norm_nonneg _,hw j⟩ hu' rows hr
  exact (not_lt_of_ge hle) hgt

theorem exists_model {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (hC : C≤cap) :
    ∃ v : Curvatures, (v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      boundedBy v radius ∧ (∀ k θ, ‖profile v k θ‖≤C) ∧
      ∀ j : ℤ, 1/10<‖v j‖ ∧ ∃ t : ℝ,t∈Set.Icc (3/5) 1 ∧
        v j=(‖v j‖:ℂ)*(chi t)^2 := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ :=
    CurvaturePhaseSynchronization.exists_positive_phase_model hR hR1 hw hcap hC
  have ht : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) 1 ∧ v j=(‖v j‖:ℂ)*(chi t)^2 :=
    fun j => (hphase j).2
  have hc0 : ∀ k θ, ‖profile v k θ‖≤cap := fun k θ => (hcv k θ).trans hC
  exact ⟨v,hchoice,hv,hcv,fun j => ⟨norm_gt hv hc0 ht j,ht j⟩⟩

end
end Erdos513.ArithmeticLocalizationA4
