/- Actual bilateral localization through Table A5.
Original mathematical argument: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticA5Analytic
import Erdos513.ArithmeticLocalizationA4
import Erdos513.Certificates.ArithmeticA5

namespace Erdos513.ArithmeticLocalizationA5
open CurvatureProfiles ArithmeticRows ArithmeticA5
noncomputable section

theorem norm_gt {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,1/10≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) : 3/20<‖w j‖ := by
  by_contra hn
  obtain ⟨t,ht,hu⟩ := hphase j
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA5.exists_rows_lower_gt_radial
    ‖w j‖ t ⟨hlo j,le_of_not_gt hn⟩ ht
  have hle := ArithmeticA5Analytic.rowLower_le_cap hw hcap hlo hphase (j+1)
    ⟨norm_nonneg _,hw j⟩ (by simpa using hu) rows hr
  exact (not_lt_of_ge hle) hgt

theorem phase_lt {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,1/10≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) {t : ℝ} (ht : t∈Set.Icc (3/5) 1)
    (hu : w j=(‖w j‖:ℂ)*(chi t)^2) : t<19/25 := by
  by_contra hn
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA5.exists_rows_lower_gt_phase
    ‖w j‖ t ⟨(norm_gt hw hcap hlo hphase j).le,hw j⟩ ⟨le_of_not_gt hn,ht.2⟩
  have hle := ArithmeticA5Analytic.rowLower_le_cap hw hcap hlo hphase (j+1)
    ⟨norm_nonneg _,hw j⟩ (by simpa using hu) rows hr
  exact (not_lt_of_ge hle) hgt

/-- The same model or its one common conjugate has all A5 bounds. Its
original cap C is retained for the final sharp spectral contradiction. -/
theorem exists_model {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (hC : C≤cap) :
    ∃ v : Curvatures, (v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      boundedBy v radius ∧ (∀ k θ, ‖profile v k θ‖≤C) ∧
      ∀ j : ℤ,3/20<‖v j‖ ∧ ∃ t : ℝ,t∈Set.Ico (3/5) (19/25) ∧
        v j=(‖v j‖:ℂ)*(chi t)^2 := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ := ArithmeticLocalizationA4.exists_model hR hR1 hw hcap hC
  have ht : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) 1 ∧ v j=(‖v j‖:ℂ)*(chi t)^2 :=
    fun j => (hphase j).2
  have hlo : ∀ j,1/10≤‖v j‖ := fun j => (hphase j).1.le
  have hc0 : ∀ k θ, ‖profile v k θ‖≤cap := fun k θ => (hcv k θ).trans hC
  refine ⟨v,hchoice,hv,hcv,fun j => ⟨norm_gt hv hc0 hlo ht j,?_⟩⟩
  obtain ⟨t,htj,hu⟩ := ht j
  exact ⟨t,⟨htj.1,phase_lt hv hc0 hlo ht j htj hu⟩,hu⟩

end
end Erdos513.ArithmeticLocalizationA5
