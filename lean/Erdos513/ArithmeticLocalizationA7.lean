/- Actual bilateral localization through Table A7. The entire floor strip
is covered directly by refined rectangles, without a slope approximation.
Original argument: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticLocalizationA6
import Erdos513.Certificates.ArithmeticA7

namespace Erdos513.ArithmeticLocalizationA7
open CurvatureProfiles ArithmeticRows ArithmeticA6
noncomputable section

theorem norm_gt {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,17/100≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) (19/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) : 19/100<‖w j‖ := by
  by_contra hn
  obtain ⟨t,ht,hu⟩ := hphase j
  have hrect : Certificates.ArithmeticA7Data.root0.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA7Data.root0,Certificates.ArithmeticA1Checker.Rectangle.Contains]
      using (show (17/100:ℝ)≤‖w j‖ ∧ ‖w j‖≤19/100 ∧ 3/5≤t ∧ t≤19/25 from
        ⟨hlo j,le_of_not_gt hn,ht.1,ht.2⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA7.exists_rows_lower_gt_0
    ‖w j‖ t hrect
  have hsmall : ∀ j,3/20≤‖w j‖ := fun j => (by norm_num : (3/20:ℝ)≤17/100).trans (hlo j)
  have hle := ArithmeticA6Analytic.rowLower_le_cap hw hcap hsmall hphase (j+1)
    ⟨norm_nonneg _,hw j⟩ (by simpa using hu) rows hr
  exact (not_lt_of_ge hle) hgt

theorem exists_model {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (hC : C≤cap) :
    ∃ v : Curvatures, (v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      boundedBy v radius ∧ (∀ k θ, ‖profile v k θ‖≤C) ∧
      ∀ j : ℤ,19/100<‖v j‖ ∧ ∃ t : ℝ,t∈Set.Ico (3/5) (19/25) ∧
        v j=(‖v j‖:ℂ)*(chi t)^2 := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ := ArithmeticLocalizationA6.exists_model hR hR1 hw hcap hC
  have ht : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) (19/25) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
    intro j
    obtain ⟨t,ht,hu⟩ := (hphase j).2
    exact ⟨t,⟨ht.1,ht.2.le⟩,hu⟩
  have hlo : ∀ j,17/100≤‖v j‖ := fun j => (hphase j).1.le
  have hc0 : ∀ k θ, ‖profile v k θ‖≤cap := fun k θ => (hcv k θ).trans hC
  exact ⟨v,hchoice,hv,hcv,fun j => ⟨norm_gt hv hc0 hlo ht j,(hphase j).2⟩⟩

end
end Erdos513.ArithmeticLocalizationA7
