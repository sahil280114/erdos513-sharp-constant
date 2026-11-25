/- Actual bilateral localization through all three Table A8 strips.
Original argument: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticLocalizationA7
import Erdos513.Certificates.ArithmeticA8

namespace Erdos513.ArithmeticLocalizationA8
open CurvatureProfiles ArithmeticRows ArithmeticA6
noncomputable section

theorem phase_gt {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,19/100≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) (19/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) {t : ℝ} (ht : t∈Set.Icc (3/5) (19/25))
    (hu : w j=(‖w j‖:ℂ)*(chi t)^2) : 31/50<t := by
  by_contra hn
  have hrect : Certificates.ArithmeticA8Data.root0.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA8Data.root0,Certificates.ArithmeticA1Checker.Rectangle.Contains,
      radius,ArithmeticA5.radius,ArithmeticA3.radius]
      using (show (19/100:ℝ)≤‖w j‖ ∧ ‖w j‖≤radius ∧ 3/5≤t ∧ t≤31/50 from
        ⟨hlo j,hw j,ht.1,le_of_not_gt hn⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA8.exists_rows_lower_gt_0
    ‖w j‖ t hrect
  have hsmall : ∀ j,3/20≤‖w j‖ := fun j => (by norm_num : (3/20:ℝ)≤19/100).trans (hlo j)
  have hle := ArithmeticA6Analytic.rowLower_le_cap hw hcap hsmall hphase (j+1)
    ⟨norm_nonneg _,hw j⟩ (by simpa using hu) rows hr
  exact (not_lt_of_ge hle) hgt

theorem phase_lt {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,19/100≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) (19/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) {t : ℝ} (ht : t∈Set.Icc (3/5) (19/25))
    (hu : w j=(‖w j‖:ℂ)*(chi t)^2) : t<18/25 := by
  by_contra hn
  have hrect : Certificates.ArithmeticA8Data.root1.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA8Data.root1,Certificates.ArithmeticA1Checker.Rectangle.Contains,
      radius,ArithmeticA5.radius,ArithmeticA3.radius]
      using (show (19/100:ℝ)≤‖w j‖ ∧ ‖w j‖≤radius ∧ 18/25≤t ∧ t≤19/25 from
        ⟨hlo j,hw j,le_of_not_gt hn,ht.2⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA8.exists_rows_lower_gt_1
    ‖w j‖ t hrect
  have hsmall : ∀ j,3/20≤‖w j‖ := fun j => (by norm_num : (3/20:ℝ)≤19/100).trans (hlo j)
  have hle := ArithmeticA6Analytic.rowLower_le_cap hw hcap hsmall hphase (j+1)
    ⟨norm_nonneg _,hw j⟩ (by simpa using hu) rows hr
  exact (not_lt_of_ge hle) hgt

theorem norm_lt {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,19/100≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) (19/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) : ‖w j‖<31/100 := by
  by_contra hn
  obtain ⟨t,ht,hu⟩ := hphase j
  have hrect : Certificates.ArithmeticA8Data.root2.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA8Data.root2,Certificates.ArithmeticA1Checker.Rectangle.Contains,
      radius,ArithmeticA5.radius,ArithmeticA3.radius]
      using (show (31/100:ℝ)≤‖w j‖ ∧ ‖w j‖≤radius ∧ 31/50≤t ∧ t≤18/25 from
        ⟨le_of_not_gt hn,hw j,(phase_gt hw hcap hlo hphase j ht hu).le,
          (phase_lt hw hcap hlo hphase j ht hu).le⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA8.exists_rows_lower_gt_2
    ‖w j‖ t hrect
  have hsmall : ∀ j,3/20≤‖w j‖ := fun j => (by norm_num : (3/20:ℝ)≤19/100).trans (hlo j)
  have hle := ArithmeticA6Analytic.rowLower_le_cap hw hcap hsmall hphase (j+1)
    ⟨norm_nonneg _,hw j⟩ (by simpa using hu) rows hr
  exact (not_lt_of_ge hle) hgt

/-- The same original cap survives all eight localization stages. -/
theorem exists_model {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (hC : C≤cap) :
    ∃ v : Curvatures, (v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      boundedBy v (31/100) ∧ (∀ k θ, ‖profile v k θ‖≤C) ∧
      ∀ j : ℤ,19/100<‖v j‖ ∧ ‖v j‖<31/100 ∧
        ∃ t : ℝ,t∈Set.Ioo (31/50) (18/25) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ := ArithmeticLocalizationA7.exists_model hR hR1 hw hcap hC
  have ht : ∀ j,∃ t : ℝ,t∈Set.Icc (3/5) (19/25) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
    intro j
    obtain ⟨t,ht,hu⟩ := (hphase j).2
    exact ⟨t,⟨ht.1,ht.2.le⟩,hu⟩
  have hlo : ∀ j,19/100≤‖v j‖ := fun j => (hphase j).1.le
  have hc0 : ∀ k θ, ‖profile v k θ‖≤cap := fun k θ => (hcv k θ).trans hC
  have hhi := norm_lt hv hc0 hlo ht
  refine ⟨v,hchoice,(fun j => (hhi j).le),hcv,fun j => ⟨(hphase j).1,hhi j,?_⟩⟩
  obtain ⟨t,htj,hu⟩ := ht j
  exact ⟨t,⟨phase_gt hv hc0 hlo ht j htj hu,phase_lt hv hc0 hlo ht j htj hu⟩,hu⟩

end
end Erdos513.ArithmeticLocalizationA8
