/- Actual bilateral localization through Table A9.
Original argument: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticLocalizationA8
import Erdos513.ArithmeticWindowBridge
import Erdos513.Certificates.ArithmeticA9

namespace Erdos513.ArithmeticLocalizationA9
open CurvatureProfiles ArithmeticRows ArithmeticWindow
noncomputable section

private theorem row_le {w : Curvatures} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,19/100≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (31/50) (18/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) (t : ℝ) (hu : w j=(‖w j‖:ℂ)*(chi t)^2)
    (rows : List Row) (hr : Valid Certificates.ArithmeticWindowParameters.a9 rows) :
    rowLower Certificates.ArithmeticWindowParameters.a9 rows ‖w j‖ t≤cap := by
  apply ArithmeticWindowBridge.rowLower_le_cap
    Certificates.ArithmeticWindowParameters.a9_geometry
    (by simpa [Certificates.ArithmeticWindowParameters.a9] using hw)
    (by simpa [Certificates.ArithmeticWindowParameters.a9] using hlo)
    (by simpa [Certificates.ArithmeticWindowParameters.a9] using hphase) hcap (j+1)
    (by simpa [Certificates.ArithmeticWindowParameters.a9] using
      (show ‖w j‖∈Set.Icc 0 (31/100) from ⟨norm_nonneg _,hw j⟩))
    (by simpa using hu) rows hr

theorem norm_gt {w : Curvatures} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,19/100≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (31/50) (18/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) : 43/200<‖w j‖ := by
  by_contra hn
  obtain ⟨t,ht,hu⟩ := hphase j
  have hrect : Certificates.ArithmeticA9Part0Data.root.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA9Part0Data.root,
      Certificates.ArithmeticA1Checker.Rectangle.Contains] using
      (show 19/100≤‖w j‖ ∧ ‖w j‖≤43/200 ∧ 31/50≤t ∧ t≤18/25 from
        ⟨hlo j,le_of_not_gt hn,ht.1,ht.2⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA9.exists_rows_lower_gt_0 ‖w j‖ t hrect
  exact (not_lt_of_ge (row_le hw hcap hlo hphase j t hu rows hr)) hgt

theorem phase_gt {w : Curvatures} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,19/100≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (31/50) (18/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) {t : ℝ} (ht : t∈Set.Icc (31/50) (18/25))
    (hu : w j=(‖w j‖:ℂ)*(chi t)^2) : 79/125<t := by
  by_contra hn
  have hrect : Certificates.ArithmeticA9Part1Data.root.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA9Part1Data.root,
      Certificates.ArithmeticA1Checker.Rectangle.Contains] using
      (show 43/200≤‖w j‖ ∧ ‖w j‖≤31/100 ∧ 31/50≤t ∧ t≤79/125 from
        ⟨(norm_gt hw hcap hlo hphase j).le,hw j,ht.1,le_of_not_gt hn⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA9.exists_rows_lower_gt_1 ‖w j‖ t hrect
  exact (not_lt_of_ge (row_le hw hcap hlo hphase j t hu rows hr)) hgt

theorem phase_lt {w : Curvatures} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,19/100≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (31/50) (18/25) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) {t : ℝ} (ht : t∈Set.Icc (31/50) (18/25))
    (hu : w j=(‖w j‖:ℂ)*(chi t)^2) : t<7/10 := by
  by_contra hn
  have hrect : Certificates.ArithmeticA9Part2Data.root.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA9Part2Data.root,
      Certificates.ArithmeticA1Checker.Rectangle.Contains] using
      (show 43/200≤‖w j‖ ∧ ‖w j‖≤31/100 ∧ 7/10≤t ∧ t≤18/25 from
        ⟨(norm_gt hw hcap hlo hphase j).le,hw j,le_of_not_gt hn,ht.2⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA9.exists_rows_lower_gt_2 ‖w j‖ t hrect
  exact (not_lt_of_ge (row_le hw hcap hlo hphase j t hu rows hr)) hgt

/-- The original cap and the choice of a single common conjugation are preserved. -/
theorem exists_model {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (hC : C≤cap) :
    ∃ v : Curvatures, (v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      boundedBy v (31/100) ∧ (∀ k θ, ‖profile v k θ‖≤C) ∧
      ∀ j : ℤ,43/200<‖v j‖ ∧ ‖v j‖<31/100 ∧
        ∃ t : ℝ,t∈Set.Ioo (79/125) (7/10) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ := ArithmeticLocalizationA8.exists_model hR hR1 hw hcap hC
  have ht : ∀ j,∃ t : ℝ,t∈Set.Icc (31/50) (18/25) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
    intro j
    obtain ⟨t,ht,hu⟩ := (hphase j).2.2
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,hu⟩
  have hlo : ∀ j,19/100≤‖v j‖ := fun j => (hphase j).1.le
  have hc0 : ∀ k θ, ‖profile v k θ‖≤cap := fun k θ => (hcv k θ).trans hC
  refine ⟨v,hchoice,hv,hcv,fun j => ⟨norm_gt hv hc0 hlo ht j,(hphase j).2.1,?_⟩⟩
  obtain ⟨t,htj,hu⟩ := ht j
  exact ⟨t,⟨phase_gt hv hc0 hlo ht j htj hu,phase_lt hv hc0 hlo ht j htj hu⟩,hu⟩

end
end Erdos513.ArithmeticLocalizationA9
