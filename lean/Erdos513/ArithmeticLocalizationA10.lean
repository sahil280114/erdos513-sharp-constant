/- Actual bilateral localization through Table A10.
Original argument: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticLocalizationA9
import Erdos513.ArithmeticWindowBridge
import Erdos513.Certificates.ArithmeticA10

namespace Erdos513.ArithmeticLocalizationA10
open CurvatureProfiles ArithmeticRows ArithmeticWindow
noncomputable section

private theorem row_le {w : Curvatures} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,43/200≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (79/125) (7/10) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) (t : ℝ) (hu : w j=(‖w j‖:ℂ)*(chi t)^2)
    (rows : List Row) (hr : Valid Certificates.ArithmeticWindowParameters.a10 rows) :
    rowLower Certificates.ArithmeticWindowParameters.a10 rows ‖w j‖ t≤cap := by
  apply ArithmeticWindowBridge.rowLower_le_cap
    Certificates.ArithmeticWindowParameters.a10_geometry
    (by simpa [Certificates.ArithmeticWindowParameters.a10] using hw)
    (by simpa [Certificates.ArithmeticWindowParameters.a10] using hlo)
    (by simpa [Certificates.ArithmeticWindowParameters.a10] using hphase) hcap (j+1)
    (by simpa [Certificates.ArithmeticWindowParameters.a10] using
      (show ‖w j‖∈Set.Icc 0 (31/100) from ⟨norm_nonneg _,hw j⟩))
    (by simpa using hu) rows hr

theorem norm_gt {w : Curvatures} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,43/200≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (79/125) (7/10) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) : 57/250<‖w j‖ := by
  by_contra hn
  obtain ⟨t,ht,hu⟩ := hphase j
  have hrect : Certificates.ArithmeticA10Part0Data.root.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA10Part0Data.root,
      Certificates.ArithmeticA1Checker.Rectangle.Contains] using
      (show 43/200≤‖w j‖ ∧ ‖w j‖≤57/250 ∧ 79/125≤t ∧ t≤7/10 from
        ⟨hlo j,le_of_not_gt hn,ht.1,ht.2⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA10.exists_rows_lower_gt_0 ‖w j‖ t hrect
  exact (not_lt_of_ge (row_le hw hcap hlo hphase j t hu rows hr)) hgt

theorem phase_gt {w : Curvatures} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,43/200≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (79/125) (7/10) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) {t : ℝ} (ht : t∈Set.Icc (79/125) (7/10))
    (hu : w j=(‖w j‖:ℂ)*(chi t)^2) : 633/1000<t := by
  by_contra hn
  have hrect : Certificates.ArithmeticA10Part1Data.root.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA10Part1Data.root,
      Certificates.ArithmeticA1Checker.Rectangle.Contains] using
      (show 57/250≤‖w j‖ ∧ ‖w j‖≤31/100 ∧ 79/125≤t ∧ t≤633/1000 from
        ⟨(norm_gt hw hcap hlo hphase j).le,hw j,ht.1,le_of_not_gt hn⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA10.exists_rows_lower_gt_1 ‖w j‖ t hrect
  exact (not_lt_of_ge (row_le hw hcap hlo hphase j t hu rows hr)) hgt

theorem phase_lt {w : Curvatures} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,43/200≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (79/125) (7/10) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) {t : ℝ} (ht : t∈Set.Icc (79/125) (7/10))
    (hu : w j=(‖w j‖:ℂ)*(chi t)^2) : t<87/125 := by
  by_contra hn
  have hrect : Certificates.ArithmeticA10Part2Data.root.Contains ‖w j‖ t := by
    simpa [Certificates.ArithmeticA10Part2Data.root,
      Certificates.ArithmeticA1Checker.Rectangle.Contains] using
      (show 57/250≤‖w j‖ ∧ ‖w j‖≤31/100 ∧ 87/125≤t ∧ t≤7/10 from
        ⟨(norm_gt hw hcap hlo hphase j).le,hw j,le_of_not_gt hn,ht.2⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA10.exists_rows_lower_gt_2 ‖w j‖ t hrect
  exact (not_lt_of_ge (row_le hw hcap hlo hphase j t hu rows hr)) hgt

/-- The original cap and the choice of a single common conjugation are preserved. -/
theorem exists_model {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (hC : C≤cap) :
    ∃ v : Curvatures, (v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      boundedBy v (31/100) ∧ (∀ k θ, ‖profile v k θ‖≤C) ∧
      ∀ j : ℤ,57/250<‖v j‖ ∧ ‖v j‖<31/100 ∧
        ∃ t : ℝ,t∈Set.Ioo (633/1000) (87/125) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ := ArithmeticLocalizationA9.exists_model hR hR1 hw hcap hC
  have ht : ∀ j,∃ t : ℝ,t∈Set.Icc (79/125) (7/10) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
    intro j
    obtain ⟨t,ht,hu⟩ := (hphase j).2.2
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,hu⟩
  have hlo : ∀ j,43/200≤‖v j‖ := fun j => (hphase j).1.le
  have hc0 : ∀ k θ, ‖profile v k θ‖≤cap := fun k θ => (hcv k θ).trans hC
  refine ⟨v,hchoice,hv,hcv,fun j => ⟨norm_gt hv hc0 hlo ht j,(hphase j).2.1,?_⟩⟩
  obtain ⟨t,htj,hu⟩ := ht j
  exact ⟨t,⟨phase_gt hv hc0 hlo ht j htj hu,phase_lt hv hc0 hlo ht j htj hu⟩,hu⟩

end
end Erdos513.ArithmeticLocalizationA10
