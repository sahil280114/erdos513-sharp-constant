/- Actual attained-maximum localization through Table A11.
Original argument: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticLocalizationA10
import Erdos513.CurvatureMaximum
import Erdos513.Certificates.ArithmeticA11

namespace Erdos513.ArithmeticLocalizationA11
open CurvatureProfiles ArithmeticRows ArithmeticWindow
noncomputable section

private theorem row_le {w : Curvatures} {R : ℚ}
    (hR : 77/250≤R) (hR' : R≤31/100) (hw : boundedBy w (R:ℝ))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,57/250≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) (t : ℝ) (hu : w j=(‖w j‖:ℂ)*(chi t)^2)
    (rows : List Row) (hr : Valid (Certificates.ArithmeticWindowParameters.a11 R) rows) :
    rowLower (Certificates.ArithmeticWindowParameters.a11 R) rows ‖w j‖ t≤cap := by
  apply ArithmeticWindowBridge.rowLower_le_cap
    (Certificates.ArithmeticWindowParameters.a11_geometry R hR hR') hw
    (by simpa [Certificates.ArithmeticWindowParameters.a11] using hlo)
    (by simpa [Certificates.ArithmeticWindowParameters.a11] using hphase) hcap (j+1)
    ⟨norm_nonneg _,hw j⟩ (by simpa using hu) rows hr

theorem at_maximum {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (j : ℤ)
    (hmax : ∀ k,‖w k‖≤‖w j‖) : ‖w j‖<77/250 := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ := ArithmeticLocalizationA10.exists_model hR hR1 hw hcap le_rfl
  have heq : ∀ k,‖v k‖=‖w k‖ := by
    rcases hchoice with rfl|rfl
    · intro k; rfl
    · exact CurvatureConjugate.norm_conjugate w
  have hmaxv : ∀ k,‖v k‖≤‖v j‖ := by simpa only [heq] using hmax
  have hlo : ∀ k,57/250≤‖v k‖ := fun k => (hphase k).1.le
  have ht : ∀ k,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ v k=(‖v k‖:ℂ)*(chi t)^2 := by
    intro k
    obtain ⟨t,ht,hu⟩ := (hphase k).2.2
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,hu⟩
  rw [←heq j]
  by_contra hn
  have hlow : (77/250:ℝ)≤‖v j‖ := le_of_not_gt hn
  obtain ⟨t,htj,hu⟩ := ht j
  by_cases h0 : ‖v j‖≤617/2000
  · have hrect : Certificates.ArithmeticA11Part0Data.root.Contains ‖v j‖ t := by
      simpa [Certificates.ArithmeticA11Part0Data.root,Certificates.ArithmeticA1Checker.Rectangle.Contains]
        using ⟨hlow,h0,htj.1,htj.2⟩
    obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA11.exists_rows_lower_gt_0 ‖v j‖ t hrect
    have hbound : boundedBy v ((617/2000:ℚ):ℝ) := by
      intro k
      norm_num
      exact (hmaxv k).trans h0
    exact (not_lt_of_ge (row_le (by norm_num : (77/250:ℚ)≤617/2000)
      (by norm_num) hbound hcv hlo ht j t hu rows hr)) hgt
  by_cases h1 : ‖v j‖≤309/1000
  · have hrect : Certificates.ArithmeticA11Part1Data.root.Contains ‖v j‖ t := by
      simpa [Certificates.ArithmeticA11Part1Data.root,Certificates.ArithmeticA1Checker.Rectangle.Contains]
        using ⟨(lt_of_not_ge h0).le,h1,htj.1,htj.2⟩
    obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA11.exists_rows_lower_gt_1 ‖v j‖ t hrect
    have hbound : boundedBy v ((309/1000:ℚ):ℝ) := by
      intro k
      norm_num
      exact (hmaxv k).trans h1
    exact (not_lt_of_ge (row_le (by norm_num : (77/250:ℚ)≤309/1000)
      (by norm_num) hbound hcv hlo ht j t hu rows hr)) hgt
  by_cases h2 : ‖v j‖≤619/2000
  · have hrect : Certificates.ArithmeticA11Part2Data.root.Contains ‖v j‖ t := by
      simpa [Certificates.ArithmeticA11Part2Data.root,Certificates.ArithmeticA1Checker.Rectangle.Contains]
        using ⟨(lt_of_not_ge h1).le,h2,htj.1,htj.2⟩
    obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA11.exists_rows_lower_gt_2 ‖v j‖ t hrect
    have hbound : boundedBy v ((619/2000:ℚ):ℝ) := by
      intro k
      norm_num
      exact (hmaxv k).trans h2
    exact (not_lt_of_ge (row_le (by norm_num : (77/250:ℚ)≤619/2000)
      (by norm_num) hbound hcv hlo ht j t hu rows hr)) hgt
  · have hrect : Certificates.ArithmeticA11Part3Data.root.Contains ‖v j‖ t := by
      simpa [Certificates.ArithmeticA11Part3Data.root,Certificates.ArithmeticA1Checker.Rectangle.Contains]
        using ⟨(lt_of_not_ge h2).le,hv j,htj.1,htj.2⟩
    obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA11.exists_rows_lower_gt_3 ‖v j‖ t hrect
    have hbound : boundedBy v ((31/100:ℚ):ℝ) := by simpa using hv
    exact (not_lt_of_ge (row_le (by norm_num : (77/250:ℚ)≤31/100)
      (by norm_num) hbound hcv hlo ht j t hu rows hr)) hgt

/-- The closed orbit limit attains the original supremum. The A10 theorem
localizes this actual model, so the four A11 slabs exclude that supremum. -/
theorem norm_lt {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (j : ℤ) : ‖w j‖<77/250 := by
  obtain ⟨v,_,hv,hcv,hsup,hmax⟩ :=
    CurvatureMaximum.exists_attained_maximum hR.le hR1 hw hcap
  have hlt := at_maximum hR hR1 hv hcv 0 hmax
  have hle : ‖w j‖≤‖v 0‖ := by
    rw [hsup]
    exact le_csSup ⟨R,by rintro _ ⟨k,rfl⟩; exact hw k⟩ ⟨j,rfl⟩
  exact hle.trans_lt hlt

/-- All eleven arithmetic windows hold for the same model or its common
conjugate, with the original profile cap retained. -/
theorem exists_model {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (hC : C≤cap) :
    ∃ v : Curvatures, (v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      boundedBy v (77/250) ∧ (∀ k θ, ‖profile v k θ‖≤C) ∧
      ∀ j : ℤ,57/250<‖v j‖ ∧ ‖v j‖<77/250 ∧
        ∃ t : ℝ,t∈Set.Ioo (633/1000) (87/125) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ := ArithmeticLocalizationA10.exists_model hR hR1 hw hcap hC
  have hc0 : ∀ k θ, ‖profile v k θ‖≤cap := fun k θ => (hcv k θ).trans hC
  have hhi := norm_lt (by norm_num : (0:ℝ)<31/100) (by norm_num) hv hc0
  exact ⟨v,hchoice,(fun j => (hhi j).le),hcv,
    fun j => ⟨(hphase j).1,hhi j,(hphase j).2.2⟩⟩

end
end Erdos513.ArithmeticLocalizationA11
