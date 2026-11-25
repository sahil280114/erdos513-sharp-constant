/-
Second unconditional localization of capped bilateral curvature profiles.
The supremum is attained in the shift orbit closure before applying the
two-circle rational cover. Section 11, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.ArithmeticA2Analytic
import Erdos513.ArithmeticLocalizationA1
import Erdos513.CurvatureMaximum
import Erdos513.Certificates.ArithmeticA2

namespace Erdos513.ArithmeticLocalizationA2

open CurvatureProfiles CurvatureConjugate ArithmeticA2

theorem at_maximum_upper_half {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) (j : ℤ)
    (hmax : ∀ k, ‖w k‖≤‖w j‖) (him : 0≤(w j).im) :
    ‖w j‖<8/25 := by
  have hc1 : ∀ k y, ‖profile w k y‖≤ArithmeticA1.cap := by
    intro k y
    exact (hcap k y).trans (by norm_num [cap,ArithmeticA1.cap])
  have hhi := ArithmeticLocalizationA1.norm_lt hR hR1 hw hc1 j
  by_contra hn
  have hlo : (8/25:ℝ)≤‖w j‖ := le_of_not_gt hn
  have hx : 0<‖w j‖ := by linarith
  obtain ⟨t,ht,hphase⟩ := ArithmeticPhase.exists_modulus_chi_square him
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA2.exists_rows_lower_gt
    ‖w j‖ t ⟨hlo,hhi.le⟩ ht
  have hu : w (j+1-1)=(‖w j‖:ℂ)*(ArithmeticRows.chi t)^2 := by
    simpa using hphase.symm
  have hle := ArithmeticA2Analytic.rowLower_le_cap hx hhi.le hmax hcap (j+1) hu rows hr
  exact (not_lt_of_ge hle) hgt

theorem at_maximum {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) (j : ℤ)
    (hmax : ∀ k, ‖w k‖≤‖w j‖) : ‖w j‖<8/25 := by
  by_cases him : 0≤(w j).im
  · exact at_maximum_upper_half hR hR1 hw hcap j hmax him
  · have hmax' : ∀ k, ‖conjugate w k‖≤‖conjugate w j‖ := by
      intro k
      simpa only [norm_conjugate] using hmax k
    have him' : 0≤(conjugate w j).im := by
      simp only [conjugate,Complex.conj_im]
      linarith
    have h := at_maximum_upper_half hR hR1 (bounded_conjugate hw)
      (profile_cap_conjugate hcap) j hmax' him'
    simpa only [norm_conjugate] using h

/-- At cap C0=1.70918, every curvature modulus is strictly below .32. -/
theorem norm_lt {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) (j : ℤ) : ‖w j‖<8/25 := by
  obtain ⟨v,hclosure,hv,hcapv,hsup,hmax⟩ :=
    CurvatureMaximum.exists_attained_maximum hR.le hR1 hw hcap
  have hlt := at_maximum hR hR1 hv hcapv 0 hmax
  have hle : ‖w j‖≤‖v 0‖ := by
    rw [hsup]
    exact le_csSup ⟨R,by rintro _ ⟨k,rfl⟩; exact hw k⟩ ⟨j,rfl⟩
  exact hle.trans_lt hlt

theorem bounded_by {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) : boundedBy w (8/25) := by
  intro j
  exact (norm_lt hR hR1 hw hcap j).le

end Erdos513.ArithmeticLocalizationA2
