/-
First unconditional localization of every capped bilateral curvature model.
The actual Fourier/profile analysis and the full rational positive-row cover
are connected here; no numerical or phase-coverage premise remains.
Section 11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.ArithmeticA1Analytic
import Erdos513.ArithmeticPhase
import Erdos513.CurvatureConjugate
import Erdos513.Certificates.ArithmeticA1

namespace Erdos513.ArithmeticLocalizationA1

open CurvatureProfiles ArithmeticA1 CurvatureConjugate

theorem norm_lt_of_upper_half {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) (j : ℤ)
    (him : 0 ≤ (w j).im) : ‖w j‖ < 17/25 := by
  by_contra hn
  have hlo : (17/25:ℝ) ≤ ‖w j‖ := le_of_not_gt hn
  have henergy := CurvatureProfileFourier.adjacent_energy_le hR hR1 hw hcap j
  have hhi : ‖w j‖ ≤ (481/500:ℝ) := by
    norm_num [cap] at henergy
    nlinarith [sq_nonneg ‖w (j-1)‖, norm_nonneg (w j)]
  obtain ⟨t,ht,hphase⟩ := ArithmeticPhase.exists_modulus_chi_square him
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA1.exists_rows_lower_gt
    ‖w j‖ t ⟨hlo,hhi⟩ ht
  have hx : ‖w j‖ ∈ Set.Icc (0:ℝ) 1 := ⟨norm_nonneg _,by linarith⟩
  have hu : w (j+1-1)=(‖w j‖:ℂ)*(ArithmeticRows.chi t)^2 := by
    simpa using hphase.symm
  have hle := ArithmeticA1Analytic.rowLower_le_cap hR hR1 hw hcap
    (j+1) hx hu rows hr
  exact (not_lt_of_ge hle) hgt

/-- At cap 1.71, every curvature has modulus strictly less than .68. -/
theorem norm_lt {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) (j : ℤ) :
    ‖w j‖ < 17/25 := by
  by_cases him : 0 ≤ (w j).im
  · exact norm_lt_of_upper_half hR hR1 hw hcap j him
  · have him' : 0 ≤ (conjugate w j).im := by
      simp only [conjugate, Complex.conj_im]
      linarith
    have h := norm_lt_of_upper_half hR hR1 (bounded_conjugate hw)
      (profile_cap_conjugate hcap) j him'
    simpa only [norm_conjugate] using h

theorem bounded_by {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) : boundedBy w (17/25) := by
  intro j
  exact (norm_lt hR hR1 hw hcap j).le

end Erdos513.ArithmeticLocalizationA1
