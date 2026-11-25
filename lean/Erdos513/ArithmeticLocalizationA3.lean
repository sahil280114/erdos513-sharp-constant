/- Union-of-sectors localization for every actual capped bilateral profile.
Section 11/Table A3, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticA3Analytic
import Erdos513.ArithmeticLocalizationA2
import Erdos513.Certificates.ArithmeticA3

namespace Erdos513.ArithmeticLocalizationA3
open CurvatureProfiles CurvatureConjugate ArithmeticRows ArithmeticA3
noncomputable section

theorem phase_gt {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k y, ‖profile w k y‖≤cap) (j : ℤ) {t : ℝ}
    (ht : t∈Set.Icc 0 1) (hu : w j=(‖w j‖:ℂ)*(chi t)^2) : 3/5<t := by
  by_contra hn
  have ht' : t∈Set.Icc 0 (3/5) := ⟨ht.1,le_of_not_gt hn⟩
  obtain ⟨rows,hr,hgt⟩ := Certificates.ArithmeticA3.exists_rows_lower_gt
    ‖w j‖ t ⟨norm_nonneg _,hw j⟩ ht'
  have hu' : w (j+1-1)=(‖w j‖:ℂ)*(chi t)^2 := by simpa using hu
  have hle := ArithmeticA3Analytic.rowLower_le_cap hw hcap (j+1)
    ⟨norm_nonneg _,hw j⟩ hu' rows hr
  exact (not_lt_of_ge hle) hgt

theorem chi_square_re_le {t : ℝ} (ht : t∈Set.Icc (3/5) 1) :
    ((chi t)^2).re≤-(161/289:ℝ) := by
  have hd : 0<1+t^2 := by positivity
  have he : ((chi t)^2).re=(t^4-6*t^2+1)/(1+t^2)^2 := by
    simp only [pow_two,Complex.mul_re]
    dsimp [chi]
    field_simp
    ring
  rw [he]
  apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
  have h0 : (9/25:ℝ)≤t^2 := by nlinarith [ht.1]
  have h1 : t^2≤1 := by nlinarith [ht.1,ht.2]
  have hh := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr h0) (show t^2-(25/9:ℝ)≤0 by linarith)
  nlinarith

theorem exists_phase_of_upper_half {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k y, ‖profile w k y‖≤cap) (j : ℤ) (him : 0≤(w j).im) :
    ∃ t : ℝ, t∈Set.Icc (3/5) 1 ∧ w j=(‖w j‖:ℂ)*(chi t)^2 := by
  obtain ⟨t,ht,hu⟩ := ArithmeticPhase.exists_modulus_chi_square him
  exact ⟨t,⟨(phase_gt hw hcap j ht hu.symm).le,ht.2⟩,hu.symm⟩

theorem re_le_of_upper_half {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k y, ‖profile w k y‖≤cap) (j : ℤ) (him : 0≤(w j).im) :
    (w j).re≤-(161/289:ℝ)*‖w j‖ := by
  obtain ⟨t,ht,hu⟩ := exists_phase_of_upper_half hw hcap j him
  have h := mul_le_mul_of_nonneg_left (chi_square_re_le ht) (norm_nonneg (w j))
  have he : (w j).re=‖w j‖*((chi t)^2).re := by
    conv_lhs => rw [hu]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [he]
  nlinarith

/-- Every curvature is in one of the two conjugate left-hand sectors. -/
theorem re_le {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k y, ‖profile w k y‖≤cap) (j : ℤ) :
    (w j).re≤-(161/289:ℝ)*‖w j‖ := by
  by_cases him : 0≤(w j).im
  · exact re_le_of_upper_half hw hcap j him
  · have him' : 0≤(conjugate w j).im := by
      simp only [conjugate,Complex.conj_im]
      linarith
    have h := re_le_of_upper_half (bounded_conjugate hw)
      (profile_cap_conjugate hcap) j him'
    simpa [conjugate] using h

theorem re_le_of_cap {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖≤cap) (j : ℤ) :
    (w j).re≤-(161/289:ℝ)*‖w j‖ :=
  re_le (ArithmeticLocalizationA2.bounded_by hR hR1 hw hcap) hcap j

end
end Erdos513.ArithmeticLocalizationA3
