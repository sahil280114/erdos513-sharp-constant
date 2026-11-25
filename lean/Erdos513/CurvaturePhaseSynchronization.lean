/- Actual phase synchronization from the capped profiles at ±pi/6.
Section 11, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.CurvatureTwoAngles
import Erdos513.ArithmeticLocalizationA3

namespace Erdos513.CurvaturePhaseSynchronization
open CurvatureProfiles CurvatureTwoAngles CurvaturePhaseSyncAlgebra
noncomputable section

theorem positive_two (w : Curvatures) (k : ℤ) :
    positiveProduct w k 2=(w k)^2*w (k+1) := by
  norm_num [positiveProduct,Finset.prod_range_succ]

theorem negative_two (w : Curvatures) (k : ℤ) :
    negativeProduct w k 2=(w (k-1))^2*w (k-2) := by
  norm_num [negativeProduct,Finset.prod_range_succ,show k-1-1=k-2 by ring]

theorem even_lower {w : Curvatures} (hw : boundedBy w radius)
    (hs : ∀ j, (w j).re≤-cosine*‖w j‖) (k : ℤ) :
    Real.sqrt 3*(1-radius/(2*cosine)*
      (|(w (k-1)).im|^2+|(w k).im|^2)-evenError)≤(evenPart w k).re := by
  have hR : 0≤radius := by norm_num [radius]
  have hR1 : radius<1 := by norm_num [radius]
  have hc : 0<cosine := by norm_num [cosine]
  have hp2 := re_square_mul_le (u := w k) hc (hw (k+1)) (hs (k+1))
  have hm2 := re_square_mul_le (u := w (k-1)) hc (hw (k-2)) (hs (k-2))
  rw [← positive_two w k] at hp2
  rw [← negative_two w k] at hm2
  have hp3 : (positiveProduct w k 3).re≤radius^6 := by
    have hh := norm_positiveProduct_le hR hw k 3
    norm_num [Theta.triangular_eq] at hh
    exact (Complex.re_le_norm _).trans hh
  have hm3 : (negativeProduct w k 3).re≤radius^6 := by
    have hh := norm_negativeProduct_le hR hw k 3
    norm_num [Theta.triangular_eq] at hh
    exact (Complex.re_le_norm _).trans hh
  have hsum : (positiveProduct w k 2).re+(negativeProduct w k 2).re+
      (positiveProduct w k 3).re+(negativeProduct w k 3).re≤
      radius/cosine*((w (k-1)).im^2+(w k).im^2)+2*radius^6 := by linarith
  have hroot : 1≤Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num),Real.sqrt_nonneg (3:ℝ)]
  have hscaled := mul_le_mul_of_nonneg_left hsum (show 0≤Real.sqrt 3/2 by positivity)
  have he : (evenTruncation w k 5).re=Real.sqrt 3-(Real.sqrt 3/2)*
      ((positiveProduct w k 2).re+(negativeProduct w k 2).re+
        (positiveProduct w k 3).re+(negativeProduct w k 3).re) := by
    rw [evenTruncation_five]
    simp [Complex.mul_re]
  have ht := norm_even_error hR hR1 hw k 5
  have habs := (abs_le.mp ((Complex.abs_re_le_norm
    (evenPart w k-evenTruncation w k 5)).trans ht)).1
  simp only [Complex.sub_re] at habs
  have htpos := tailBound_nonneg hR hR1 5
  have htt : tailBound radius 5=2*radius^15/(1-radius^6) := by
    norm_num [tailBound,Theta.triangular_eq]
  have htail := mul_le_mul_of_nonneg_right hroot htpos
  rw [htt] at habs htail
  rw [he] at habs
  simp only [sq_abs]
  unfold evenError
  have hid : radius/(2*cosine)=radius/cosine/2 := by ring
  rw [hid]
  nlinarith

theorem odd_error {w : Curvatures} (hw : boundedBy w radius) (k : ℤ) :
    ‖oddPart w k-Complex.I*(w k-w (k-1))‖≤oddError := by
  have hR : 0≤radius := by norm_num [radius]
  have hR1 : radius<1 := by norm_num [radius]
  have hp2 := norm_positiveProduct_le hR hw k 2
  have hm2 := norm_negativeProduct_le hR hw k 2
  have hp3 := norm_positiveProduct_le hR hw k 3
  have hm3 := norm_negativeProduct_le hR hw k 3
  norm_num [Theta.triangular_eq] at hp2 hm2 hp3 hm3
  have ht := norm_odd_error hR hR1 hw k 4
  have htrunc : ‖oddTruncation w k 4-Complex.I*(w k-w (k-1))‖≤radius^3+radius^6 := by
    rw [oddTruncation_four]
    have he : Complex.I*(w k-w (k-1))+
        (Complex.I/2)*(positiveProduct w k 2-negativeProduct w k 2)-
        (Complex.I/2)*(positiveProduct w k 3-negativeProduct w k 3)-
        Complex.I*(w k-w (k-1))=
        (Complex.I/2)*(positiveProduct w k 2-negativeProduct w k 2)-
        (Complex.I/2)*(positiveProduct w k 3-negativeProduct w k 3) := by ring
    rw [he]
    have hnorm := norm_sub_le
      ((Complex.I/2)*(positiveProduct w k 2-negativeProduct w k 2))
      ((Complex.I/2)*(positiveProduct w k 3-negativeProduct w k 3))
    norm_num only [norm_mul,norm_div,Complex.norm_I,Complex.norm_ofNat] at hnorm
    have h0 := norm_sub_le (positiveProduct w k 2) (negativeProduct w k 2)
    have h1 := norm_sub_le (positiveProduct w k 3) (negativeProduct w k 3)
    linarith
  have hh := norm_add_le (oddPart w k-oddTruncation w k 4)
    (oddTruncation w k 4-Complex.I*(w k-w (k-1)))
  rw [sub_add_sub_cancel] at hh
  have htt : tailBound radius 4=2*radius^10/(1-radius^5) := by
    norm_num [tailBound,Theta.triangular_eq]
  rw [htt] at ht
  unfold oddError
  linarith

theorem abs_sub_eq_add_of_mul_nonpos {a b : ℝ} (h : a*b≤0) :
    |a-b|=|a|+|b| := by
  have hm : |a| * |b|= -(a*b) := by rw [← abs_mul,abs_of_nonpos h]
  nlinarith [sq_abs (a-b),sq_abs a,sq_abs b,abs_nonneg (a-b),abs_nonneg a,abs_nonneg b]

theorem odd_lower_of_opposite {w : Curvatures} (hw : boundedBy w radius) (k : ℤ)
    (hopp : (w (k-1)).im*(w k).im≤0) :
    |(w (k-1)).im|+|(w k).im|-oddError≤|(oddPart w k).re| := by
  have h := odd_error hw k
  have hh := (Complex.abs_re_le_norm (oddPart w k-Complex.I*(w k-w (k-1)))).trans h
  have he : (Complex.I*(w k-w (k-1))).re=(w (k-1)).im-(w k).im := by
    simp [Complex.mul_re]
  rw [Complex.sub_re,he] at hh
  have ht := abs_add_le ((w (k-1)).im-(w k).im-(oddPart w k).re) (oddPart w k).re
  have he' : (w (k-1)).im-(w k).im-(oddPart w k).re+(oddPart w k).re=
      (w (k-1)).im-(w k).im := by ring
  rw [he',abs_sub_eq_add_of_mul_nonpos hopp] at ht
  rw [abs_sub_comm ((w (k-1)).im-(w k).im) (oddPart w k).re] at ht
  linarith

/-- Consecutive curvatures have imaginary parts of the same strict sign. -/
theorem adjacent_product_pos {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤ArithmeticA3.cap) (k : ℤ) :
    0<(w (k-1)).im*(w k).im := by
  have hs (j : ℤ) : (w j).re≤-cosine*‖w j‖ :=
    ArithmeticLocalizationA3.re_le hw hcap j
  by_contra hn
  have hopp := le_of_not_gt hn
  have hu : |(w (k-1)).im|∈Set.Icc 0 imagCeiling :=
    ⟨abs_nonneg _,imag_le (hw (k-1)) (hs (k-1))⟩
  have hv : |(w k).im|∈Set.Icc 0 imagCeiling :=
    ⟨abs_nonneg _,imag_le (hw k) (hs k)⟩
  exact impossible_even_odd hu hv (even_lower hw hs k)
    (odd_lower_of_opposite hw k hopp) (real_even_odd_cap hcap k)

theorem all_imag_pos_of_zero {w : Curvatures} (hw : boundedBy w radius)
    (hcap : ∀ k θ, ‖profile w k θ‖≤ArithmeticA3.cap)
    (hzero : 0<(w 0).im) (j : ℤ) : 0<(w j).im := by
  refine Int.induction_on j hzero ?_ ?_
  · intro n ih
    have h := adjacent_product_pos hw hcap ((n:ℤ)+1)
    simpa only [add_sub_cancel_right] using (mul_pos_iff_of_pos_left ih).mp
      (by simpa only [add_sub_cancel_right] using h)
  · intro n ih
    exact (mul_pos_iff_of_pos_right ih).mp (adjacent_product_pos hw hcap (-(n:ℤ)))

/-- A single common conjugation puts every curvature in the positive sector;
the original cap C is preserved exactly. -/
theorem exists_positive_phase_model {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (hC : C≤ArithmeticA3.cap) :
    ∃ v : Curvatures, (v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      boundedBy v radius ∧ (∀ k θ, ‖profile v k θ‖≤C) ∧
      ∀ j : ℤ, 0<(v j).im ∧ ∃ t : ℝ, t∈Set.Icc (3/5) 1 ∧
        v j=(‖v j‖:ℂ)*(ArithmeticRows.chi t)^2 := by
  have hc0 : ∀ k θ, ‖profile w k θ‖≤ArithmeticA3.cap := fun k θ => (hcap k θ).trans hC
  have hw0 : boundedBy w radius := ArithmeticLocalizationA2.bounded_by hR hR1 hw hc0
  by_cases hz : 0<(w 0).im
  · refine ⟨w,Or.inl rfl,hw0,hcap,?_⟩
    intro j
    have hj := all_imag_pos_of_zero hw0 hc0 hz j
    exact ⟨hj,ArithmeticLocalizationA3.exists_phase_of_upper_half hw0 hc0 j hj.le⟩
  · have hne : (w 0).im≠0 := by
      have hh := (mul_ne_zero_iff.mp (ne_of_gt (adjacent_product_pos hw0 hc0 0))).2
      exact hh
    have hneg : (w 0).im<0 := lt_of_le_of_ne (le_of_not_gt hz) hne
    let v := CurvatureConjugate.conjugate w
    have hv : boundedBy v radius := CurvatureConjugate.bounded_conjugate hw0
    have hcv : ∀ k θ, ‖profile v k θ‖≤C := CurvatureConjugate.profile_cap_conjugate hcap
    have hcv0 : ∀ k θ, ‖profile v k θ‖≤ArithmeticA3.cap := fun k θ => (hcv k θ).trans hC
    have hvzero : 0<(v 0).im := by
      simp only [v,CurvatureConjugate.conjugate,Complex.conj_im]
      linarith
    refine ⟨v,Or.inr rfl,hv,hcv,?_⟩
    intro j
    have hj := all_imag_pos_of_zero hv hcv0 hvzero j
    exact ⟨hj,ArithmeticLocalizationA3.exists_phase_of_upper_half hv hcv0 j hj.le⟩

end
end Erdos513.CurvaturePhaseSynchronization
