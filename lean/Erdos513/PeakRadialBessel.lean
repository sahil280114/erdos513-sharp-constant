/- Parseval budgets at the two outer knots of a strict peak (Section 9.1).
At the left knot the coefficients of index `n₁-jE`, `j≥1`, are distinct from
its two ties and from the middle knot's upper tie (of normalized size `y`),
so their squares sum to at most `C²-2-y²`; symmetrically at the right knot
with `β`. Transport to the middle knot multiplies them by `y^j`, `β^j`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakRadialBasic
import Erdos513.PlateauTailEnergy

namespace Erdos513.PeakRadial
open Complex ThreeKnotProfiles LocalKnotsDuality
noncomputable section

variable {f : ℂ → ℂ}

/-- Bessel's inequality for finitely many Fourier coefficients of a bounded
continuous function. -/
theorem bessel_finset {F : ℝ → ℂ} (hF : Continuous F) {C : ℝ} (hcap : ∀ θ, ‖F θ‖≤C)
    (s : Finset ℤ) : ∑ k ∈ s, ‖PlateauFourier.coeff F k‖^2≤C^2 := by
  have h := PlateauTailEnergy.two_bessel hF (continuous_const : Continuous (fun _ : ℝ => (0:ℂ)))
    (C:=C) (fun θ => by
      have h2 := pow_le_pow_left₀ (norm_nonneg (F θ)) (hcap θ) 2
      simpa using h2) s ∅
  simpa using h

/-- Bessel's inequality for the normalized coefficients at a capped radius. -/
theorem coefficient_energy (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r) {m : ℕ}
    (hm : Mt51a.IsMax f r m) {C : ℝ} (hcap : Mt51a.maxModulus f r≤C*Mt51a.maxTerm f r)
    (n : ℕ) (s : Finset ℤ) : ∑ k ∈ s, ‖coefficient f r n k‖^2≤C^2 := by
  have h := bessel_finset (continuous_profile hf.continuous r n)
    (profile_cap hf.continuous hr hm hcap n) s
  simpa only [coeff_profile hf hr] using h

/-- At the left knot the middle knot's upper tie has normalized size `y`. -/
theorem left_far_tie (K : LocalKnots f) :
    coefficient f (K.radius 0) (K.index 1) (K.gap 1:ℤ)=((y K:ℝ):ℂ)*phase f (K.index 2) := by
  have h := ThreeKnotProfiles.same_anchor_transport (K.radius_pos 1) (K.radius_pos 0)
    (isMax_one_one K) (isMax_zero_one K) (K.gap 1:ℤ)
  rw [zpow_neg,zpow_natCast,←inv_pow,inv_div] at h
  have ht := tied_gap_one K
  unfold knotCoefficients at ht
  rw [h,ht]
  rfl

/-- At the right knot the middle knot's lower tie has normalized size `β`. -/
theorem right_far_tie (K : LocalKnots f) :
    coefficient f (K.radius 2) (K.index 2) (-(K.gap 1:ℤ))=((β K:ℝ):ℂ)*phase f (K.index 1) := by
  have h := ThreeKnotProfiles.same_anchor_transport (K.radius_pos 1) (K.radius_pos 2)
    (isMax_one_two K) (isMax_two_two K) (-(K.gap 1:ℤ))
  rw [neg_neg,zpow_natCast] at h
  have ht := anchor_unit (K.radius_pos 1) (isMax_one_one K) (K.index 2)
  rw [show (K.index 1:ℤ)-(K.index 2:ℤ)=-(K.gap 1:ℤ) by rw [gap_one_cast K]; ring] at ht
  rw [h,ht]
  rfl

/-- Transport of the lower tail from the left knot to the middle knot. -/
theorem lower_transport (K : LocalKnots f) (m : ℕ) :
    coefficient f (K.radius 1) (K.index 1) (-(((m:ℤ)+1)*(K.gap 1:ℤ)))=
      ((y K^(m+1):ℝ):ℂ)*
        coefficient f (K.radius 0) (K.index 1) (-(((m:ℤ)+1)*(K.gap 1:ℤ))) := by
  have h := ThreeKnotProfiles.same_anchor_transport (K.radius_pos 0) (K.radius_pos 1)
    (isMax_zero_one K) (isMax_one_one K) (-(((m:ℤ)+1)*(K.gap 1:ℤ)))
  have hp : (K.radius 0/K.radius 1)^(-(-(((m:ℤ)+1)*(K.gap 1:ℤ))))=y K^(m+1) := by
    rw [neg_neg,show ((m:ℤ)+1)*(K.gap 1:ℤ)=((K.gap 1*(m+1):ℕ):ℤ) by push_cast; ring,
      zpow_natCast,pow_mul]
    rfl
  rw [h,hp]

/-- Transport of the upper tail from the right knot to the middle knot. -/
theorem upper_transport (K : LocalKnots f) (m : ℕ) :
    coefficient f (K.radius 1) (K.index 1) (((m:ℤ)+2)*(K.gap 1:ℤ))=
      ((β K^(m+1):ℝ):ℂ)*
        coefficient f (K.radius 2) (K.index 2) (((m:ℤ)+1)*(K.gap 1:ℤ)) := by
  have hidx : (K.index 1:ℤ)+((m:ℤ)+2)*(K.gap 1:ℤ)-(K.index 2:ℤ)=((m:ℤ)+1)*(K.gap 1:ℤ) := by
    rw [gap_one_cast K]
    ring
  have hp : (K.radius 2/K.radius 1)^(-(((m:ℤ)+1)*(K.gap 1:ℤ)))=β K^(m+1) := by
    rw [zpow_neg,←inv_zpow,inv_div,
      show ((m:ℤ)+1)*(K.gap 1:ℤ)=((K.gap 1*(m+1):ℕ):ℤ) by push_cast; ring,zpow_natCast,
      pow_mul]
    rfl
  rw [change_index f (K.radius 1) (K.index 1) (K.index 2),hidx,
    ThreeKnotProfiles.same_anchor_transport (K.radius_pos 2) (K.radius_pos 1)
      (isMax_two_two K) (isMax_one_two K),hp]

/-- **Left Parseval budget**: the left-knot coefficients of index `n₁-jE`,
`1≤j≤N`, have squared sum at most `C²-2-y²` when `gap 0<gap 1`. -/
theorem left_energy (hf : Differentiable ℂ f) (K : LocalKnots f) (hleft : K.gap 0<K.gap 1)
    {C : ℝ} (hcap : K.Capped C) (N : ℕ) :
    ∑ m ∈ Finset.range N, ‖coefficient f (K.radius 0) (K.index 1)
      (-(((m:ℤ)+1)*(K.gap 1:ℤ)))‖^2≤C^2-2-(y K)^2 := by
  have hd0 : (0:ℤ)<K.gap 0 := by exact_mod_cast K.gap_pos 0
  have hE0 : (0:ℤ)<K.gap 1 := by exact_mod_cast K.gap_pos 1
  have hdE : (K.gap 0:ℤ)<K.gap 1 := by exact_mod_cast hleft
  obtain ⟨b,hb⟩ : ∃ b : Finset ℤ,
      b=(Finset.range N).image (fun m : ℕ => -(((m:ℤ)+1)*(K.gap 1:ℤ))) := ⟨_,rfl⟩
  have hmem : ∀ j∈b, j≤-(K.gap 1:ℤ) := by
    intro j hj
    rw [hb] at hj
    obtain ⟨m,-,rfl⟩ := Finset.mem_image.mp hj
    have hm : (0:ℤ)≤(m:ℤ)*(K.gap 1:ℤ) := mul_nonneg (Int.natCast_nonneg m) hE0.le
    linarith
  have h1 : (K.gap 1:ℤ)∉b := fun h => by
    have := hmem _ h
    omega
  have h2 : (0:ℤ)∉insert (K.gap 1:ℤ) b := by
    rw [Finset.mem_insert]
    rintro (h|h)
    · omega
    · have := hmem _ h
      omega
  have h3 : (-(K.gap 0:ℤ))∉insert (0:ℤ) (insert (K.gap 1:ℤ) b) := by
    rw [Finset.mem_insert,Finset.mem_insert]
    rintro (h|h|h)
    · omega
    · omega
    · have := hmem _ h
      omega
  have hsum : (∑ j ∈ b, ‖coefficient f (K.radius 0) (K.index 1) j‖^2)=
      ∑ m ∈ Finset.range N, ‖coefficient f (K.radius 0) (K.index 1)
        (-(((m:ℤ)+1)*(K.gap 1:ℤ)))‖^2 := by
    rw [hb]
    apply Finset.sum_image
    intro i _ j _ hij
    have hij' : ((i:ℤ)+1)*(K.gap 1:ℤ)=((j:ℤ)+1)*(K.gap 1:ℤ) := neg_injective hij
    have := mul_right_cancel₀ hE0.ne' hij'
    omega
  have v1 : ‖coefficient f (K.radius 0) (K.index 1) (-(K.gap 0:ℤ))‖=1 := by
    have h := tied_lower K
    unfold knotCoefficients at h
    rw [h]
    exact norm_phase (isMax_zero_zero K).1
  have v2 : ‖coefficient f (K.radius 0) (K.index 1) 0‖=1 := by
    have h := tied_zero_zero K
    unfold knotCoefficients at h
    rw [h]
    exact norm_phase (isMax_zero_one K).1
  have v3 : ‖coefficient f (K.radius 0) (K.index 1) (K.gap 1:ℤ)‖=y K := by
    rw [left_far_tie K,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (y_pos K),
      norm_phase (isMax_one_two K).1,mul_one]
  have h := coefficient_energy hf (K.radius_pos 0) (isMax_zero_one K) (hcap 0) (K.index 1)
    (insert (-(K.gap 0:ℤ)) (insert (0:ℤ) (insert (K.gap 1:ℤ) b)))
  rw [Finset.sum_insert h3,Finset.sum_insert h2,Finset.sum_insert h1,v1,v2,v3,hsum] at h
  linarith

/-- **Right Parseval budget**: the right-knot coefficients of index `n₂+jE`,
`1≤j≤N`, have squared sum at most `C²-2-β²` when `gap 2<gap 1`. -/
theorem right_energy (hf : Differentiable ℂ f) (K : LocalKnots f) (hright : K.gap 2<K.gap 1)
    {C : ℝ} (hcap : K.Capped C) (N : ℕ) :
    ∑ m ∈ Finset.range N, ‖coefficient f (K.radius 2) (K.index 2)
      (((m:ℤ)+1)*(K.gap 1:ℤ))‖^2≤C^2-2-(β K)^2 := by
  have hD0 : (0:ℤ)<K.gap 2 := by exact_mod_cast K.gap_pos 2
  have hE0 : (0:ℤ)<K.gap 1 := by exact_mod_cast K.gap_pos 1
  have hDE : (K.gap 2:ℤ)<K.gap 1 := by exact_mod_cast hright
  obtain ⟨b,hb⟩ : ∃ b : Finset ℤ,
      b=(Finset.range N).image (fun m : ℕ => ((m:ℤ)+1)*(K.gap 1:ℤ)) := ⟨_,rfl⟩
  have hmem : ∀ j∈b, (K.gap 1:ℤ)≤j := by
    intro j hj
    rw [hb] at hj
    obtain ⟨m,-,rfl⟩ := Finset.mem_image.mp hj
    have hm : (0:ℤ)≤(m:ℤ)*(K.gap 1:ℤ) := mul_nonneg (Int.natCast_nonneg m) hE0.le
    linarith
  have h1 : (-(K.gap 1:ℤ))∉b := fun h => by
    have := hmem _ h
    omega
  have h2 : (0:ℤ)∉insert (-(K.gap 1:ℤ)) b := by
    rw [Finset.mem_insert]
    rintro (h|h)
    · omega
    · have := hmem _ h
      omega
  have h3 : (K.gap 2:ℤ)∉insert (0:ℤ) (insert (-(K.gap 1:ℤ)) b) := by
    rw [Finset.mem_insert,Finset.mem_insert]
    rintro (h|h|h)
    · omega
    · omega
    · have := hmem _ h
      omega
  have hsum : (∑ j ∈ b, ‖coefficient f (K.radius 2) (K.index 2) j‖^2)=
      ∑ m ∈ Finset.range N, ‖coefficient f (K.radius 2) (K.index 2)
        (((m:ℤ)+1)*(K.gap 1:ℤ))‖^2 := by
    rw [hb]
    apply Finset.sum_image
    intro i _ j _ hij
    have := mul_right_cancel₀ hE0.ne' hij
    omega
  have v1 : ‖coefficient f (K.radius 2) (K.index 2) (K.gap 2:ℤ)‖=1 := by
    have h := anchor_unit (K.radius_pos 2) (isMax_two_three K) (K.index 2)
    rw [←gap_two_cast K] at h
    rw [h]
    exact norm_phase (isMax_two_three K).1
  have v2 : ‖coefficient f (K.radius 2) (K.index 2) 0‖=1 := by
    have h := anchor_unit (K.radius_pos 2) (isMax_two_two K) (K.index 2)
    rw [sub_self] at h
    rw [h]
    exact norm_phase (isMax_two_two K).1
  have v3 : ‖coefficient f (K.radius 2) (K.index 2) (-(K.gap 1:ℤ))‖=β K := by
    rw [right_far_tie K,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (β_pos K),
      norm_phase (isMax_one_one K).1,mul_one]
  have h := coefficient_energy hf (K.radius_pos 2) (isMax_two_two K) (hcap 2) (K.index 2)
    (insert (K.gap 2:ℤ) (insert (0:ℤ) (insert (-(K.gap 1:ℤ)) b)))
  rw [Finset.sum_insert h3,Finset.sum_insert h2,Finset.sum_insert h1,v1,v2,v3,hsum] at h
  linarith

end
end Erdos513.PeakRadial
