/- Fourier coefficients of a dilated periodic function `θ ↦ h(Dθ)`:
they vanish off the multiples of `D` and reproduce those of `h` on them.
Used for the weight `W`, its reciprocal and the projection `V` of Section 9.1.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedIdentity

namespace Erdos513.PeakWeighted
open Complex MeasureTheory PlateauFourier
open scoped Real
noncomputable section

/-- The integral over one period is invariant under an integer dilation. -/
theorem integral_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    (hF : Continuous F) (hp : Function.Periodic F (2*π)) {D : ℕ} (hD : 0<D) :
    (∫ θ in (0:ℝ)..2*π, F ((D:ℝ)*θ))=∫ φ in (0:ℝ)..2*π, F φ := by
  have hD0 : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  have h := hp.intervalIntegral_add_zsmul_eq (D:ℤ) 0 (fun a b => hF.intervalIntegrable a b)
  have he : (0:ℝ)+(D:ℤ)•(2*π)=(D:ℝ)*(2*π) := by simp
  rw [he,zero_add,←Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast] at h
  rw [intervalIntegral.integral_comp_mul_left F hD0,mul_zero,h,inv_smul_smul₀ hD0]

theorem periodic_dilate {E : Type*} {h : ℝ → E} (hp : Function.Periodic h (2*π)) (D : ℕ) :
    Function.Periodic (fun θ => h ((D:ℝ)*θ)) (2*π) := by
  intro θ
  have := hp.nat_mul D ((D:ℝ)*θ)
  simpa only [mul_add] using this

theorem coeff_dilate_dvd {h : ℝ → ℂ} (hh : Continuous h) (hp : Function.Periodic h (2*π))
    {D : ℕ} (hD : 0<D) (m : ℤ) :
    coeff (fun θ => h ((D:ℝ)*θ)) ((D:ℤ)*m)=coeff h m := by
  rw [coeff_eq_integral,coeff_eq_integral]
  congr 1
  have hF : Continuous (fun φ => Fejer.character (-m) φ*h φ) :=
    (Fejer.continuous_character _).mul hh
  have hpF : Function.Periodic (fun φ => Fejer.character (-m) φ*h φ) (2*π) := by
    intro φ
    simp only [Fejer.periodic_character _ φ,hp φ]
  rw [←integral_dilate hF hpF hD]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  congr 1
  unfold Fejer.character
  congr 1
  push_cast
  ring

theorem coeff_dilate_not_dvd {h : ℝ → ℂ} (hp : Function.Periodic h (2*π))
    {D : ℕ} (hD : 0<D) {k : ℤ} (hk : ¬(D:ℤ)∣k) :
    coeff (fun θ => h ((D:ℝ)*θ)) k=0 := by
  have hD0 : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  have hfp := periodic_dilate hp D
  have hshift : (fun θ : ℝ => h ((D:ℝ)*(θ+2*π/D)))=fun θ => h ((D:ℝ)*θ) := by
    funext θ
    rw [mul_add,mul_div_cancel₀ _ hD0]
    exact hp _
  have hrot := PlateauBoundaryOperations.coeff_rotate hfp (2*π/D) k
  rw [hshift] at hrot
  have hne : Fejer.character k (2*π/D)≠1 := by
    intro h1
    unfold Fejer.character at h1
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h1
    apply hk
    have hπ : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    have hDc : (D:ℂ)≠0 := by exact_mod_cast hD.ne'
    have e1 : (k:ℂ)*((2*π/D:ℝ):ℂ)*I=(k:ℂ)*(2*π*I)/(D:ℂ) := by
      push_cast
      ring
    rw [e1,div_eq_iff hDc] at hn
    have h2 : ((k:ℂ)-(D:ℂ)*(n:ℂ))*(2*π*I)=0 := by linear_combination hn
    have h3 : (k:ℂ)-(D:ℂ)*(n:ℂ)=0 := by
      rcases mul_eq_zero.mp h2 with h3|h3
      · exact h3
      · exact absurd h3 (mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero)
    refine ⟨n,?_⟩
    have h4 : (k:ℂ)=(D:ℂ)*(n:ℂ) := sub_eq_zero.mp h3
    exact_mod_cast h4
  have h0 : (1-Fejer.character k (2*π/D))*coeff (fun θ => h ((D:ℝ)*θ)) k=0 := by
    rw [sub_mul,one_mul,←hrot,sub_self]
  rcases mul_eq_zero.mp h0 with h1|h1
  · exact absurd (sub_eq_zero.mp h1).symm hne
  · exact h1

/-- The mean of a dilated real periodic function. -/
theorem mean_dilate {F : ℝ → ℝ} (hF : Continuous F) (hp : Function.Periodic F (2*π))
    {D : ℕ} (hD : 0<D) :
    (2*π)⁻¹*(∫ θ in (0:ℝ)..2*π, F ((D:ℝ)*θ))=(2*π)⁻¹*∫ φ in (-π)..π, F φ := by
  rw [integral_dilate hF hp hD]
  have h := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add,show -π+2*π=π by ring] at h
  rw [h]

/-- A coefficient computed over the symmetric period `[-π,π]`. -/
theorem coeff_eq_symm_integral {h : ℝ → ℂ} (hp : Function.Periodic h (2*π)) (k : ℤ) :
    coeff h k=((2*π)⁻¹:ℝ)*∫ φ in (-π)..π, Fejer.character (-k) φ*h φ := by
  rw [coeff_eq_integral]
  have hpF : Function.Periodic (fun φ => Fejer.character (-k) φ*h φ) (2*π) := by
    intro φ
    simp only [Fejer.periodic_character _ φ,hp φ]
  have h := hpF.intervalIntegral_add_eq 0 (-π)
  rw [zero_add,show -π+2*π=π by ring] at h
  rw [h]

end
end Erdos513.PeakWeighted
