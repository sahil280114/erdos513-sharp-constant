/- Actual two-component Bessel energy for the transported scalar tail in
Section 6 of Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.PlateauFourier
import Erdos513.PlateauPFormulas

namespace Erdos513.PlateauTailEnergy

open Complex MeasureTheory PlateauFourier
open scoped Real BigOperators
noncomputable section

theorem two_bessel {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) {C : ℝ}
    (hcap : ∀ θ, ‖F θ‖^2+‖G θ‖^2 ≤ C^2) (s t : Finset ℤ) :
    (∑ k ∈ s, ‖coeff F k‖^2)+(∑ k ∈ t, ‖coeff G k‖^2) ≤ C^2 := by
  have hLF : MemLp F 2 (volume.restrict (Set.Ioc (0:ℝ) (2*π))) := by
    simpa [polynomial] using polynomial_mul_memLp hF hcap (fun _ : Fin 1 => (1:ℂ))
  have hLG : MemLp G 2 (volume.restrict (Set.Ioc (0:ℝ) (2*π))) := by
    simpa [polynomial] using polynomial_mul_memLp (g:=F) (C:=C) hG
      (fun θ => by simpa only [add_comm] using hcap θ) (fun _ : Fin 1 => (1:ℂ))
  have hf := sum_le_hasSum s (fun k _ => sq_nonneg ‖coeff F k‖)
    (hasSum_sq_fourierCoeffOn (by positivity : (0:ℝ)<2*π) hLF)
  have hg := sum_le_hasSum t (fun k _ => sq_nonneg ‖coeff G k‖)
    (hasSum_sq_fourierCoeffOn (by positivity : (0:ℝ)<2*π) hLG)
  have hc := meanSq_two_mul_le hF hG hcap (fun _ : Fin 1 => (1:ℂ))
  simp [polynomial] at hc
  change meanSq F+meanSq G ≤ C^2 at hc
  apply (add_le_add hf hg).trans
  simpa only [meanSq,sub_zero,smul_eq_mul] using hc

structure TransportCoefficients (H J : ℝ → ℂ) (x c u : ℝ) : Prop where
  zero : coeff H 0=(x:ℂ)
  one : coeff H 1=1
  two : coeff H 2=((c/x:ℝ):ℂ)
  three : coeff H 3=((u/x^2:ℝ):ℂ)
  other_tie : coeff J 1=1

def remainder (C x c u : ℝ) : ℝ := C^2-2-x^2-c^2/x^2-u^2/x^4

theorem tail_energy {H J : ℝ → ℂ} (hH : Continuous H) (hJ : Continuous J)
    {C x c u : ℝ} (hcap : ∀ θ, ‖H θ‖^2+‖J θ‖^2 ≤ C^2)
    (hc : TransportCoefficients H J x c u) (s : Finset ℕ) :
    (∑ n ∈ s, ‖coeff H ((n:ℤ)+4)‖^2) ≤ remainder C x c u := by
  let a : Finset ℤ := {0,1,2,3}
  let b : Finset ℤ := s.image (fun n : ℕ => (n:ℤ)+4)
  have hdis : Disjoint a b := by
    rw [Finset.disjoint_left]
    intro j hj hb
    obtain ⟨n,hn,hne⟩ := Finset.mem_image.mp hb
    simp only [a,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> omega
  have h := two_bessel hH hJ hcap (a∪b) {1}
  rw [Finset.sum_union hdis] at h
  have hb : (∑ j ∈ b, ‖coeff H j‖^2)=∑ n ∈ s, ‖coeff H ((n:ℤ)+4)‖^2 := by
    dsimp [b]
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact Int.ofNat_injective (add_right_cancel hij)
  rw [hb] at h
  norm_num [a,hc.zero,hc.one,hc.two,hc.three,hc.other_tie,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow] at h
  unfold remainder
  have hx : (x^2)^2=x^4 := by ring
  rw [hx] at h
  linarith

theorem remainder_nonneg {H J : ℝ → ℂ} (hH : Continuous H) (hJ : Continuous J)
    {C x c u : ℝ} (hcap : ∀ θ, ‖H θ‖^2+‖J θ‖^2 ≤ C^2)
    (hc : TransportCoefficients H J x c u) : 0 ≤ remainder C x c u := by
  simpa using tail_energy hH hJ hcap hc ∅

end
end Erdos513.PlateauTailEnergy
