/-
The actual full-period angular quadrature bound in Section 8, with component
monomial shifts. The finite-grid RMS bound, discrete orthogonality, real
change of variables, and all surrogate norm properties are proved imports.
Prepared with AI assistance; formula attribution: Hexagon2611.00583v1.
-/
import Erdos513.SurrogateNormsGridFourier

namespace Erdos513.SurrogateGrid

open Set MeasureTheory Complex SurrogateNorms
open scoped BigOperators Topology Real

noncomputable section

variable {N : ℕ} [NeZero N]
variable {α ι : Type*} [Fintype α] [Fintype ι]

def polynomial (c : ι → α → ℂ) (frequency : ι → α → ℤ) (θ : ℝ) (i : ι) : ℂ :=
  ∑ a, c i a*Fejer.character (frequency i a) θ

theorem continuous_polynomial (c : ι → α → ℂ) (frequency : ι → α → ℤ) :
    Continuous (polynomial c frequency) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ (fun a _ => continuous_const.mul (Fejer.continuous_character _))

theorem character_angle_add (n : ℤ) (a b : ℝ) :
    Fejer.character n (a+b)=Fejer.character n a*Fejer.character n b := by
  unfold Fejer.character
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem character_on_grid (n : ℤ) (k : ZMod N) :
    ZMod.stdAddChar ((n:ZMod N)*k)=Fejer.character n (gridStep N*(k.val:ℝ)) := by
  rw [show (n:ZMod N)*k=((n*(k.val:ℤ):ℤ):ZMod N) by simp]
  rw [ZMod.stdAddChar_coe]
  unfold Fejer.character gridStep
  congr 1
  push_cast
  ring

theorem shiftedGrid_eq_polynomial (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (t : ℝ) (k : ZMod N) (i : ι) :
    shiftedGrid (N:=N) c frequency t (k,i)=polynomial c frequency (gridStep N*((k.val:ℝ)+t)) i := by
  unfold shiftedGrid polynomial frequencyPhase
  simp only [character_on_grid,mul_add,character_angle_add]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem sum_zmod_val (g : ℕ → ℝ) : (∑ k : ZMod N, g k.val)=∑ k ∈ Finset.range N, g k := by
  cases N with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    change (∑ k : Fin (n+1), g k.val)=_
    exact Fin.sum_univ_eq_sum_range g (n+1)

theorem gridStep_pos : 0<gridStep N := by
  have hn : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold gridStep
  positivity

theorem gridStep_mul_card : gridStep N*(N:ℝ)=2*π := by
  unfold gridStep
  exact div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N)

/-- Regrouping the actual shifted grid integrals gives the full circle mean. -/
theorem integral_shifted_grid_mean {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t : ℝ in 0..1, (∑ k : ZMod N, g (gridStep N*((k.val:ℝ)+t)))/(N:ℝ))=
      (2*π)⁻¹*∫ θ : ℝ in 0..2*π, g θ := by
  have hh : gridStep N≠0 := gridStep_pos.ne'
  have hi (k : ℕ) : (∫ t : ℝ in 0..1, g (gridStep N*((k:ℝ)+t)))=
      (gridStep N)⁻¹*(∫ θ in gridStep N*(k:ℝ)..gridStep N*((k:ℝ)+1), g θ) := by
    have he : (fun t : ℝ => g (gridStep N*((k:ℝ)+t)))=
        (fun t : ℝ => g (gridStep N*t+gridStep N*(k:ℝ))) := by
      funext t
      congr 1
      ring
    rw [he,intervalIntegral.integral_comp_mul_add g hh]
    simp only [mul_zero,zero_add,mul_one,smul_eq_mul]
    congr 2
    ring
  have hs : (∑ k : ZMod N,
      ∫ θ in gridStep N*(k.val:ℝ)..gridStep N*((k.val:ℝ)+1), g θ)=
        ∫ θ in (0:ℝ)..2*π, g θ := by
    rw [sum_zmod_val (fun k : ℕ =>
      ∫ θ in gridStep N*(k:ℝ)..gridStep N*((k:ℝ)+1), g θ)]
    have h := intervalIntegral.sum_integral_adjacent_intervals (f:=g) (μ:=volume) (a:=fun k : ℕ => gridStep N*(k:ℝ))
      (n:=N) (fun k _ => hg.intervalIntegrable _ _)
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,gridStep_mul_card] using h
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
  · simp_rw [hi]
    rw [← Finset.mul_sum,hs]
    have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
    unfold gridStep
    field_simp
  · intro k _
    exact (hg.comp (by fun_prop)).intervalIntegrable _ _

theorem mean_shiftedGrid_eq (F : MagnitudeNorm ι) (c : ι → α → ℂ)
    (frequency : ι → α → ℤ) (t : ℝ) :
    mean F (WithLp.toLp 2 (shiftedGrid (N:=N) c frequency t))=
      (∑ k : ZMod N, F.complex (polynomial c frequency (gridStep N*((k.val:ℝ)+t))))/(N:ℝ) := by
  change (∑ k : ZMod N, F.complex (fun i => shiftedGrid (N:=N) c frequency t (k,i)))/
    (Fintype.card (ZMod N):ℝ)=_
  simp only [ZMod.card,shiftedGrid_eq_polynomial]

theorem integral_mean_shiftedGrid_eq (F : MagnitudeNorm ι) (c : ι → α → ℂ)
    (frequency : ι → α → ℤ) :
    (∫ t : ℝ in 0..1, mean F (WithLp.toLp 2 (shiftedGrid (N:=N) c frequency t)))=
      (2*π)⁻¹*∫ θ : ℝ in 0..2*π, F.complex (polynomial c frequency θ) := by
  simp_rw [mean_shiftedGrid_eq]
  exact integral_shifted_grid_mean (F.continuous_complex.comp (continuous_polynomial c frequency))

/-- Full-period quadrature for actual finite Laurent polynomials. -/
theorem angular_quadrature_bound (F : MagnitudeNorm ι) (c : ι → α → ℂ)
    (frequency : ι → α → ℤ)
    (hfreq : ∀ i, Function.Injective (fun a => (frequency i a:ZMod N))) :
    (2*π)⁻¹*(∫ θ : ℝ in 0..2*π, F.complex (polynomial c frequency θ)) ≤
      (∑ k : ZMod N, F.complex (polynomial c frequency (gridStep N*(k.val:ℝ))))/(N:ℝ)+
        (gridStep N)^2*Real.sqrt (spectralEnergy c frequency)/12 := by
  have h := shiftedGrid_integral_bound (N:=N) F c frequency hfreq
  rw [integral_mean_shiftedGrid_eq,mean_shiftedGrid_eq] at h
  simpa only [add_zero] using h

theorem polynomial_monomial_shift (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (shift : ι → ℤ) (θ : ℝ) (i : ι) :
    polynomial c (fun i a => frequency i a-shift i) θ i=
      Fejer.character (-shift i) θ*polynomial c frequency θ i := by
  unfold polynomial
  simp only [sub_eq_add_neg,Fejer.character_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem complex_polynomial_shift (F : MagnitudeNorm ι) (c : ι → α → ℂ)
    (frequency : ι → α → ℤ) (shift : ι → ℤ) (θ : ℝ) :
    F.complex (polynomial c (fun i a => frequency i a-shift i) θ)=
      F.complex (polynomial c frequency θ) := by
  have he : polynomial c (fun i a => frequency i a-shift i) θ=
      (fun i => Fejer.character (-shift i) θ*polynomial c frequency θ i) :=
    funext (polynomial_monomial_shift c frequency shift θ)
  rw [he]
  exact F.complex_phase _ _ (fun i => Fejer.norm_character _ _)

/-- Exact Section8 angular rule with independently selected component shifts.
The shift affects the fourth moment while leaving every norm sample unchanged. -/
theorem angular_quadrature_shifted_bound (F : MagnitudeNorm ι) (c : ι → α → ℂ)
    (frequency : ι → α → ℤ) (shift : ι → ℤ)
    (hfreq : ∀ i, Function.Injective (fun a => (frequency i a:ZMod N))) :
    (2*π)⁻¹*(∫ θ : ℝ in 0..2*π, F.complex (polynomial c frequency θ)) ≤
      (∑ k : ZMod N, F.complex (polynomial c frequency (gridStep N*(k.val:ℝ))))/(N:ℝ)+
        (gridStep N)^2*Real.sqrt (∑ i, ∑ a, ‖c i a‖^2*((frequency i a:ℝ)-(shift i:ℝ))^4)/12 := by
  have hf (i : ι) : Function.Injective (fun a => ((frequency i a-shift i:ℤ):ZMod N)) := by
    intro a b hab
    simp only [Int.cast_sub] at hab
    exact hfreq i (sub_left_injective hab)
  have h := angular_quadrature_bound (N:=N) F c (fun i a => frequency i a-shift i) hf
  simp_rw [complex_polynomial_shift] at h
  simpa only [spectralEnergy,Int.cast_sub] using h

end
end Erdos513.SurrogateGrid
