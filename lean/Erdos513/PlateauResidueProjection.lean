/-
Actual root-of-unity residue projection for Section 6 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The two-component cap follows from finite cyclic Parseval; the Fourier
coefficients are the actual arithmetic subsequence of the original function.
Prepared with AI assistance.
-/
import Erdos513.PlateauFourier
import Erdos513.CyclicFourier

namespace Erdos513.PlateauResidueProjection

open Complex PlateauFourier
open scoped Real BigOperators
noncomputable section

variable {d : ℕ} [NeZero d]

def projected (F : ℝ → ℂ) (d : ℕ) (n : ℤ) (θ : ℝ) : ℂ :=
  (d:ℂ)⁻¹ * ∑ j : Fin d,
    Fejer.character (-n) ((θ+2*π*(j:ℝ))/d) * F ((θ+2*π*(j:ℝ))/d)

theorem continuous_projected {F : ℝ → ℂ} (hF : Continuous F) (d : ℕ) (n : ℤ) :
    Continuous (projected F d n) := by
  unfold projected
  apply continuous_const.mul
  apply continuous_finsetSum
  intro j _
  have hθ : Continuous (fun θ : ℝ => (θ+2*π*(j:ℝ))/d) := by fun_prop
  exact ((Fejer.continuous_character _).comp hθ).mul (hF.comp hθ)

theorem stdAddChar_eq_character (n : ℤ) (j : Fin d) :
    ZMod.stdAddChar (-((j:ZMod d)*(n:ZMod d))) =
      Fejer.character (-n) (2*π*(j:ℝ)/d) := by
  rw [show -((j:ZMod d)*(n:ZMod d))=((-((j:ℤ)*n):ℤ):ZMod d) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  unfold Fejer.character
  congr 1
  push_cast
  ring

theorem projected_eq_cyclic (F : ℝ → ℂ) (n : ℤ) (θ : ℝ) :
    projected F d n θ = Fejer.character (-n) (θ/d) *
      CyclicFourier.coefficient
        (fun j : ZMod d => F ((θ+2*π*(j.val:ℝ))/d)) (n:ZMod d) := by
  rw [CyclicFourier.coefficient_apply]
  have he : (∑ j : ZMod d, ZMod.stdAddChar (-(j*(n:ZMod d))) *
      F ((θ+2*π*(j.val:ℝ))/d)) =
      ∑ j : Fin d, ZMod.stdAddChar (-((j:ZMod d)*(n:ZMod d))) *
        F ((θ+2*π*(j:ℝ))/d) := by
    symm
    apply Fintype.sum_equiv (ZMod.finEquiv d).toEquiv
    intro j
    have hjval : ((ZMod.finEquiv d).toEquiv j).val=j.val := by
      cases d with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ d => rfl
    have hjcast : (j:ZMod d)=(ZMod.finEquiv d).toEquiv j := by
      rw [← ZMod.natCast_zmod_val ((ZMod.finEquiv d).toEquiv j),hjval]
    rw [hjcast,hjval]
  rw [he]
  simp only [projected,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [stdAddChar_eq_character]
  have hs : (θ+2*π*(j:ℝ))/(d:ℝ)=θ/d+(2*π*(j:ℝ)/d) := add_div _ _ _
  rw [hs]
  have hc (x y : ℝ) : Fejer.character (-n) (x+y)=
      Fejer.character (-n) x*Fejer.character (-n) y := by
    simp [Fejer.character,Complex.exp_add,mul_add,add_mul]
  rw [hc]
  ring

theorem two_coefficients_le_mean (v : ZMod d → ℂ) (a b : ZMod d) (hab : a ≠ b) :
    ‖CyclicFourier.coefficient v a‖^2+‖CyclicFourier.coefficient v b‖^2 ≤
      (d:ℝ)⁻¹*∑ j, ‖v j‖^2 := by
  rw [CyclicFourier.parseval]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({a,b}:Finset (ZMod d)) ⊆ Finset.univ by simp)
    (fun i _ _ => sq_nonneg ‖CyclicFourier.coefficient v i‖)
  simpa [Finset.sum_pair hab] using h

/-- Orthogonality on the root-of-unity fiber preserves the two-component
Euclidean cap, with no assumption about the omitted residue classes. -/
theorem projected_two_cap {F : ℝ → ℂ} {C : ℝ}
    (hcap : ∀ θ, ‖F θ‖ ≤ C) (n m : ℤ) (hne : (n:ZMod d) ≠ (m:ZMod d)) (θ : ℝ) :
    ‖projected F d n θ‖^2+‖projected F d m θ‖^2 ≤ C^2 := by
  have hC : 0 ≤ C := (norm_nonneg (F 0)).trans (hcap 0)
  simp only [projected_eq_cyclic,norm_mul,Fejer.norm_character,one_mul]
  refine (two_coefficients_le_mean _ _ _ hne).trans ?_
  have hd : (0:ℝ)<d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  calc
    _ ≤ (d:ℝ)⁻¹*∑ j : ZMod d, C^2 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
      apply Finset.sum_le_sum
      intro j _
      exact sq_le_sq₀ (norm_nonneg _) hC |>.mpr (hcap _)
    _ = C^2 := by simp [NeZero.ne d]

theorem character_high (k : ℤ) (j : ℕ) (θ : ℝ) :
    Fejer.character ((d:ℤ)*k) ((θ+2*π*(j:ℝ))/d)=Fejer.character k θ := by
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he : Fejer.character ((d:ℤ)*k) ((θ+2*π*(j:ℝ))/d)=
      Fejer.character k (θ+2*π*(j:ℝ)) := by
    unfold Fejer.character
    congr 1
    push_cast
    field_simp
  rw [he]
  simpa [nsmul_eq_mul,mul_comm] using (Fejer.periodic_character k).nsmul j θ

theorem character_phase (n k : ℤ) (j : ℕ) (θ : ℝ) :
    Fejer.character (-k) θ*Fejer.character (-n) ((θ+2*π*(j:ℝ))/d)=
      Fejer.character (-(n+(d:ℤ)*k)) ((θ+2*π*(j:ℝ))/d) := by
  rw [← character_high (d:=d) (-k) j θ,← Fejer.character_add]
  congr 1
  ring

theorem integral_sector (H : ℝ → ℂ) (j : ℕ) :
    (∫ θ in (0:ℝ)..2*π, H ((θ+2*π*(j:ℝ))/d)) =
      (d:ℂ)*(∫ x in (2*π*(j:ℝ)/d)..(2*π*((j:ℝ)+1)/d), H x) := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he : (fun θ : ℝ => H ((θ+2*π*(j:ℝ))/d))=
      fun θ => H (θ/d+2*π*(j:ℝ)/d) := by
    funext θ
    rw [add_div]
  rw [he,intervalIntegral.integral_comp_div_add H hd]
  simp only [zero_div,zero_add,Complex.real_smul]
  congr 2
  ring

/-- The root-of-unity projection has exactly the selected arithmetic
subsequence of Fourier coefficients, including negative starting indices. -/
theorem coeff_projected {F : ℝ → ℂ} (hF : Continuous F) (n k : ℤ) :
    coeff (projected F d n) k=coeff F (n+(d:ℤ)*k) := by
  let H (x : ℝ) := Fejer.character (-(n+(d:ℤ)*k)) x*F x
  have hH : Continuous H := (Fejer.continuous_character _).mul hF
  have he : (fun θ => Fejer.character (-k) θ*projected F d n θ)=
      fun θ => (d:ℂ)⁻¹*∑ j : Fin d, H ((θ+2*π*(j:ℝ))/d) := by
    funext θ
    simp only [projected,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show Fejer.character (-k) θ*((d:ℂ)⁻¹*
        (Fejer.character (-n) ((θ+2*π*(j:ℝ))/d)*F ((θ+2*π*(j:ℝ))/d)))=
        (d:ℂ)⁻¹*((Fejer.character (-k) θ*
          Fejer.character (-n) ((θ+2*π*(j:ℝ))/d))*F ((θ+2*π*(j:ℝ))/d)) by ring]
    rw [character_phase]
  have hint (j : Fin d) : IntervalIntegrable
      (fun θ : ℝ => H ((θ+2*π*(j:ℝ))/d)) MeasureTheory.volume 0 (2*π) := by
    apply Continuous.intervalIntegrable
    exact hH.comp (by fun_prop)
  rw [coeff_eq_integral,he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => hint j)]
  simp_rw [integral_sector]
  rw [← Finset.mul_sum]
  have hdC : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [inv_mul_cancel_left₀ hdC]
  have hs : (∑ j : Fin d, ∫ x in (2*π*(j:ℝ)/d)..(2*π*((j:ℝ)+1)/d), H x)=
      ∫ x in (0:ℝ)..2*π, H x := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      ∫ x in (2*π*(j:ℝ)/d)..(2*π*((j:ℝ)+1)/d), H x) d]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (μ:=MeasureTheory.volume) (f:=H)
      (a:=fun j : ℕ => 2*π*(j:ℝ)/d) (n:=d)
      (fun j _ => hH.intervalIntegrable _ _)
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,zero_div] at hsum
    simpa [NeZero.ne d] using hsum
  rw [hs]
  exact (coeff_eq_integral F (n+(d:ℤ)*k)).symm

theorem periodic_projected {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) (n : ℤ) :
    Function.Periodic (projected F d n) (2*π) := by
  intro θ
  let H (x : ℝ) := Fejer.character (-n) x*F x
  have hH : Function.Periodic H (2*π) := by
    intro x
    simp only [H,Fejer.periodic_character _ x,hp x]
  let a (j : ℕ) := H ((θ+2*π*(j:ℝ))/d)
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hend : a d=a 0 := by
    dsimp [a]
    rw [show (θ+2*π*(d:ℝ))/d=θ/d+2*π by field_simp]
    simpa using hH (θ/d)
  have he : (∑ j ∈ Finset.range d, a (j+1))=∑ j ∈ Finset.range d, a j := by
    have h0 := Finset.sum_range_succ a d
    have h1 := Finset.sum_range_succ' a d
    rw [hend] at h0
    linear_combination h0-h1
  have hshift (j : Fin d) :
      Fejer.character (-n) ((θ+2*π+2*π*(j:ℝ))/d)*F ((θ+2*π+2*π*(j:ℝ))/d)=
        a (j.val+1) := by
    dsimp [a,H]
    congr 2 <;> push_cast <;> ring
  simp only [projected,hshift]
  change (d:ℂ)⁻¹*(∑ j : Fin d, a (j.val+1))=(d:ℂ)⁻¹*∑ j : Fin d, a j.val
  rw [Fin.sum_univ_eq_sum_range (fun j => a (j+1)) d,
    Fin.sum_univ_eq_sum_range a d,he]

end
end Erdos513.PlateauResidueProjection
