/- The phase, reflection and finite deletion operations used to construct
the Section 6 plateau profiles. All statements concern actual continuous
boundary functions and their integral Fourier coefficients.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.PlateauEntireProjection
import Erdos513.PlateauScalarTransport

namespace Erdos513.PlateauBoundaryOperations

open Complex PlateauFourier
open scoped Real BigOperators
noncomputable section

theorem coeff_const_mul (F : ℝ → ℂ) (z : ℂ) (k : ℤ) :
    coeff (fun θ => z*F θ) k=z*coeff F k := by
  exact fourierCoeffOn.const_mul F z k _

theorem coeff_add {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) (k : ℤ) :
    coeff (fun θ => F θ+G θ) k=coeff F k+coeff G k := by
  simp only [coeff_eq_integral,mul_add]
  rw [intervalIntegral.integral_add]
  · ring
  · exact ((Fejer.continuous_character _).mul hF).intervalIntegrable _ _
  · exact ((Fejer.continuous_character _).mul hG).intervalIntegrable _ _

theorem coeff_sub {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) (k : ℤ) :
    coeff (fun θ => F θ-G θ) k=coeff F k-coeff G k := by
  simp only [coeff_eq_integral,mul_sub]
  rw [intervalIntegral.integral_sub]
  · ring
  · exact ((Fejer.continuous_character _).mul hF).intervalIntegrable _ _
  · exact ((Fejer.continuous_character _).mul hG).intervalIntegrable _ _

theorem coeff_character (j k : ℤ) : coeff (Fejer.character j) k=if k=j then 1 else 0 := by
  simp only [coeff_eq_integral,← Fejer.character_add,Fejer.integral_character]
  by_cases h : k=j
  · subst j
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [neg_add_cancel,ite_true,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp
  · have hh : -k+j ≠ 0 := by omega
    simp [h,hh]

theorem coeff_rotate {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) (β : ℝ) (k : ℤ) :
    coeff (fun θ => F (θ+β)) k=Fejer.character k β*coeff F k := by
  let H (θ : ℝ) := Fejer.character (-k) θ*F θ
  have hH : Function.Periodic H (2*π) := by
    intro θ
    simp [H,hp θ,Fejer.periodic_character _ θ]
  have he : (fun θ => Fejer.character (-k) θ*F (θ+β))=
      fun θ => Fejer.character k β*H (θ+β) := by
    funext θ
    dsimp [H]
    have hh : Fejer.character k β*Fejer.character (-k) (θ+β)=Fejer.character (-k) θ := by
      simp only [Fejer.character,← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← mul_assoc,hh]
  rw [coeff_eq_integral,he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right]
  have hi := hH.intervalIntegral_add_eq β 0
  simp only [zero_add] at hi
  rw [zero_add,show 2*π+β=β+2*π by ring,hi,coeff_eq_integral]
  ring

def gauge (F : ℝ → ℂ) (z : ℂ) (β : ℝ) (θ : ℝ) : ℂ := z*F (θ+β)

theorem continuous_gauge {F : ℝ → ℂ} (hF : Continuous F) (z : ℂ) (β : ℝ) :
    Continuous (gauge F z β) := continuous_const.mul (hF.comp (continuous_id.add_const β))

theorem periodic_gauge {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) (z : ℂ) (β : ℝ) :
    Function.Periodic (gauge F z β) (2*π) := by
  intro θ
  simp only [gauge,show θ+2*π+β=(θ+β)+2*π by ring,hp (θ+β)]

theorem coeff_gauge {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) (z : ℂ) (β : ℝ) (k : ℤ) :
    coeff (gauge F z β) k=z*(Fejer.character k β*coeff F k) := by
  change coeff (fun θ => z*F (θ+β)) k=_
  rw [coeff_const_mul,coeff_rotate hp]

theorem gauge_two_cap {F G : ℝ → ℂ} {C : ℝ}
    (hcap : ∀ θ, ‖F θ‖^2+‖G θ‖^2 ≤ C^2)
    {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (β θ : ℝ) :
    ‖gauge F z β θ‖^2+‖gauge G w β θ‖^2 ≤ C^2 := by
  simpa only [gauge,norm_mul,hz,hw,one_mul] using hcap (θ+β)

def reflect (F : ℝ → ℂ) (θ : ℝ) : ℂ := star (F (-θ))
def realify (F : ℝ → ℂ) (θ : ℝ) : ℂ := (F θ+reflect F θ)/2

theorem continuous_reflect {F : ℝ → ℂ} (hF : Continuous F) : Continuous (reflect F) :=
  (hF.comp continuous_neg).star

theorem continuous_realify {F : ℝ → ℂ} (hF : Continuous F) : Continuous (realify F) :=
  (hF.add (continuous_reflect hF)).div_const 2

theorem periodic_reflect {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) :
    Function.Periodic (reflect F) (2*π) := by
  intro θ
  have h := hp (-θ-2*π)
  simp only [sub_add_cancel] at h
  simp only [reflect,neg_add_rev]
  rw [show -(2*π)+ -θ=-θ-2*π by ring,← h]

theorem periodic_realify {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) :
    Function.Periodic (realify F) (2*π) := by
  intro θ
  simp only [realify,hp θ,periodic_reflect hp θ]

theorem coeff_reflect {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) (k : ℤ) :
    coeff (reflect F) k=star (coeff F k) := by
  let H (θ : ℝ) := Fejer.character (-k) θ*F θ
  have hH : Function.Periodic H (2*π) := by
    intro θ
    simp [H,hp θ,Fejer.periodic_character _ θ]
  have he : (fun θ => Fejer.character (-k) θ*reflect F θ)=fun θ => star (H (-θ)) := by
    funext θ
    dsimp [reflect,H]
    rw [map_mul]
    congr 1
    simp only [Fejer.character,Complex.star_def,← Complex.exp_conj]
    congr 1
    simp
  rw [coeff_eq_integral,he]
  simp only [Complex.star_def]
  rw [intervalIntegral.intervalIntegral_conj]
  have hi : (∫ θ in (0:ℝ)..2*π, H (-θ))=(∫ θ in (0:ℝ)..2*π, H θ) := by
    rw [intervalIntegral.integral_comp_neg]
    simp only [neg_zero]
    have hh := hH.intervalIntegral_add_eq (-(2*π)) 0
    simpa using hh
  rw [hi,coeff_eq_integral,map_mul]
  simp only [Complex.star_def,Complex.conj_ofReal]
  rfl

theorem coeff_realify {F : ℝ → ℂ} (hF : Continuous F)
    (hp : Function.Periodic F (2*π)) (k : ℤ) :
    coeff (realify F) k=((coeff F k).re:ℂ) := by
  have he : realify F=fun θ => (1/2:ℂ)*(F θ+reflect F θ) := by funext θ; simp [realify]; ring
  rw [he,coeff_const_mul,coeff_add hF (continuous_reflect hF),coeff_reflect hp]
  simp only [Complex.star_def,Complex.add_conj]
  push_cast
  ring

theorem norm_midpoint_sq_le (a b : ℂ) : ‖(a+b)/2‖^2 ≤ (‖a‖^2+‖b‖^2)/2 := by
  have h := norm_add_le a b
  have hs := (sq_le_sq₀ (norm_nonneg (a+b)) (add_nonneg (norm_nonneg a) (norm_nonneg b))).mpr h
  norm_num [norm_div] at hs ⊢
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem realify_two_cap {F G : ℝ → ℂ} {C : ℝ}
    (hcap : ∀ θ, ‖F θ‖^2+‖G θ‖^2 ≤ C^2) (θ : ℝ) :
    ‖realify F θ‖^2+‖realify G θ‖^2 ≤ C^2 := by
  have hF := norm_midpoint_sq_le (F θ) (reflect F θ)
  have hG := norm_midpoint_sq_le (G θ) (reflect G θ)
  simp only [reflect,Complex.star_def,Complex.norm_conj] at hF hG
  dsimp [realify,reflect]
  linarith [hcap θ,hcap (-θ)]

def deletion (F : ℝ → ℂ) (s : Finset ℤ) (θ : ℝ) : ℂ :=
  ∑ j ∈ s, coeff F j*Fejer.character j θ

def remove (F : ℝ → ℂ) (s : Finset ℤ) (θ : ℝ) : ℂ := F θ-deletion F s θ

theorem continuous_deletion (F : ℝ → ℂ) (s : Finset ℤ) : Continuous (deletion F s) := by
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (Fejer.continuous_character _)

theorem continuous_remove {F : ℝ → ℂ} (hF : Continuous F) (s : Finset ℤ) :
    Continuous (remove F s) := hF.sub (continuous_deletion F s)

theorem coeff_deletion (F : ℝ → ℂ) (s : Finset ℤ) (k : ℤ) :
    coeff (deletion F s) k=if k ∈ s then coeff F k else 0 := by
  rw [coeff_eq_integral (deletion F s) k]
  simp only [deletion,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    have he (j : ℤ) : ((2*π)⁻¹:ℝ)*(∫ θ in (0:ℝ)..2*π,
        Fejer.character (-k) θ*(coeff F j*Fejer.character j θ))=
        coeff F j*coeff (Fejer.character j) k := by
      rw [coeff_eq_integral (Fejer.character j) k]
      have hh : (fun θ => Fejer.character (-k) θ*(coeff F j*Fejer.character j θ))=
          fun θ => coeff F j*(Fejer.character (-k) θ*Fejer.character j θ) := by funext θ; ring
      rw [hh,intervalIntegral.integral_const_mul]
      ring
    simp_rw [he,coeff_character]
    simp
  · intro j _
    exact ((Fejer.continuous_character _).mul
      (continuous_const.mul (Fejer.continuous_character _))).intervalIntegrable _ _

theorem coeff_remove {F : ℝ → ℂ} (hF : Continuous F) (s : Finset ℤ) (k : ℤ) :
    coeff (remove F s) k=if k ∈ s then 0 else coeff F k := by
  change coeff (fun θ => F θ-deletion F s θ) k=_
  rw [coeff_sub hF (continuous_deletion F s),coeff_deletion]
  split_ifs <;> simp

theorem norm_deletion_le (F : ℝ → ℂ) (s : Finset ℤ) (θ : ℝ) :
    ‖deletion F s θ‖ ≤ ∑ k ∈ s, ‖coeff F k‖ := by
  simpa only [deletion,norm_mul,Fejer.norm_character,mul_one] using
    norm_sum_le s (fun k => coeff F k*Fejer.character k θ)

end
end Erdos513.PlateauBoundaryOperations
