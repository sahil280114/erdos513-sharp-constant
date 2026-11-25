/-
Circle Fourier multiplication and Bessel estimates for Section6 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. These are actual
integral identities and inequalities for continuous boundary functions.
New formalization prepared with AI assistance.
-/
import Erdos513.FejerBasic
import Erdos513.ExposedTies

namespace Erdos513.PlateauFourier

open Complex MeasureTheory intervalIntegral
open scoped Real BigOperators

noncomputable section

def coeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  fourierCoeffOn (by positivity : (0:ℝ)<2*π) f k

def meanSq (f : ℝ → ℂ) : ℝ := (2*π)⁻¹*∫ θ in (0:ℝ)..2*π, ‖f θ‖^2

def polynomial {N : ℕ} (u : Fin N → ℂ) (θ : ℝ) : ℂ :=
  ∑ j, u j*Fejer.character (j:ℤ) θ

theorem coeff_eq_integral (f : ℝ → ℂ) (k : ℤ) :
    coeff f k = ((2*π)⁻¹:ℝ)*∫ θ in (0:ℝ)..2*π, Fejer.character (-k) θ*f θ := by
  rw [coeff,fourierCoeffOn_eq_integral]
  simp only [sub_zero,one_div,Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [fourier_coe_apply,smul_eq_mul]
  congr 1
  unfold Fejer.character
  congr 1
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,sub_zero]
  push_cast
  field_simp

theorem continuous_polynomial {N : ℕ} (u : Fin N → ℂ) : Continuous (polynomial u) := by
  unfold polynomial
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (Fejer.continuous_character _))

theorem norm_polynomial_le {N : ℕ} (u : Fin N → ℂ) (θ : ℝ) :
    ‖polynomial u θ‖ ≤ ∑ j, ‖u j‖ := by
  calc
    _ ≤ ∑ j, ‖u j*Fejer.character (j:ℤ) θ‖ := norm_sum_le _ _
    _ = _ := by simp [norm_mul]

theorem coeff_character_mul (f : ℝ → ℂ) (j k : ℤ) :
    coeff (fun θ => Fejer.character j θ*f θ) k = coeff f (k-j) := by
  simp only [coeff_eq_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [← mul_assoc,← Fejer.character_add]
  congr 1
  congr 1
  omega

theorem coeff_polynomial_mul {N : ℕ} (u : Fin N → ℂ) {f : ℝ → ℂ}
    (hf : Continuous f) (k : ℤ) :
    coeff (fun θ => polynomial u θ*f θ) k = ∑ j, u j*coeff f (k-(j:ℤ)) := by
  simp only [coeff_eq_integral,polynomial,Finset.sum_mul,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he : (fun θ => Fejer.character (-k) θ*(u j*Fejer.character (j:ℤ) θ*f θ)) =
        fun θ => u j*(Fejer.character (-(k-(j:ℤ))) θ*f θ) := by
      funext θ
      rw [show -(k-(j:ℤ))=(-k)+(j:ℤ) by omega,Fejer.character_add]
      ring
    rw [he,intervalIntegral.integral_const_mul]
    ring
  · intro j _
    exact ((Fejer.continuous_character _).mul
      ((continuous_const.mul (Fejer.continuous_character _)).mul hf)).intervalIntegrable _ _

theorem polynomial_mul_star {N : ℕ} (u : Fin N → ℂ) (θ : ℝ) :
    polynomial u θ*star (polynomial u θ) =
      ∑ i, ∑ j, (u i*star (u j))*Fejer.character ((i:ℤ)-(j:ℤ)) θ := by
  unfold polynomial
  rw [star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,Fejer.character_sub,star_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integral_polynomial_mul_star {N : ℕ} (u : Fin N → ℂ) :
    (∫ θ in (0:ℝ)..2*π, polynomial u θ*star (polynomial u θ)) =
      (2*π:ℂ)*∑ j, (Complex.normSq (u j):ℂ) := by
  simp only [polynomial_mul_star]
  have hi (i : Fin N) :
      (∫ θ in (0:ℝ)..2*π, ∑ j, (u i*star (u j))*Fejer.character ((i:ℤ)-(j:ℤ)) θ) =
        ∑ j, (u i*star (u j))*(if (i:ℤ)-(j:ℤ)=0 then (2*π:ℂ) else 0) := by
    have hint (j : Fin N) : IntervalIntegrable
        (fun θ : ℝ => (u i*star (u j))*Fejer.character ((i:ℤ)-(j:ℤ)) θ)
        volume 0 (2*π) :=
      (continuous_const.mul (Fejer.continuous_character _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint j)]
    simp only [intervalIntegral.integral_const_mul,Fejer.integral_character]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [hi]
    have he (i j : Fin N) : ((i:ℤ)-(j:ℤ)=0) ↔ i=j := by
      constructor
      · intro h
        apply Fin.ext
        omega
      · rintro rfl
        simp
    simp_rw [he]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      Complex.star_def,Complex.mul_conj]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro i _
    exact (continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (Fejer.continuous_character _))).intervalIntegrable _ _

theorem meanSq_polynomial {N : ℕ} (u : Fin N → ℂ) :
    meanSq (polynomial u) = ∑ j, ‖u j‖^2 := by
  have h := integral_polynomial_mul_star u
  simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  rw [intervalIntegral.integral_ofReal] at h
  have hr := congrArg Complex.re h
  simp [Complex.mul_re,Complex.re_sum,Complex.im_sum] at hr
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at hr
  unfold meanSq
  rw [hr]
  field_simp

theorem bessel_fin {f : ℝ → ℂ} (hf : MemLp f 2
    (volume.restrict (Set.Ioc (0:ℝ) (2*π)))) (N : ℕ) :
    (∑ k : Fin N, ‖coeff f (k:ℤ)‖^2) ≤ meanSq f := by
  have h := sum_le_hasSum ((Finset.range N).image (fun k : ℕ => (k:ℤ)))
    (fun k _ => sq_nonneg ‖fourierCoeffOn (by positivity : (0:ℝ)<2*π) f k‖)
    (hasSum_sq_fourierCoeffOn (by positivity : (0:ℝ)<2*π) hf)
  rw [Finset.sum_image] at h
  · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ‖coeff f (k:ℤ)‖^2) N]
    simpa only [coeff,meanSq,sub_zero,smul_eq_mul] using h
  · intro a _ b _ hab
    exact Int.ofNat_injective hab

theorem meanSq_two_mul_le {f g : ℝ → ℂ} {C : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hcap : ∀ θ, ‖f θ‖^2+‖g θ‖^2 ≤ C^2)
    {N : ℕ} (u : Fin N → ℂ) :
    meanSq (fun θ => polynomial u θ*f θ)+meanSq (fun θ => polynomial u θ*g θ) ≤
      C^2*∑ j, ‖u j‖^2 := by
  have hp := continuous_polynomial u
  have hif : IntervalIntegrable (fun θ => ‖polynomial u θ*f θ‖^2) volume 0 (2*π) :=
    ((hp.mul hf).norm.pow 2).intervalIntegrable (0:ℝ) (2*π)
  have hig : IntervalIntegrable (fun θ => ‖polynomial u θ*g θ‖^2) volume 0 (2*π) :=
    ((hp.mul hg).norm.pow 2).intervalIntegrable (0:ℝ) (2*π)
  have hi : (∫ θ in (0:ℝ)..2*π,
      ‖polynomial u θ*f θ‖^2+‖polynomial u θ*g θ‖^2) ≤
      C^2*(∫ θ in (0:ℝ)..2*π, ‖polynomial u θ‖^2) := by
    calc
      _ ≤ ∫ θ in (0:ℝ)..2*π, C^2*‖polynomial u θ‖^2 := by
        apply intervalIntegral.integral_mono_on (by positivity) (hif.add hig)
          ((continuous_const.mul (hp.norm.pow 2)).intervalIntegrable _ _)
        intro θ _
        calc
          _ = ‖polynomial u θ‖^2*(‖f θ‖^2+‖g θ‖^2) := by simp only [norm_mul,mul_pow]; ring
          _ ≤ ‖polynomial u θ‖^2*C^2 :=
            mul_le_mul_of_nonneg_left (hcap θ) (sq_nonneg _)
          _ = _ := mul_comm _ _
      _ = _ := intervalIntegral.integral_const_mul _ _
  have h := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2*π)⁻¹)
  rw [intervalIntegral.integral_add hif hig] at h
  change meanSq _+meanSq _ ≤ C^2*∑ j, ‖u j‖^2
  rw [← meanSq_polynomial u]
  unfold meanSq
  nlinarith [h]

theorem polynomial_mul_memLp {f g : ℝ → ℂ} {C : ℝ}
    (hf : Continuous f)
    (hcap : ∀ θ, ‖f θ‖^2+‖g θ‖^2 ≤ C^2)
    {N : ℕ} (u : Fin N → ℂ) :
    MemLp (fun θ => polynomial u θ*f θ) 2
      (volume.restrict (Set.Ioc (0:ℝ) (2*π))) := by
  have hbound (θ : ℝ) : ‖f θ‖ ≤ |C| := by
    apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg C)).mp
    rw [sq_abs]
    nlinarith [hcap θ,sq_nonneg ‖g θ‖]
  apply MemLp.of_bound ((continuous_polynomial u).mul hf).aestronglyMeasurable
    ((∑ j, ‖u j‖)*|C|)
  exact Filter.Eventually.of_forall (fun θ => by
    dsimp only [Pi.mul_apply]
    rw [norm_mul]
    exact mul_le_mul (norm_polynomial_le u θ) (hbound θ) (norm_nonneg _)
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

/-- The Fourier compression of multiplication by a genuinely bounded
two-component boundary function has norm at most the original cap. -/
theorem convolution_energy_le {f g : ℝ → ℂ} {C : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hcap : ∀ θ, ‖f θ‖^2+‖g θ‖^2 ≤ C^2)
    {N : ℕ} (u : Fin N → ℂ) (K : ℕ) :
    (∑ k : Fin K, ‖∑ j, u j*coeff f ((k:ℤ)-(j:ℤ))‖^2)+
      (∑ k : Fin K, ‖∑ j, u j*coeff g ((k:ℤ)-(j:ℤ))‖^2) ≤ C^2*∑ j, ‖u j‖^2 := by
  have hbf := bessel_fin (polynomial_mul_memLp hf hcap u) K
  have hbg := bessel_fin (polynomial_mul_memLp (g:=f) (C:=C) hg (fun θ => by
    simpa only [add_comm] using hcap θ) u) K
  simp_rw [coeff_polynomial_mul u hf] at hbf
  simp_rw [coeff_polynomial_mul u hg] at hbg
  exact (add_le_add hbf hbg).trans (meanSq_two_mul_le hf hg hcap u)

end
end Erdos513.PlateauFourier
