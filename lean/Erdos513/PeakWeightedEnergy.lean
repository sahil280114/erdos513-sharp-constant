/- The weighted energy bound `⟨W|G-V|²⟩≤B₀=12451/10000` of Section 9.1
for a capped profile with two unit Fourier coefficients at `0` and `D`.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedIntegrals
import Erdos513.PeakWeightedDilation
import Erdos513.MixedFourier

namespace Erdos513.PeakWeighted
open Complex MeasureTheory PlateauFourier PlateauBoundaryOperations
open scoped Real
noncomputable section

/-- Normalized angular average. -/
def mean (F : ℝ → ℝ) : ℝ := (2*π)⁻¹*∫ θ in (0:ℝ)..2*π, F θ

/-- `B₀=C₁²+6-7.679`. -/
def B0 : ℝ := 12451/10000
/-- `G₀=107/200`, the rational upper bound of `g₀`. -/
def G0 : ℝ := 107/200

theorem mean_mono {F H : ℝ → ℝ} (hF : Continuous F) (hH : Continuous H)
    (h : ∀ θ, F θ≤H θ) : mean F≤mean H := by
  unfold mean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact intervalIntegral.integral_mono_on (by positivity) (hF.intervalIntegrable _ _)
    (hH.intervalIntegrable _ _) (fun θ _ => h θ)

theorem mean_const (c : ℝ) : mean (fun _ => c)=c := by
  have hπ := Real.pi_pos.ne'
  unfold mean
  rw [intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

theorem mean_nonneg {F : ℝ → ℝ} (h : ∀ θ, 0≤F θ) : 0≤mean F := by
  unfold mean
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity)
    (fun θ _ => h θ))

theorem mean_sq_P : (2*π)⁻¹*(∫ φ in (-π)..π, ‖P φ‖^2)=18 := by
  have hπ := Real.pi_pos.ne'
  have he : (fun φ => ‖P φ‖^2)=fun φ => 18+18*Real.cos φ := by
    funext φ
    rw [norm_P,mul_pow,sq_abs]
    have hc := Real.cos_two_mul (φ/2)
    rw [show 2*(φ/2)=φ by ring] at hc
    rw [hc]
    ring
  have hi1 : IntervalIntegrable (fun _ : ℝ => (18:ℝ)) volume (-π) π :=
    continuous_const.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun φ : ℝ => 18*Real.cos φ) volume (-π) π :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_cos]
  simp only [Real.sin_pi,Real.sin_neg,smul_eq_mul,neg_zero,sub_zero,mul_zero,add_zero]
  field_simp
  ring

theorem mean_re_eq_coeff_zero {H : ℝ → ℂ} (hH : Continuous H) :
    mean (fun θ => (H θ).re)=(coeff H 0).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (a:=(0:ℝ)) (b:=2*π) (μ:=volume)
    (hH.intervalIntegrable _ _)
  simp only [Complex.reCLM_apply] at h
  rw [coeff_eq_integral,Complex.re_ofReal_mul]
  simp only [neg_zero,Fejer.character_zero,one_mul]
  unfold mean
  rw [h]

/-- Item 1: the weighted energy bound. -/
theorem weighted_energy_le {G : ℝ → ℂ} (hG : Continuous G) (hcap : ∀ θ, ‖G θ‖≤cap)
    {D : ℕ} (hD : 0<D) (h0 : coeff G 0=1) (hD1 : coeff G (D:ℤ)=1) :
    mean (fun θ => W ((D:ℝ)*θ)*‖G θ-V ((D:ℝ)*θ)‖^2)≤B0 := by
  have hdil : Continuous (fun θ : ℝ => (D:ℝ)*θ) := continuous_const.mul continuous_id
  have hQ : Continuous (fun θ : ℝ => P ((D:ℝ)*θ)) := continuous_P.comp hdil
  have hVD : Continuous (fun θ : ℝ => V ((D:ℝ)*θ)) := continuous_V.comp hdil
  have hWD : Continuous (fun θ : ℝ => W ((D:ℝ)*θ)) := continuous_W.comp hdil
  have hchG : Continuous (fun θ => Fejer.character (-(D:ℤ)) θ*G θ) :=
    (Fejer.continuous_character _).mul hG
  set H : ℝ → ℂ := fun θ => 3*G θ+3*(Fejer.character (-(D:ℤ)) θ*G θ) with hH
  have hHc : Continuous H := (continuous_const.mul hG).add (continuous_const.mul hchG)
  have hpt (θ : ℝ) : W ((D:ℝ)*θ)*‖G θ-V ((D:ℝ)*θ)‖^2≤
      ‖G θ‖^2-2*(H θ).re+‖P ((D:ℝ)*θ)‖^2-‖P ((D:ℝ)*θ)-V ((D:ℝ)*θ)‖^2 := by
    have h1 := W_mul_sq_le (hcap θ) ((D:ℝ)*θ)
    have h2 : ‖G θ-P ((D:ℝ)*θ)‖^2=‖G θ‖^2-2*(H θ).re+‖P ((D:ℝ)*θ)‖^2 := by
      have hch : Fejer.character (-1) ((D:ℝ)*θ)=Fejer.character (-(D:ℤ)) θ := by
        unfold Fejer.character
        congr 1
        push_cast
        ring
      have hs : (starRingEnd ℂ) (P ((D:ℝ)*θ))=3*(1+Fejer.character (-(D:ℤ)) θ) := by
        rw [←Complex.star_def,P]
        simp only [star_mul',star_add,star_one,MixedFourier.star_character,hch,
          Complex.star_def,map_ofNat]
      have hprod : G θ*(starRingEnd ℂ) (P ((D:ℝ)*θ))=H θ := by
        rw [hs,hH]
        ring
      rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,hprod]
      ring
    linarith
  have hc1 : Continuous (fun θ => ‖G θ‖^2) := hG.norm.pow 2
  have hc2 : Continuous (fun θ => (H θ).re) := Complex.continuous_re.comp hHc
  have hc3 : Continuous (fun θ : ℝ => ‖P ((D:ℝ)*θ)‖^2) := hQ.norm.pow 2
  have hc4 : Continuous (fun θ : ℝ => ‖P ((D:ℝ)*θ)-V ((D:ℝ)*θ)‖^2) :=
    (hQ.sub hVD).norm.pow 2
  have hL : Continuous (fun θ => W ((D:ℝ)*θ)*‖G θ-V ((D:ℝ)*θ)‖^2) :=
    hWD.mul ((hG.sub hVD).norm.pow 2)
  have hc2' : Continuous (fun θ => 2*(H θ).re) := continuous_const.mul hc2
  have hc12 : Continuous (fun θ => ‖G θ‖^2-2*(H θ).re) := hc1.sub hc2'
  have hc123 : Continuous (fun θ => ‖G θ‖^2-2*(H θ).re+‖P ((D:ℝ)*θ)‖^2) := hc12.add hc3
  have hR : Continuous (fun θ => ‖G θ‖^2-2*(H θ).re+‖P ((D:ℝ)*θ)‖^2-
      ‖P ((D:ℝ)*θ)-V ((D:ℝ)*θ)‖^2) := hc123.sub hc4
  have hm := mean_mono hL hR hpt
  have e1 : mean (fun θ => ‖G θ‖^2)≤cap^2 := by
    have h := mean_mono hc1 continuous_const
      (fun θ => pow_le_pow_left₀ (norm_nonneg _) (hcap θ) 2)
    rwa [mean_const] at h
  have e2 : mean (fun θ => (H θ).re)=6 := by
    have h3G : Continuous (fun θ => 3*G θ) := continuous_const.mul hG
    have h3c : Continuous (fun θ => 3*(Fejer.character (-(D:ℤ)) θ*G θ)) :=
      continuous_const.mul hchG
    rw [mean_re_eq_coeff_zero hHc,hH,coeff_add h3G h3c,coeff_const_mul,coeff_const_mul,
      coeff_character_mul,h0,zero_sub,neg_neg,hD1]
    norm_num
  have e3 : mean (fun θ : ℝ => ‖P ((D:ℝ)*θ)‖^2)=18 := by
    unfold mean
    rw [mean_dilate (F:=fun φ => ‖P φ‖^2) (continuous_P.norm.pow 2)
      (fun φ => by simp only [periodic_P φ]) hD]
    exact mean_sq_P
  have e4 : 7679/1000≤mean (fun θ : ℝ => ‖P ((D:ℝ)*θ)-V ((D:ℝ)*θ)‖^2) := by
    unfold mean
    rw [mean_dilate (F:=fun φ => ‖P φ-V φ‖^2) ((continuous_P.sub continuous_V).norm.pow 2)
      (fun φ => by simp only [periodic_P φ,periodic_V φ]) hD]
    exact mean_sq_P_sub_V_ge
  have esplit : mean (fun θ => ‖G θ‖^2-2*(H θ).re+‖P ((D:ℝ)*θ)‖^2-
      ‖P ((D:ℝ)*θ)-V ((D:ℝ)*θ)‖^2)=
      mean (fun θ => ‖G θ‖^2)-2*mean (fun θ => (H θ).re)+
        mean (fun θ : ℝ => ‖P ((D:ℝ)*θ)‖^2)-
        mean (fun θ : ℝ => ‖P ((D:ℝ)*θ)-V ((D:ℝ)*θ)‖^2) := by
    simp only [mean]
    rw [intervalIntegral.integral_sub (hc123.intervalIntegrable _ _)
        (hc4.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc12.intervalIntegrable _ _)
        (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (hc2'.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    ring
  rw [esplit,e2,e3] at hm
  have hcap2 : cap^2=29241/10000 := by norm_num [cap]
  rw [hcap2] at e1
  unfold B0
  linarith

end
end Erdos513.PeakWeighted
