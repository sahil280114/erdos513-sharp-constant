/- The Gram symbol of Section 9.1: Fourier coefficients of `1/W`.
The diagonal is `g₀`, and two integrations by parts on the inner arc give
the off-diagonal bound `tan t₀/(π m²)<7/(2π m²)`.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedParts
import Erdos513.PeakWeightedIntegrals
import Erdos513.PeakWeightedDilation

namespace Erdos513.PeakWeighted
open Complex MeasureTheory PlateauFourier PlateauBoundaryOperations
open scoped Real
noncomputable section

/-- First derivative of the loss `1-α sec(φ/2)`. -/
def lossD1 (φ : ℝ) : ℝ := -(alpha/2)*Real.sin (φ/2)/Real.cos (φ/2)^2
/-- Second derivative of the loss `1-α sec(φ/2)`. -/
def lossD2 (φ : ℝ) : ℝ :=
  -(alpha/4)*(Real.cos (φ/2)^2+2*Real.sin (φ/2)^2)/Real.cos (φ/2)^3

theorem hasDerivAt_loss {φ : ℝ} (hc : Real.cos (φ/2)≠0) :
    HasDerivAt (fun φ : ℝ => 1-alpha/Real.cos (φ/2)) (lossD1 φ) φ := by
  have h := ((hasDerivAt_const φ alpha).div (hasDerivAt_cos_half φ) hc).const_sub 1
  convert h using 1
  unfold lossD1
  field_simp
  ring

theorem hasDerivAt_lossD1 {φ : ℝ} (hc : Real.cos (φ/2)≠0) :
    HasDerivAt lossD1 (lossD2 φ) φ := by
  have h := ((hasDerivAt_sin_half φ).const_mul (-(alpha/2))).div
    ((hasDerivAt_cos_half φ).pow 2) (pow_ne_zero 2 hc)
  have h' : HasDerivAt (fun φ : ℝ => -(alpha/2)*Real.sin (φ/2)/Real.cos (φ/2)^2)
      (lossD2 φ) φ := by
    convert h using 1
    unfold lossD2
    simp only [Pi.pow_apply]
    field_simp
    ring
  exact h'

theorem norm_integral_loss_le {κ : ℝ} (hκ : κ≠0) :
    ‖∫ φ in (-(2*t0))..(2*t0),
      ((1-alpha/Real.cos (φ/2):ℝ):ℂ)*Complex.exp ((κ:ℂ)*I*(φ:ℂ))‖≤7/κ^2 := by
  have ht0 := t0_pos
  have hpos : ∀ φ ∈ Set.Icc (-(2*t0)) (2*t0), 0<Real.cos (φ/2) := fun φ hφ =>
    alpha_pos.trans_le (alpha_le_cos (abs_le.mpr ⟨hφ.1,hφ.2⟩))
  have e1 : 2*t0/2=t0 := by ring
  have e2 : -(2*t0)/2=-t0 := by ring
  have hcont : ContinuousOn lossD2 (Set.Icc (-(2*t0)) (2*t0)) := by
    have hn : Continuous (fun φ : ℝ => -(alpha/4)*(Real.cos (φ/2)^2+2*Real.sin (φ/2)^2)) := by
      fun_prop
    have hd : Continuous (fun φ : ℝ => Real.cos (φ/2)^3) := by fun_prop
    exact hn.continuousOn.div hd.continuousOn (fun φ hφ => pow_ne_zero 3 (hpos φ hφ).ne')
  have hneg : ∀ φ ∈ Set.Icc (-(2*t0)) (2*t0), lossD2 φ≤0 := by
    intro φ hφ
    unfold lossD2
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num [alpha]) (by positivity))
      (pow_nonneg (hpos φ hφ).le 3)
  have hua : (fun φ : ℝ => 1-alpha/Real.cos (φ/2)) (-(2*t0))=0 := by
    dsimp only
    rw [e2,Real.cos_neg,cos_t0,div_self alpha_pos.ne',sub_self]
  have hub : (fun φ : ℝ => 1-alpha/Real.cos (φ/2)) (2*t0)=0 := by
    dsimp only
    rw [e1,cos_t0,div_self alpha_pos.ne',sub_self]
  have h := norm_integral_mul_exp_le (a:=-(2*t0)) (b:=2*t0) (by linarith)
    (u:=fun φ => 1-alpha/Real.cos (φ/2)) (u':=lossD1) (u'':=lossD2)
    (fun φ hφ => hasDerivAt_loss (hpos φ hφ).ne')
    (fun φ hφ => hasDerivAt_lossD1 (hpos φ hφ).ne') hcont hneg hua hub hκ
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg κ)
  have hs := sin_t0_pos
  have hs1 := sin_t0_lt
  have ha2 : (0:ℝ)<2*alpha := by norm_num [alpha]
  have hq : lossD1 (2*t0)=-(Real.sin t0/(2*alpha)) := by
    unfold lossD1
    rw [e1,cos_t0]
    field_simp [alpha_pos.ne']
  have hq' : lossD1 (-(2*t0))=Real.sin t0/(2*alpha) := by
    unfold lossD1
    rw [e2,Real.sin_neg,Real.cos_neg,cos_t0]
    field_simp [alpha_pos.ne']
  have hqpos : 0<Real.sin t0/(2*alpha) := div_pos hs ha2
  have hqlt : Real.sin t0/(2*alpha)<7/4 := by
    rw [div_lt_iff₀ ha2]
    norm_num [alpha]
    linarith
  rw [hq,hq',abs_neg,abs_of_pos hqpos]
  linarith

/-- The loss `1-1/W` as a complex function. -/
def lossC (φ : ℝ) : ℂ := ((1-(W φ)⁻¹:ℝ):ℂ)

theorem continuous_lossC : Continuous lossC :=
  Complex.continuous_ofReal.comp (continuous_const.sub continuous_W_inv)

theorem periodic_lossC : Function.Periodic lossC (2*π) := by
  intro φ
  simp only [lossC,periodic_W φ]

theorem lossC_outer {φ : ℝ} (h1 : 2*t0≤|φ|) (h2 : |φ|≤π) : lossC φ=0 := by
  rw [lossC,W_outer h1 h2,inv_one,sub_self,Complex.ofReal_zero]

theorem lossC_inner {φ : ℝ} (h : |φ|≤2*t0) :
    lossC φ=((1-alpha/Real.cos (φ/2):ℝ):ℂ) := by
  rw [lossC,W_inner h,inv_div]

theorem norm_coeff_lossC_le {m : ℤ} (hm : m≠0) : ‖coeff lossC m‖≤7/2/(π*(m:ℝ)^2) := by
  have hπ := Real.pi_pos
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm
  have hκ : -(m:ℝ)≠0 := neg_ne_zero.mpr hm'
  rw [coeff_eq_symm_integral periodic_lossC]
  have hF : Continuous (fun φ => Fejer.character (-m) φ*lossC φ) :=
    (Fejer.continuous_character _).mul continuous_lossC
  rw [integral_eq_inner hF (fun φ h1 h2 => by rw [lossC_outer h1 h2,mul_zero])]
  have hcongr : (∫ φ in (-(2*t0))..(2*t0), Fejer.character (-m) φ*lossC φ)=
      ∫ φ in (-(2*t0))..(2*t0),
        ((1-alpha/Real.cos (φ/2):ℝ):ℂ)*Complex.exp (((-(m:ℝ):ℝ):ℂ)*I*(φ:ℂ)) := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [t0_pos])] at hφ
    dsimp only
    rw [lossC_inner (abs_le.mpr ⟨hφ.1,hφ.2⟩),mul_comm]
    congr 1
    unfold Fejer.character
    congr 1
    push_cast
    ring
  rw [hcongr,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h := norm_integral_loss_le hκ
  calc (2*π)⁻¹*‖∫ φ in (-(2*t0))..(2*t0),
        ((1-alpha/Real.cos (φ/2):ℝ):ℂ)*Complex.exp (((-(m:ℝ):ℝ):ℂ)*I*(φ:ℂ))‖
      ≤(2*π)⁻¹*(7/(-(m:ℝ))^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 7/2/(π*(m:ℝ)^2) := by
        field_simp

/-- `1/W` as a complex function. -/
def WinvC (φ : ℝ) : ℂ := (((W φ)⁻¹:ℝ):ℂ)

theorem continuous_WinvC : Continuous WinvC :=
  Complex.continuous_ofReal.comp continuous_W_inv

theorem periodic_WinvC : Function.Periodic WinvC (2*π) := by
  intro φ
  simp only [WinvC,periodic_W φ]

theorem coeff_WinvC_zero : coeff WinvC 0=(g0:ℂ) := by
  rw [coeff_eq_symm_integral periodic_WinvC]
  simp only [neg_zero,Fejer.character_zero,one_mul,WinvC]
  rw [intervalIntegral.integral_ofReal,g0]
  push_cast
  ring

theorem norm_coeff_WinvC_le {m : ℤ} (hm : m≠0) : ‖coeff WinvC m‖≤7/2/(π*(m:ℝ)^2) := by
  have he : WinvC=fun φ => Fejer.character 0 φ-lossC φ := by
    funext φ
    simp only [WinvC,lossC,Fejer.character_zero]
    push_cast
    ring
  rw [he,coeff_sub (Fejer.continuous_character 0) continuous_lossC,coeff_character,if_neg hm,
    zero_sub,norm_neg]
  exact norm_coeff_lossC_le hm

/-- The Gram symbol: Fourier coefficients of `θ ↦ 1/W(Dθ)`. -/
def gram (D : ℕ) (k : ℤ) : ℂ := coeff (fun θ => WinvC ((D:ℝ)*θ)) k

theorem gram_zero {D : ℕ} (hD : 0<D) : gram D 0=(g0:ℂ) := by
  have h := coeff_dilate_dvd continuous_WinvC periodic_WinvC hD 0
  rw [mul_zero] at h
  rw [gram,h,coeff_WinvC_zero]

theorem gram_not_dvd {D : ℕ} (hD : 0<D) {k : ℤ} (hk : ¬(D:ℤ)∣k) : gram D k=0 :=
  coeff_dilate_not_dvd periodic_WinvC hD hk

theorem norm_gram_mul_le {D : ℕ} (hD : 0<D) {m : ℤ} (hm : m≠0) :
    ‖gram D ((D:ℤ)*m)‖≤7/2/(π*(m:ℝ)^2) := by
  rw [gram,coeff_dilate_dvd continuous_WinvC periodic_WinvC hD m]
  exact norm_coeff_WinvC_le hm

end
end Erdos513.PeakWeighted
