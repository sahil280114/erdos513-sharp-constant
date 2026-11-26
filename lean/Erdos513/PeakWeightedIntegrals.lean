/- The two explicit integrals of Section 9.1: the lower bound
`⟨|P-V|²⟩>7679/1000` and the enclosure `α≤g₀=⟨1/W⟩≤107/200`.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedRegions

namespace Erdos513.PeakWeighted
open Complex MeasureTheory
open scoped Real
noncomputable section

theorem hasDerivAt_sin_half (φ : ℝ) :
    HasDerivAt (fun φ : ℝ => Real.sin (φ/2)) (Real.cos (φ/2)*(1/2)) φ :=
  ((hasDerivAt_id' φ).div_const 2).sin

theorem hasDerivAt_cos_half (φ : ℝ) :
    HasDerivAt (fun φ : ℝ => Real.cos (φ/2)) (-Real.sin (φ/2)*(1/2)) φ :=
  ((hasDerivAt_id' φ).div_const 2).cos

theorem integral_inner_sq :
    (∫ φ in (-(2*t0))..(2*t0), (6*Real.cos (φ/2)-cap)^2)=
      4*((18+cap^2)*t0-9*cap*Real.sin t0) := by
  have hderiv : ∀ φ ∈ Set.uIcc (-(2*t0)) (2*t0),
      HasDerivAt (fun φ : ℝ => (18+cap^2)*φ+18*Real.sin φ-24*cap*Real.sin (φ/2))
        ((6*Real.cos (φ/2)-cap)^2) φ := by
    intro φ _
    have h2 := (((hasDerivAt_id' φ).const_mul (18+cap^2)).add
      ((Real.hasDerivAt_sin φ).const_mul 18)).sub ((hasDerivAt_sin_half φ).const_mul (24*cap))
    convert h2 using 1
    have hc := Real.cos_two_mul (φ/2)
    rw [show 2*(φ/2)=φ by ring] at hc
    rw [hc]
    ring
  have hint : IntervalIntegrable (fun φ : ℝ => (6*Real.cos (φ/2)-cap)^2) volume
      (-(2*t0)) (2*t0) :=
    (((continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).sub
      continuous_const).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hs : Real.sin (2*t0)=2*Real.sin t0*alpha := by rw [Real.sin_two_mul,cos_t0]
  have e1 : 2*t0/2=t0 := by ring
  have e2 : -(2*t0)/2=-t0 := by ring
  rw [e1,e2]
  simp only [Real.sin_neg]
  rw [hs,cap_eq]
  ring

/-- `⟨|P-V|²⟩>7.679` in the variable `φ` over one symmetric period. -/
theorem mean_sq_P_sub_V_ge :
    (7679/1000:ℝ)≤(2*π)⁻¹*∫ φ in (-π)..π, ‖P φ-V φ‖^2 := by
  have ht := t0_lt
  have ht0 := t0_pos
  have hcont : Continuous (fun φ => ‖P φ-V φ‖^2) :=
    (continuous_P.sub continuous_V).norm.pow 2
  have hmono : (∫ φ in (-(2*t0))..(2*t0), ‖P φ-V φ‖^2)≤∫ φ in (-π)..π, ‖P φ-V φ‖^2 := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall (fun φ => sq_nonneg _)
    · exact hcont.intervalIntegrable _ _
  have hinner : (∫ φ in (-(2*t0))..(2*t0), ‖P φ-V φ‖^2)=
      ∫ φ in (-(2*t0))..(2*t0), (6*Real.cos (φ/2)-cap)^2 := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith)] at hφ
    dsimp only
    rw [norm_P_sub_V_inner (abs_le.mpr ⟨hφ.1,hφ.2⟩)]
  rw [hinner,integral_inner_sq] at hmono
  have hπ := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  have h1 := t0_gt
  have h2 := sin_t0_lt
  have hX : (120634/10000:ℝ)≤(18+cap^2)*t0-9*cap*Real.sin t0 := by
    unfold cap
    norm_num
    linarith
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith

/-- `g₀=⟨1/W⟩`. -/
def g0 : ℝ := (2*π)⁻¹*∫ φ in (-π)..π, (W φ)⁻¹

theorem continuous_W_inv : Continuous (fun φ => (W φ)⁻¹) :=
  continuous_W.inv₀ (fun φ => (W_pos φ).ne')

theorem W_le (φ : ℝ) : W φ≤1/alpha := by
  rw [W_eq]
  apply max_le
  · rw [le_div_iff₀ alpha_pos]
    norm_num [alpha]
  · exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) alpha_pos.le

theorem alpha_le_W_inv (φ : ℝ) : alpha≤(W φ)⁻¹ := by
  have h := W_le φ
  rw [le_inv_comm₀ alpha_pos (W_pos φ)]
  simpa [one_div] using h

theorem W_inv_le_one (φ : ℝ) : (W φ)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_W φ)

theorem alpha_le_g0 : alpha≤g0 := by
  have hπ0 := Real.pi_pos
  have h : (∫ _φ in (-π)..π, alpha)≤∫ φ in (-π)..π, (W φ)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (continuous_W_inv.intervalIntegrable _ _)
    intro φ _
    exact alpha_le_W_inv φ
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  unfold g0
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith

theorem integral_inner_inv :
    (∫ φ in (-(2*t0))..(2*t0), alpha/Real.cos (φ/2))=
      2*alpha*(Real.log (1+Real.sin t0)-Real.log (1-Real.sin t0)) := by
  have ht0 := t0_pos
  have hpos : ∀ φ ∈ Set.uIcc (-(2*t0)) (2*t0), 0<Real.cos (φ/2) := by
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith)] at hφ
    exact alpha_pos.trans_le (alpha_le_cos (abs_le.mpr ⟨hφ.1,hφ.2⟩))
  have hderiv : ∀ φ ∈ Set.uIcc (-(2*t0)) (2*t0),
      HasDerivAt (fun φ : ℝ => alpha*(Real.log (1+Real.sin (φ/2))-Real.log (1-Real.sin (φ/2))))
        (alpha/Real.cos (φ/2)) φ := by
    intro φ hφ
    have hc := hpos φ hφ
    have hs2 : Real.sin (φ/2)^2+Real.cos (φ/2)^2=1 := Real.sin_sq_add_cos_sq (φ/2)
    have hs1 : Real.sin (φ/2)<1 := by nlinarith
    have hs0 : -1<Real.sin (φ/2) := by nlinarith
    have hne1 : 1+Real.sin (φ/2)≠0 := by
      have : 0<1+Real.sin (φ/2) := by linarith
      exact this.ne'
    have hne2 : 1-Real.sin (φ/2)≠0 := by
      have : 0<1-Real.sin (φ/2) := by linarith
      exact this.ne'
    have h1 := hasDerivAt_sin_half φ
    have hp := (h1.const_add 1).log hne1
    have hm := (h1.const_sub 1).log hne2
    have h2 := (hp.sub hm).const_mul alpha
    convert h2 using 1
    have hprod : (1+Real.sin (φ/2))*(1-Real.sin (φ/2))=Real.cos (φ/2)^2 := by
      linear_combination (-1:ℝ)*hs2
    have hval : Real.cos (φ/2)*(1/2)/(1+Real.sin (φ/2))-
        (-(Real.cos (φ/2)*(1/2)))/(1-Real.sin (φ/2))=1/Real.cos (φ/2) := by
      rw [div_sub_div _ _ hne1 hne2,hprod,div_eq_div_iff (pow_ne_zero 2 hc.ne') hc.ne']
      ring
    rw [hval]
    ring
  have hint : IntervalIntegrable (fun φ : ℝ => alpha/Real.cos (φ/2)) volume
      (-(2*t0)) (2*t0) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div
      (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
    intro φ hφ
    exact (hpos φ hφ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : 2*t0/2=t0 := by ring
  have e2 : -(2*t0)/2=-t0 := by ring
  rw [e1,e2]
  simp only [Real.sin_neg]
  rw [←sub_eq_add_neg,sub_neg_eq_add]
  ring

/-- `log((1+sin t₀)/α)<193/100`, in the symmetric form produced by the integral. -/
theorem log_ratio_le :
    Real.log (1+Real.sin t0)-Real.log (1-Real.sin t0)≤2*(193/100) := by
  have hs := sin_t0_pos
  have hs1 := sin_t0_lt
  have hsq := sin_t0_sq
  have h1 : (0:ℝ)<1+Real.sin t0 := by linarith
  have hm : 1-Real.sin t0=alpha^2/(1+Real.sin t0) := by
    rw [eq_div_iff h1.ne']
    linear_combination (-1:ℝ)*hsq
  have hlogm : Real.log (1-Real.sin t0)=2*Real.log alpha-Real.log (1+Real.sin t0) := by
    rw [hm,Real.log_div (pow_ne_zero 2 alpha_pos.ne') h1.ne',Real.log_pow]
    push_cast
    ring
  have hexp : (1+Real.sin t0)/alpha<Real.exp (193/100) := by
    have hsum := Real.sum_le_exp_of_nonneg (x:=193/100) (by norm_num) 9
    have hval : (68882/10000:ℝ)≤∑ i ∈ Finset.range 9, (193/100:ℝ)^i/(i.factorial:ℝ) := by
      norm_num [Finset.sum_range_succ,Nat.factorial]
    have hlt : (1+Real.sin t0)/alpha<68882/10000 := by
      rw [div_lt_iff₀ alpha_pos]
      norm_num [alpha]
      linarith
    linarith
  have hlog : Real.log ((1+Real.sin t0)/alpha)<193/100 :=
    (Real.log_lt_iff_lt_exp (div_pos h1 alpha_pos)).mpr hexp
  rw [Real.log_div h1.ne' alpha_pos.ne'] at hlog
  rw [hlogm]
  linarith

/-- `g₀≤G₀=107/200`. -/
theorem g0_le : g0≤107/200 := by
  have ht0 := t0_pos
  have ht1 := t0_lt
  have hπ0 := Real.pi_pos
  have hI (a b : ℝ) : IntervalIntegrable (fun φ => (W φ)⁻¹) volume a b :=
    continuous_W_inv.intervalIntegrable a b
  have hsplit : (∫ φ in (-π)..π, (W φ)⁻¹)=(∫ φ in (-π)..(-(2*t0)), (W φ)⁻¹)+
      (∫ φ in (-(2*t0))..(2*t0), (W φ)⁻¹)+∫ φ in (2*t0)..π, (W φ)⁻¹ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  have hleft : (∫ φ in (-π)..(-(2*t0)), (W φ)⁻¹)=π-2*t0 := by
    have h : (∫ φ in (-π)..(-(2*t0)), (W φ)⁻¹)=∫ _φ in (-π)..(-(2*t0)), (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith)] at hφ
      dsimp only
      have habs : |φ|=-φ := abs_of_nonpos (by linarith [hφ.2])
      rw [W_outer (by rw [habs]; linarith [hφ.2]) (by rw [habs]; linarith [hφ.1]),inv_one]
    rw [h,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have hright : (∫ φ in (2*t0)..π, (W φ)⁻¹)=π-2*t0 := by
    have h : (∫ φ in (2*t0)..π, (W φ)⁻¹)=∫ _φ in (2*t0)..π, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro φ hφ
      rw [Set.uIcc_of_le (by linarith)] at hφ
      dsimp only
      have habs : |φ|=φ := abs_of_nonneg (by linarith [hφ.1])
      rw [W_outer (by rw [habs]; exact hφ.1) (by rw [habs]; exact hφ.2),inv_one]
    rw [h,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have hmid : (∫ φ in (-(2*t0))..(2*t0), (W φ)⁻¹)=
      2*alpha*(Real.log (1+Real.sin t0)-Real.log (1-Real.sin t0)) := by
    rw [←integral_inner_inv]
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith)] at hφ
    dsimp only
    rw [W_inner (abs_le.mpr ⟨hφ.1,hφ.2⟩),inv_div]
  have hL := mul_le_mul_of_nonneg_left log_ratio_le (by norm_num [alpha] : (0:ℝ)≤2*alpha)
  have ha : alpha=57/200 := rfl
  have hπ := Real.pi_lt_d4
  have h1 := t0_gt
  unfold g0
  rw [hsplit,hleft,hmid,hright,inv_mul_le_iff₀ (by positivity)]
  rw [ha] at hL ⊢
  linarith

end
end Erdos513.PeakWeighted
