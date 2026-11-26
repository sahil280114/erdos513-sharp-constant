/- Fourier coefficients of the projection `V` of Section 9.1 at the
negative positions `1-m`: the exact exponential integral over the inner arc
gives `|V̂(1-m)|≤3/(π m(m-1))`, hence `≤7/(2π m²)` for `m≥7`.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedParts
import Erdos513.PeakWeightedDilation

namespace Erdos513.PeakWeighted
open Complex MeasureTheory PlateauFourier PlateauBoundaryOperations
open scoped Real
noncomputable section

/-- At an endpoint of the inner arc, `C₁e^{i(μ-1/2)x}=3(e^{i(μ-1)x}+e^{iμx})`. -/
theorem cap_mul_exp_eq (μ : ℂ) {x : ℝ} (hx : Real.cos (x/2)=alpha) :
    (cap:ℂ)*Complex.exp ((μ-1/2)*I*(x:ℂ))=
      3*(Complex.exp ((μ-1)*I*(x:ℂ))+Complex.exp (μ*I*(x:ℂ))) := by
  have h2 := Complex.two_cos ((x:ℂ)/2)
  have hcos : Complex.cos ((x:ℂ)/2)=(alpha:ℂ) := by
    rw [←hx,Complex.ofReal_cos,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [hcos] at h2
  have e1 : Complex.exp ((μ-1)*I*(x:ℂ))=
      Complex.exp ((μ-1/2)*I*(x:ℂ))*Complex.exp (-((x:ℂ)/2)*I) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  have e2 : Complex.exp (μ*I*(x:ℂ))=
      Complex.exp ((μ-1/2)*I*(x:ℂ))*Complex.exp ((x:ℂ)/2*I) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  have h6 : (cap:ℂ)=6*(alpha:ℂ) := by
    rw [cap_eq]
    push_cast
    ring
  rw [e1,e2,h6]
  linear_combination (3*Complex.exp ((μ-1/2)*I*(x:ℂ)))*h2

theorem norm_exp_mul_I_mul {ν : ℂ} (hν : ν.im=0) (x : ℝ) :
    ‖Complex.exp (ν*I*(x:ℂ))‖=1 := by
  rw [Complex.norm_exp]
  simp [hν]

theorem norm_integral_inner_PV_le {m : ℤ} (hm : 2≤m) :
    ‖∫ φ in (-(2*t0))..(2*t0),
      (3*Complex.exp (((m:ℂ)-1)*I*(φ:ℂ))+3*Complex.exp ((m:ℂ)*I*(φ:ℂ))-
        (cap:ℂ)*Complex.exp (((m:ℂ)-1/2)*I*(φ:ℂ)))‖≤6/((m:ℝ)*((m:ℝ)-1)) := by
  have hm2 : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  set μ : ℂ := (m:ℂ) with hμ
  have hre : μ.re=(m:ℝ) := by simp [hμ]
  have him : μ.im=0 := by simp [hμ]
  have hμ1 : μ-1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re,hre,Complex.one_re,Complex.zero_re] at this
    linarith
  have hμ0 : μ≠0 := by
    intro h
    have := congrArg Complex.re h
    simp only [hre,Complex.zero_re] at this
    linarith
  have hμ2 : μ-1/2≠0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re,hre,Complex.zero_re] at this
    norm_num at this
    linarith
  have hc1 : (μ-1)*I≠0 := mul_ne_zero hμ1 I_ne_zero
  have hc2 : μ*I≠0 := mul_ne_zero hμ0 I_ne_zero
  have hc3 : (μ-1/2)*I≠0 := mul_ne_zero hμ2 I_ne_zero
  have hcont (c : ℂ) : Continuous (fun φ : ℝ => Complex.exp (c*(φ:ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hi1 : IntervalIntegrable (fun φ : ℝ => 3*Complex.exp ((μ-1)*I*(φ:ℂ))) volume
      (-(2*t0)) (2*t0) := (continuous_const.mul (hcont _)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun φ : ℝ => 3*Complex.exp (μ*I*(φ:ℂ))) volume
      (-(2*t0)) (2*t0) := (continuous_const.mul (hcont _)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun φ : ℝ => (cap:ℂ)*Complex.exp ((μ-1/2)*I*(φ:ℂ))) volume
      (-(2*t0)) (2*t0) := (continuous_const.mul (hcont _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi1.add hi2) hi3,intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_exp_mul_complex hc1,
    integral_exp_mul_complex hc2,integral_exp_mul_complex hc3]
  have hb := cap_mul_exp_eq μ (x:=2*t0) (by rw [show 2*t0/2=t0 by ring]; exact cos_t0)
  have ha := cap_mul_exp_eq μ (x:=-(2*t0))
    (by rw [show -(2*t0)/2=-t0 by ring,Real.cos_neg]; exact cos_t0)
  have key : 3*((Complex.exp ((μ-1)*I*((2*t0:ℝ):ℂ))-Complex.exp ((μ-1)*I*((-(2*t0):ℝ):ℂ)))/
        ((μ-1)*I))+
      3*((Complex.exp (μ*I*((2*t0:ℝ):ℂ))-Complex.exp (μ*I*((-(2*t0):ℝ):ℂ)))/(μ*I))-
      (cap:ℂ)*((Complex.exp ((μ-1/2)*I*((2*t0:ℝ):ℂ))-
        Complex.exp ((μ-1/2)*I*((-(2*t0):ℝ):ℂ)))/((μ-1/2)*I))=
      (3*(Complex.exp ((μ-1)*I*((2*t0:ℝ):ℂ))-Complex.exp ((μ-1)*I*((-(2*t0):ℝ):ℂ)))*
          (1/(μ-1)-1/(μ-1/2))-
        3*(Complex.exp (μ*I*((2*t0:ℝ):ℂ))-Complex.exp (μ*I*((-(2*t0):ℝ):ℂ)))*
          (1/(μ-1/2)-1/μ))/I := by
    simp only [←div_div]
    linear_combination (-(1/(μ-1/2)/I))*hb+(1/(μ-1/2)/I)*ha
  rw [key,norm_div,Complex.norm_I,div_one]
  have hp : (1/(μ-1)-1/(μ-1/2):ℂ)=((1/((m:ℝ)-1)-1/((m:ℝ)-1/2):ℝ):ℂ) := by
    rw [hμ]
    push_cast
    ring
  have hq : (1/(μ-1/2)-1/μ:ℂ)=((1/((m:ℝ)-1/2)-1/(m:ℝ):ℝ):ℂ) := by
    rw [hμ]
    push_cast
    ring
  have hp0 : 0≤1/((m:ℝ)-1)-1/((m:ℝ)-1/2) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hq0 : 0≤1/((m:ℝ)-1/2)-1/(m:ℝ) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hμ1im : (μ-1).im=0 := by simp [him]
  have hn1 : ‖Complex.exp ((μ-1)*I*((2*t0:ℝ):ℂ))-Complex.exp ((μ-1)*I*((-(2*t0):ℝ):ℂ))‖≤2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_mul_I_mul hμ1im,norm_exp_mul_I_mul hμ1im]
    norm_num
  have hn2 : ‖Complex.exp (μ*I*((2*t0:ℝ):ℂ))-Complex.exp (μ*I*((-(2*t0):ℝ):ℂ))‖≤2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_mul_I_mul him,norm_exp_mul_I_mul him]
    norm_num
  have h3 : ‖(3:ℂ)‖=3 := by norm_num
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_mul,h3,hp,hq,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp0,abs_of_nonneg hq0]
  have hA := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn1 (by norm_num : (0:ℝ)≤3)) hp0
  have hB := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn2 (by norm_num : (0:ℝ)≤3)) hq0
  have hsum : 3*2*(1/((m:ℝ)-1)-1/((m:ℝ)-1/2))+3*2*(1/((m:ℝ)-1/2)-1/(m:ℝ))=
      6/((m:ℝ)*((m:ℝ)-1)) := by
    have h1 : (m:ℝ)-1≠0 := by
      have : 0<(m:ℝ)-1 := by linarith
      exact this.ne'
    have h0 : (m:ℝ)≠0 := by
      have : 0<(m:ℝ) := by linarith
      exact this.ne'
    field_simp
    ring
  linarith

theorem coeff_P_of_neg {n : ℤ} (hn : n<0) : coeff P n=0 := by
  have hP : P=fun φ => 3*(Fejer.character 0 φ+Fejer.character 1 φ) := by
    funext φ
    simp [P]
  have h0 : n≠0 := by omega
  have h1 : n≠1 := by omega
  rw [hP,coeff_const_mul,coeff_add (Fejer.continuous_character 0) (Fejer.continuous_character 1),
    coeff_character,coeff_character,if_neg h0,if_neg h1]
  ring

/-- `|V̂(1-m)|≤3/(π m(m-1))` for `m≥2`. -/
theorem norm_coeff_V_le {m : ℤ} (hm : 2≤m) :
    ‖coeff V (1-m)‖≤3/(π*((m:ℝ)*((m:ℝ)-1))) := by
  have hπ := Real.pi_pos
  have hm2 : (2:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hsub : coeff (fun φ => P φ-V φ) (1-m)=-coeff V (1-m) := by
    rw [coeff_sub continuous_P continuous_V,coeff_P_of_neg (by omega),zero_sub]
  have hnorm : ‖coeff V (1-m)‖=‖coeff (fun φ => P φ-V φ) (1-m)‖ := by
    rw [hsub,norm_neg]
  have hper : Function.Periodic (fun φ => P φ-V φ) (2*π) := by
    intro φ
    simp only [periodic_P φ,periodic_V φ]
  have hF : Continuous (fun φ => Fejer.character (-(1-m)) φ*(P φ-V φ)) :=
    (Fejer.continuous_character _).mul (continuous_P.sub continuous_V)
  rw [hnorm,coeff_eq_symm_integral hper,
    integral_eq_inner hF (fun φ h1 h2 => by rw [V_outer h1 h2,sub_self,mul_zero])]
  have hcongr : (∫ φ in (-(2*t0))..(2*t0), Fejer.character (-(1-m)) φ*(P φ-V φ))=
      ∫ φ in (-(2*t0))..(2*t0),
        (3*Complex.exp (((m:ℂ)-1)*I*(φ:ℂ))+3*Complex.exp ((m:ℂ)*I*(φ:ℂ))-
          (cap:ℂ)*Complex.exp (((m:ℂ)-1/2)*I*(φ:ℂ))) := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [t0_pos])] at hφ
    dsimp only
    rw [V_inner (abs_le.mpr ⟨hφ.1,hφ.2⟩),P]
    unfold Fejer.character
    have e1 : Complex.exp (((-(1-m):ℤ):ℂ)*(φ:ℂ)*I)=Complex.exp (((m:ℂ)-1)*I*(φ:ℂ)) := by
      congr 1
      push_cast
      ring
    have e2 : Complex.exp (((m:ℂ)-1)*I*(φ:ℂ))*Complex.exp (((1:ℤ):ℂ)*(φ:ℂ)*I)=
        Complex.exp ((m:ℂ)*I*(φ:ℂ)) := by
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    have e3 : Complex.exp (((m:ℂ)-1)*I*(φ:ℂ))*Complex.exp (((φ/2:ℝ):ℂ)*I)=
        Complex.exp (((m:ℂ)-1/2)*I*(φ:ℂ)) := by
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e1]
    linear_combination 3*e2-(cap:ℂ)*e3
  rw [hcongr,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hmm : 0<(m:ℝ)*((m:ℝ)-1) := mul_pos (by linarith) (by linarith)
  calc (2*π)⁻¹*‖∫ φ in (-(2*t0))..(2*t0),
        (3*Complex.exp (((m:ℂ)-1)*I*(φ:ℂ))+3*Complex.exp ((m:ℂ)*I*(φ:ℂ))-
          (cap:ℂ)*Complex.exp (((m:ℂ)-1/2)*I*(φ:ℂ)))‖
      ≤(2*π)⁻¹*(6/((m:ℝ)*((m:ℝ)-1))) :=
        mul_le_mul_of_nonneg_left (norm_integral_inner_PV_le hm) (by positivity)
    _ = 3/(π*((m:ℝ)*((m:ℝ)-1))) := by
        field_simp
        ring

/-- For `m≥7` the bound is at most the paper's `7/(2π m²)`. -/
theorem norm_coeff_V_le' {m : ℤ} (hm : 7≤m) : ‖coeff V (1-m)‖≤7/2/(π*(m:ℝ)^2) := by
  have hπ := Real.pi_pos
  have hm7 : (7:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ)<(m:ℝ) := by linarith
  have hmm : 0<(m:ℝ)*((m:ℝ)-1) := mul_pos hm0 (by linarith)
  refine (norm_coeff_V_le (by omega)).trans ?_
  rw [div_le_div_iff₀ (mul_pos hπ hmm) (mul_pos hπ (pow_pos hm0 2))]
  nlinarith [mul_nonneg (mul_pos hπ hm0).le (sub_nonneg.mpr hm7)]

theorem coeff_V_dilate_not_dvd {D : ℕ} (hD : 0<D) {k : ℤ} (hk : ¬(D:ℤ)∣k) :
    coeff (fun θ => V ((D:ℝ)*θ)) k=0 :=
  coeff_dilate_not_dvd periodic_V hD hk

theorem norm_coeff_V_dilate_le {D : ℕ} (hD : 0<D) {m : ℤ} (hm : 7≤m) :
    ‖coeff (fun θ => V ((D:ℝ)*θ)) ((D:ℤ)*(1-m))‖≤7/2/(π*(m:ℝ)^2) := by
  rw [coeff_dilate_dvd continuous_V periodic_V hD (1-m)]
  exact norm_coeff_V_le' hm

end
end Erdos513.PeakWeighted
