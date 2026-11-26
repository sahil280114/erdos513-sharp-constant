/- The closed form of the two-point tail sum `S(Y,c)` of Section 9.1 as an
actual series, and the monotonicity of `U ↦ (T-U²)S(U,c)` and of the tail
bound `B(U,c;T)` on `[0,Y]` when `2Y²≤T`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakTailDefs
import Erdos513.PlateauFourierExpansion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Erdos513.PeakRadial
open PeakTailDefs
noncomputable section

/-- The doubled-angle geometric series:
`Σ_{m≥0} x^m cos((2m+3)θ)=(cos 3θ-x cos θ)/(1-2x cos 2θ+x²)` for `0≤x<1`. -/
theorem hasSum_cos_odd {x : ℝ} (hx0 : 0≤x) (hx1 : x<1) (θ : ℝ) :
    HasSum (fun m : ℕ => x^m*Real.cos ((2*(m:ℝ)+3)*θ))
      ((Real.cos (3*θ)-x*Real.cos θ)/(1-2*x*Real.cos (2*θ)+x^2)) := by
  have hDpos : 0<1-2*x*Real.cos (2*θ)+x^2 := by
    have h2 : 0<(1-x)^2 := pow_pos (sub_pos.mpr hx1) 2
    have h3 : 0≤x*(1-Real.cos (2*θ)) := mul_nonneg hx0 (sub_nonneg.mpr (Real.cos_le_one _))
    nlinarith
  generalize hw : Complex.exp ((θ:ℂ)*Complex.I)=w
  have hre (k : ℕ) : (w^k).re=Real.cos ((k:ℝ)*θ) := by
    rw [←hw,←Complex.exp_nat_mul,
      show (k:ℂ)*((θ:ℂ)*Complex.I)=(((k:ℝ)*θ:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hnorm : ‖w‖=1 := by
    rw [←hw]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hconj : w*(starRingEnd ℂ) w=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hnorm]
    norm_num
  have hqn : ‖(x:ℂ)*w^2‖<1 := by
    rw [norm_mul,norm_pow,hnorm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hx0]
    exact hx1
  have hq1 : 1-(x:ℂ)*w^2≠0 := by
    intro h
    have h' : (x:ℂ)*w^2=1 := by linear_combination -h
    rw [h',norm_one] at hqn
    exact lt_irrefl _ hqn
  have hcos2 : w^2+(starRingEnd ℂ) w^2=((2*Real.cos (2*θ):ℝ):ℂ) := by
    rw [←map_pow,Complex.add_conj,hre 2]
    norm_num
  have hterm (m : ℕ) : (w^3*((x:ℂ)*w^2)^m).re=x^m*Real.cos ((2*(m:ℝ)+3)*θ) := by
    rw [show w^3*((x:ℂ)*w^2)^m=((x^m:ℝ):ℂ)*w^(2*m+3) by push_cast; ring,
      Complex.re_ofReal_mul,hre]
    congr 2
    push_cast
    ring
  have hnum : (w^3-(x:ℂ)*w).re=Real.cos (3*θ)-x*Real.cos θ := by
    have h1 := hre 1
    rw [pow_one] at h1
    rw [Complex.sub_re,Complex.re_ofReal_mul,hre 3,h1]
    norm_num
  have hgeo := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hqn).mul_left (w^3))
  generalize hD : 1-2*x*Real.cos (2*θ)+x^2=D at hDpos ⊢
  have hDC : (D:ℂ)≠0 := by exact_mod_cast hDpos.ne'
  have hc : (D:ℂ)=1-(x:ℂ)*(w^2+(starRingEnd ℂ) w^2)+(x:ℂ)^2 := by
    rw [hcos2,←hD]
    push_cast
    ring
  have hkey : w^3*(D:ℂ)=(w^3-(x:ℂ)*w)*(1-(x:ℂ)*w^2) := by
    rw [hc]
    linear_combination (-(x:ℂ)*w*(w*(starRingEnd ℂ) w+1))*hconj
  have hval : w^3*(1-(x:ℂ)*w^2)⁻¹=(w^3-(x:ℂ)*w)/(D:ℂ) := by
    rw [eq_div_iff hDC]
    calc w^3*(1-(x:ℂ)*w^2)⁻¹*(D:ℂ)=(w^3*(D:ℂ))*(1-(x:ℂ)*w^2)⁻¹ := by ring
      _=w^3-(x:ℂ)*w := by rw [hkey,mul_assoc,mul_inv_cancel₀ hq1,mul_one]
  rw [hval,Complex.div_ofReal_re,hnum] at hgeo
  simp only [hterm] at hgeo
  exact hgeo

/-- The closed form of `S` split into its two fractions. -/
theorem S_eq_aux (Y c : ℝ) :
    Y^2/2*(1-Y^2)⁻¹+Y^2/2*((4*(2*c^2-1)^3-3*(2*c^2-1)-Y^2*(2*c^2-1))/
      (1-2*Y^2*(2*(2*c^2-1)^2-1)+Y^4))=S Y c := by
  unfold S
  rw [←div_eq_mul_inv,div_div,div_mul_div_comm]

/-- **The series identity for `S`** (Section 9.1): for `0≤Y<1`,
`S(Y,cos(θ/2))=Σ_{j≥1} Y^{2j} cos²((j+1/2)θ)`, with `j=m+1`. -/
theorem hasSum_S {Y : ℝ} (hY0 : 0≤Y) (hY1 : Y<1) (θ : ℝ) :
    HasSum (fun m : ℕ => Y^(2*(m+1))*Real.cos (((m:ℝ)+1+1/2)*θ)^2)
      (S Y (Real.cos (θ/2))) := by
  have hx0 : 0≤Y^2 := sq_nonneg Y
  have hx1 : Y^2<1 := pow_lt_one₀ hY0 hY1 (by norm_num)
  have h1 := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (Y^2/2)
  have h2 := (hasSum_cos_odd hx0 hx1 θ).mul_left (Y^2/2)
  have h := h1.add h2
  have hc : Real.cos θ=2*Real.cos (θ/2)^2-1 := by
    rw [←Real.cos_two_mul]
    congr 1
    ring
  have hval : Y^2/2*(1-Y^2)⁻¹+Y^2/2*((Real.cos (3*θ)-Y^2*Real.cos θ)/
      (1-2*Y^2*Real.cos (2*θ)+(Y^2)^2))=S Y (Real.cos (θ/2)) := by
    rw [Real.cos_three_mul,Real.cos_two_mul,hc,show (Y^2)^2=Y^4 by ring]
    exact S_eq_aux Y (Real.cos (θ/2))
  rw [hval] at h
  refine h.congr_fun (fun m => ?_)
  have hd : 2*(((m:ℝ)+1+1/2)*θ)=(2*(m:ℝ)+3)*θ := by ring
  rw [Real.cos_sq,hd]
  ring

/-- Every `c∈[-1,1]` is `cos(θ/2)` for some `θ`. -/
theorem exists_angle {c : ℝ} (hc : c∈Set.Icc (-1:ℝ) 1) : ∃ θ : ℝ, Real.cos (θ/2)=c := by
  refine ⟨2*Real.arccos c,?_⟩
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  exact Real.cos_arccos hc.1 hc.2

theorem S_nonneg {Y c : ℝ} (hY0 : 0≤Y) (hY1 : Y<1) (hc : c∈Set.Icc (-1:ℝ) 1) :
    0≤S Y c := by
  obtain ⟨θ,rfl⟩ := exists_angle hc
  exact HasSum.nonneg (fun m => mul_nonneg (pow_nonneg hY0 _) (sq_nonneg _))
    (hasSum_S hY0 hY1 θ)

/-- Each `(T-U²)U^{2j}`, `j≥1`, is increasing in `U²` while `2U²≤T`. -/
theorem budget_term_mono {a b T : ℝ} (ha : 0≤a) (hab : a≤b) (hT : 2*b≤T) (m : ℕ) :
    (T-a)*a^(m+1)≤(T-b)*b^(m+1) := by
  have hb : 0≤b := ha.trans hab
  have h0 : 0≤(b-a)*(T-a-b) := mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  have h1 : (T-a)*a≤(T-b)*b := by nlinarith
  have h2 : a^m≤b^m := pow_le_pow_left₀ ha hab m
  have h3 : 0≤(T-b)*b := mul_nonneg (by linarith) hb
  calc (T-a)*a^(m+1)=(T-a)*a*a^m := by ring
    _≤(T-b)*b*a^m := mul_le_mul_of_nonneg_right h1 (pow_nonneg ha m)
    _≤(T-b)*b*b^m := mul_le_mul_of_nonneg_left h2 h3
    _=(T-b)*b^(m+1) := by ring

/-- **Monotonicity** (Section 9.1): `U ↦ (T-U²)S(U,c)` is increasing on `[0,Y]`
when `2Y²≤T` and `Y<1`. -/
theorem budget_mul_S_mono {U Y T c : ℝ} (hU : 0≤U) (hUY : U≤Y) (hY1 : Y<1)
    (hT : 2*Y^2≤T) (hc : c∈Set.Icc (-1:ℝ) 1) : (T-U^2)*S U c≤(T-Y^2)*S Y c := by
  obtain ⟨θ,rfl⟩ := exists_angle hc
  have hY0 : 0≤Y := hU.trans hUY
  have h1 := (hasSum_S hU (hUY.trans_lt hY1) θ).mul_left (T-U^2)
  have h2 := (hasSum_S hY0 hY1 θ).mul_left (T-Y^2)
  refine hasSum_le (fun m => ?_) h1 h2
  have hsq : U^2≤Y^2 := pow_le_pow_left₀ hU hUY 2
  have ht := budget_term_mono (sq_nonneg U) hsq hT m
  have hw : 0≤Real.cos (((m:ℝ)+1+1/2)*θ)^2 := sq_nonneg _
  calc (T-U^2)*(U^(2*(m+1))*Real.cos (((m:ℝ)+1+1/2)*θ)^2)
      =(T-U^2)*(U^2)^(m+1)*Real.cos (((m:ℝ)+1+1/2)*θ)^2 := by ring
    _≤(T-Y^2)*(Y^2)^(m+1)*Real.cos (((m:ℝ)+1+1/2)*θ)^2 :=
      mul_le_mul_of_nonneg_right ht hw
    _=(T-Y^2)*(Y^(2*(m+1))*Real.cos (((m:ℝ)+1+1/2)*θ)^2) := by ring

theorem B_nonneg (U c T : ℝ) : 0≤B U c T := Real.sqrt_nonneg _

/-- The tail bound `B(U,c;T)` is increasing in `U∈[0,Y]` and in the budget `T`,
provided `2Y²≤T'` and `Y<1`. -/
theorem B_mono {U Y T T' c : ℝ} (hU : 0≤U) (hUY : U≤Y) (hY1 : Y<1) (hTT' : T≤T')
    (hT : 2*Y^2≤T') (hc : c∈Set.Icc (-1:ℝ) 1) : B U c T≤B Y c T' := by
  unfold B
  apply Real.sqrt_le_sqrt
  have hS := S_nonneg hU (hUY.trans_lt hY1) hc
  calc (T-U^2)*S U c≤(T'-U^2)*S U c := mul_le_mul_of_nonneg_right (by linarith) hS
    _≤(T'-Y^2)*S Y c := budget_mul_S_mono hU hUY hY1 hT hc

/-- A rational certificate for an upper bound of `B`: compare squares. -/
theorem B_le_of_sq_le {U c T b : ℝ} (hb : 0≤b) (h : (T-U^2)*S U c≤b^2) : B U c T≤b := by
  unfold B
  calc Real.sqrt ((T-U^2)*S U c)≤Real.sqrt (b^2) := Real.sqrt_le_sqrt h
    _=b := Real.sqrt_sq hb

end
end Erdos513.PeakRadial
