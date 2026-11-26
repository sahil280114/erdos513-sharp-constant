/- The threshold angle `t₀=arccos α` of Section 9.1 and the explicit form
of `W`, `V` on the inner arc `|φ|≤2t₀` and on the outer arcs `2t₀≤|φ|≤π`.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedIdentity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Erdos513.PeakWeighted
open Complex
open scoped Real
noncomputable section

/-- `t₀=arccos α`. -/
def t0 : ℝ := Real.arccos alpha

theorem alpha_pos : (0:ℝ)<alpha := by norm_num [alpha]
theorem cap_pos : (0:ℝ)<cap := by norm_num [cap]
theorem cap_eq : cap=6*alpha := by norm_num [cap,alpha]

theorem cos_t0 : Real.cos t0=alpha :=
  Real.cos_arccos (by norm_num [alpha]) (by norm_num [alpha])

theorem sin_t0 : Real.sin t0=Real.sqrt (1-alpha^2) := Real.sin_arccos alpha

theorem t0_pos : 0<t0 := Real.arccos_pos.mpr (by norm_num [alpha])

theorem t0_lt : t0<π/2 := Real.arccos_lt_pi_div_two.mpr alpha_pos

theorem sin_t0_pos : 0<Real.sin t0 :=
  Real.sin_pos_of_pos_of_lt_pi t0_pos (t0_lt.trans (by linarith [Real.pi_pos]))

theorem sin_t0_sq : Real.sin t0^2=1-alpha^2 := by
  rw [sin_t0,Real.sq_sqrt (by norm_num [alpha])]

theorem sin_t0_lt : Real.sin t0<9586/10000 := by
  rw [sin_t0,Real.sqrt_lt' (by norm_num)]
  norm_num [alpha]

/-- `t₀>1.2816` (the paper uses `64089/50000`; this weaker bound suffices with `π<3.1416`). -/
theorem t0_gt : (12816/10000:ℝ)<t0 := by
  by_contra h
  rw [not_lt] at h
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hcos : Real.cos (12816/10000)≤Real.cos t0 :=
    Real.cos_le_cos_of_nonneg_of_le_pi t0_pos.le (by linarith) h
  rw [cos_t0,←Real.sin_pi_div_two_sub] at hcos
  have hy0 : (28915/100000:ℝ)<π/2-12816/10000 := by linarith
  have hy1 : π/2-12816/10000<(2892/10000:ℝ) := by linarith
  have hs := Real.sin_gt_sub_cube (x:=π/2-12816/10000) (by linarith)
  have hcube : (π/2-12816/10000)^3≤(2892/10000:ℝ)^3 :=
    pow_le_pow_left₀ (by linarith) hy1.le 3
  have hnum : alpha<(28915/100000:ℝ)-(2892/10000:ℝ)^3/6 := by norm_num [alpha]
  linarith

theorem alpha_le_cos {φ : ℝ} (h : |φ|≤2*t0) : alpha≤Real.cos (φ/2) := by
  rw [←cos_t0,←Real.cos_abs (φ/2)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (t0_lt.le.trans (by linarith [Real.pi_pos]))
  rw [abs_div,abs_two]
  linarith

theorem cos_le_alpha {φ : ℝ} (h1 : 2*t0≤|φ|) (h2 : |φ|≤π) :
    Real.cos (φ/2)≤alpha ∧ 0≤Real.cos (φ/2) := by
  have habs : |φ/2|=|φ|/2 := by rw [abs_div,abs_two]
  constructor
  · rw [←cos_t0,←Real.cos_abs (φ/2)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi t0_pos.le
    · rw [habs]
      linarith [Real.pi_pos]
    · rw [habs]
      linarith
  · have h3 := abs_le.mp h2
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)

theorem W_inner {φ : ℝ} (h : |φ|≤2*t0) : W φ=Real.cos (φ/2)/alpha := by
  have hc := alpha_le_cos h
  rw [W_eq,abs_of_nonneg (alpha_pos.le.trans hc)]
  exact max_eq_right ((one_le_div alpha_pos).mpr hc)

theorem W_outer {φ : ℝ} (h1 : 2*t0≤|φ|) (h2 : |φ|≤π) : W φ=1 := by
  obtain ⟨hc,h0⟩ := cos_le_alpha h1 h2
  rw [W_eq,abs_of_nonneg h0]
  exact max_eq_left ((div_le_one alpha_pos).mpr hc)

theorem V_outer {φ : ℝ} (h1 : 2*t0≤|φ|) (h2 : |φ|≤π) : V φ=P φ := by
  rw [V,W_outer h1 h2,Complex.ofReal_one,div_one]

theorem V_inner {φ : ℝ} (h : |φ|≤2*t0) :
    V φ=(cap:ℂ)*Complex.exp (((φ/2:ℝ):ℂ)*I) := by
  have hc := alpha_le_cos h
  rw [V,W_inner h,P_eq]
  set c : ℝ := Real.cos (φ/2) with hcdef
  have hcC : (c:ℂ)≠0 := by exact_mod_cast (alpha_pos.trans_le hc).ne'
  have haC : (alpha:ℂ)≠0 := by exact_mod_cast alpha_pos.ne'
  have h6 : (cap:ℂ)=6*(alpha:ℂ) := by
    rw [cap_eq]
    push_cast
    ring
  rw [h6,Complex.ofReal_div,Complex.ofReal_mul]
  push_cast
  field_simp

theorem norm_P_sub_V (φ : ℝ) : ‖P φ-V φ‖=(W φ-1)*cap := by
  have h1 : P φ-V φ=((W φ-1:ℝ):ℂ)*V φ := by
    rw [P_eq_W_mul_V φ]
    push_cast
    ring
  rw [h1,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (one_le_W φ))]
  rcases mul_eq_zero.mp (W_sub_one_mul φ) with h|h
  · rw [h,zero_mul,zero_mul]
  · have hv : ‖V φ‖=cap :=
      (sq_eq_sq₀ (norm_nonneg _) cap_pos.le).mp (by linarith)
    rw [hv]

theorem norm_P_sub_V_inner {φ : ℝ} (h : |φ|≤2*t0) :
    ‖P φ-V φ‖=6*Real.cos (φ/2)-cap := by
  rw [norm_P_sub_V,W_inner h,cap_eq]
  field_simp [alpha_pos.ne']

end
end Erdos513.PeakWeighted
