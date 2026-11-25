/- The radial projection `V=P/W` and the pointwise weighted identity
`|G-P|²=|P-V|²+W|G-V|²+(W-1)(C₁²-|G|²)` of Section 9.1 (refined right tail).
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PlateauBoundaryOperations

namespace Erdos513.PeakWeighted
open Complex
open scoped Real
noncomputable section

/-- `C₁=171/100`. -/
def cap : ℝ := 171/100
/-- `α=C₁/6=57/200`. -/
def alpha : ℝ := 57/200

/-- `P=3(1+e^{iφ})` in the variable `φ=Dθ`. -/
def P (φ : ℝ) : ℂ := 3*(1+Fejer.character 1 φ)
/-- `W=max(1,|P|/C₁)`. -/
def W (φ : ℝ) : ℝ := max 1 (‖P φ‖/cap)
/-- `V=P/W`, the radial projection of `P` to the disc of radius `C₁`. -/
def V (φ : ℝ) : ℂ := P φ/(W φ:ℂ)

/-- The algebraic core of the pointwise identity. -/
theorem identity_core (g v : ℂ) (w c : ℝ) (h : (w-1)*(‖v‖^2-c^2)=0) :
    ‖g-(w:ℂ)*v‖^2=‖(w:ℂ)*v-v‖^2+w*‖g-v‖^2+(w-1)*(c^2-‖g‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    add_zero] at h ⊢
  linear_combination h

theorem one_le_W (φ : ℝ) : 1≤W φ := le_max_left _ _
theorem W_pos (φ : ℝ) : 0<W φ := zero_lt_one.trans_le (one_le_W φ)

theorem P_eq_W_mul_V (φ : ℝ) : P φ=(W φ:ℂ)*V φ := by
  have hW : (W φ:ℂ)≠0 := by exact_mod_cast (W_pos φ).ne'
  rw [V,mul_div_cancel₀ _ hW]

theorem W_sub_one_mul (φ : ℝ) : (W φ-1)*(‖V φ‖^2-cap^2)=0 := by
  by_cases h : ‖P φ‖/cap≤1
  · rw [W,max_eq_left h,sub_self,zero_mul]
  · have hw : W φ=‖P φ‖/cap := max_eq_right (not_le.mp h).le
    have hp : 0<‖P φ‖/cap := zero_lt_one.trans (not_le.mp h)
    have hv : ‖V φ‖=cap := by
      rw [V,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (W_pos φ),hw]
      have hP : ‖P φ‖≠0 := by
        intro h0
        rw [h0,zero_div] at hp
        exact lt_irrefl _ hp
      field_simp
    rw [hv,sub_self,mul_zero]

/-- The pointwise identity of Section 9.1. -/
theorem weighted_identity (g : ℂ) (φ : ℝ) :
    ‖g-P φ‖^2=‖P φ-V φ‖^2+W φ*‖g-V φ‖^2+(W φ-1)*(cap^2-‖g‖^2) := by
  rw [P_eq_W_mul_V φ]
  exact identity_core g (V φ) (W φ) cap (W_sub_one_mul φ)

/-- Under the cap `|G|≤C₁` the last term of the identity is nonnegative. -/
theorem W_mul_sq_le {g : ℂ} (hg : ‖g‖≤cap) (φ : ℝ) :
    W φ*‖g-V φ‖^2≤‖g-P φ‖^2-‖P φ-V φ‖^2 := by
  have h := weighted_identity g φ
  have hc : 0≤cap^2-‖g‖^2 := by
    have := pow_le_pow_left₀ (norm_nonneg g) hg 2
    linarith
  have := mul_nonneg (sub_nonneg.mpr (one_le_W φ)) hc
  linarith

theorem P_eq (φ : ℝ) :
    P φ=((6*Real.cos (φ/2):ℝ):ℂ)*Complex.exp (((φ/2:ℝ):ℂ)*I) := by
  set x : ℝ := φ/2 with hx
  have h2 := Complex.two_cos (x:ℂ)
  have he : Complex.exp ((x:ℂ)*I)*Complex.exp (-(x:ℂ)*I)=1 := by
    rw [←Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero]
  have hd : Fejer.character 1 φ=Complex.exp ((x:ℂ)*I)*Complex.exp ((x:ℂ)*I) := by
    rw [←Complex.exp_add,Fejer.character]
    congr 1
    rw [hx]
    push_cast
    ring
  rw [P,hd,Complex.ofReal_mul,Complex.ofReal_cos]
  push_cast
  linear_combination (-3:ℂ)*he-3*Complex.exp ((x:ℂ)*I)*h2

theorem norm_P (φ : ℝ) : ‖P φ‖=6*|Real.cos (φ/2)| := by
  rw [P_eq,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul]
  norm_num

theorem W_eq (φ : ℝ) : W φ=max 1 (|Real.cos (φ/2)|/alpha) := by
  rw [W,norm_P]
  congr 1
  unfold cap alpha
  ring

theorem continuous_P : Continuous P :=
  continuous_const.mul (continuous_const.add (Fejer.continuous_character 1))

theorem continuous_W : Continuous W :=
  continuous_const.max (continuous_P.norm.div_const _)

theorem continuous_V : Continuous V :=
  continuous_P.div (Complex.continuous_ofReal.comp continuous_W)
    (fun φ => by exact_mod_cast (W_pos φ).ne')

theorem periodic_P : Function.Periodic P (2*π) := by
  intro φ
  simp only [P,Fejer.periodic_character 1 φ]

theorem periodic_W : Function.Periodic W (2*π) := by
  intro φ
  simp only [W,periodic_P φ]

theorem periodic_V : Function.Periodic V (2*π) := by
  intro φ
  simp only [V,periodic_P φ,periodic_W φ]

theorem norm_V_le (φ : ℝ) : ‖V φ‖≤cap := by
  have h := W_sub_one_mul φ
  rcases mul_eq_zero.mp h with h1|h1
  · have hw : W φ=1 := by linarith
    have hle : ‖P φ‖/cap≤1 := hw ▸ le_max_right 1 (‖P φ‖/cap)
    rw [V,hw,Complex.ofReal_one,div_one]
    have hc : (0:ℝ)<cap := by norm_num [cap]
    exact (div_le_one hc).mp hle
  · have hc : (0:ℝ)≤cap := by norm_num [cap]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) hc).mp (by linarith))

end
end Erdos513.PeakWeighted
