/- Exact derivatives for the rational angular parametrization used by A/K.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticRows
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Erdos513.ArithmeticChiDerivatives
open ArithmeticRows
noncomputable section

theorem denominator_ne (t : ℝ) : (1+(t:ℂ)^2)≠0 := by
  have h : (0:ℝ)<1+t^2 := by positivity
  exact_mod_cast h.ne'

theorem chi_formula (t : ℝ) : chi t=(1-(t:ℂ)^2+2*(t:ℂ)*Complex.I)/(1+(t:ℂ)^2) := by
  have h : (1+t^2:ℝ)≠0 := by positivity
  have he : (1+(t:ℂ)^2)=((1+t^2:ℝ):ℂ) := by push_cast; rfl
  rw [he]
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    simp [chi,←Complex.ofReal_pow]
  · rw [Complex.div_ofReal_im]
    simp [chi,←Complex.ofReal_pow]

def logarithmic (n : ℕ) (t : ℝ) : ℂ := 2*(n:ℂ)*Complex.I/(1+(t:ℂ)^2)
def logarithmicDeriv (n : ℕ) (t : ℝ) : ℂ := -4*(n:ℂ)*(t:ℂ)*Complex.I/(1+(t:ℂ)^2)^2

theorem hasDerivAt_chi (t : ℝ) : HasDerivAt chi (logarithmic 1 t*chi t) t := by
  have hi := (hasDerivAt_id t).ofReal_comp
  have h := (((hi.pow 2).const_sub 1).add ((hi.const_mul 2).mul_const Complex.I)).div
    ((hi.pow 2).const_add 1) (denominator_ne t)
  convert h using 1
  · ext s
    exact chi_formula s
  · simp only [logarithmic,chi_formula,Nat.cast_one,mul_one]
    field_simp
    simp
    ring_nf
    simp [Complex.I_sq]
    ring

theorem hasDerivAt_chi_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => chi s^n) (logarithmic n t*chi t^n) t := by
  have h := (hasDerivAt_chi t).pow n
  convert h using 1
  cases n with
  | zero => simp [logarithmic]
  | succ n => simp [logarithmic,pow_succ]; ring

theorem hasDerivAt_logarithmic (n : ℕ) (t : ℝ) :
    HasDerivAt (logarithmic n) (logarithmicDeriv n t) t := by
  have hi := (hasDerivAt_id t).ofReal_comp
  have h := (hasDerivAt_const t (2*(n:ℂ)*Complex.I)).div
    ((hi.pow 2).const_add 1) (denominator_ne t)
  convert h using 1
  · rfl
  · simp [logarithmicDeriv]
    ring

def phaseDeriv (n : ℕ) (t : ℝ) : ℂ := logarithmic n t*chi t^n
def phaseSecond (n : ℕ) (t : ℝ) : ℂ :=
  (logarithmicDeriv n t+logarithmic n t^2)*chi t^n

theorem hasDerivAt_phaseDeriv (n : ℕ) (t : ℝ) :
    HasDerivAt (phaseDeriv n) (phaseSecond n t) t := by
  have h := (hasDerivAt_logarithmic n t).mul (hasDerivAt_chi_pow n t)
  convert h using 1
  · rfl
  · dsimp [phaseSecond]
    ring

theorem norm_logarithmic (n : ℕ) (t : ℝ) :
    ‖logarithmic n t‖=2*(n:ℝ)/(1+t^2) := by
  have he : (1+(t:ℂ)^2)=((1+t^2:ℝ):ℂ) := by push_cast; rfl
  have hd : ‖1+(t:ℂ)^2‖=1+t^2 := by
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<1+t^2)]
  simp only [logarithmic,Complex.norm_div,Complex.norm_mul,Complex.norm_ofNat,
    Complex.norm_natCast,Complex.norm_I,mul_one,hd]

theorem norm_logarithmicDeriv (n : ℕ) (t : ℝ) :
    ‖logarithmicDeriv n t‖=4*(n:ℝ)*|t|/(1+t^2)^2 := by
  have he : (1+(t:ℂ)^2)=((1+t^2:ℝ):ℂ) := by push_cast; rfl
  have hd : ‖1+(t:ℂ)^2‖=1+t^2 := by
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<1+t^2)]
  simp only [logarithmicDeriv,Complex.norm_div,Complex.norm_mul,Complex.norm_pow,norm_neg,
    Complex.norm_ofNat,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,hd]

/-- The exact angular second-derivative allowance used by Table K. -/
theorem norm_phaseSecond_le (n : ℕ) {a t : ℝ}
    (ha : 0≤a) (hat : a≤t) (ht : t∈Set.Icc (633/1000) (87/125)) :
    ‖phaseSecond (2*n) t‖≤(n:ℝ)^2*(4/(1+a^2))^2+3*(n:ℝ) := by
  have ht0 : 0≤t := ha.trans hat
  have hden : (7/5:ℝ)≤1+t^2 := by nlinarith [ht.1]
  have hratio : 8*t/(1+t^2)^2≤3 := by
    apply (div_le_iff₀ (sq_pos_of_pos (by positivity : (0:ℝ)<1+t^2))).mpr
    nlinarith [ht.2,sq_nonneg (1+t^2-7/5)]
  have hfirst : 4*(n:ℝ)/(1+t^2)≤4*(n:ℝ)/(1+a^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hsq : (4*(n:ℝ)/(1+t^2))^2≤(4*(n:ℝ)/(1+a^2))^2 := by
    gcongr
  have hder : 8*(n:ℝ)*t/(1+t^2)^2≤3*(n:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg n : (0:ℝ)≤n)
    convert h using 1 <;> ring
  rw [phaseSecond,norm_mul,norm_pow,norm_chi,one_pow,mul_one]
  calc
    _ ≤ ‖logarithmicDeriv (2*n) t‖+‖logarithmic (2*n) t‖^2 := by
      have h := norm_add_le (logarithmicDeriv (2*n) t) ((logarithmic (2*n) t)^2)
      rw [Complex.norm_pow] at h
      exact h
    _ = 8*(n:ℝ)*t/(1+t^2)^2+(4*(n:ℝ)/(1+t^2))^2 := by
      rw [norm_logarithmicDeriv,norm_logarithmic,abs_of_nonneg ht0]
      push_cast
      ring
    _ ≤ 3*(n:ℝ)+(4*(n:ℝ)/(1+a^2))^2 := add_le_add hder hsq
    _ = _ := by ring

theorem continuous_chi : Continuous chi := continuous_iff_continuousAt.mpr
  (fun t => (hasDerivAt_chi t).continuousAt)

theorem continuous_phaseSecond (n : ℕ) : Continuous (phaseSecond n) := by
  have hden : ∀ t : ℝ,1+(t:ℂ)^2≠0 := denominator_ne
  have hden2 : ∀ t : ℝ,(1+(t:ℂ)^2)^2≠0 := fun t => pow_ne_zero 2 (hden t)
  have hchi := continuous_chi
  unfold phaseSecond logarithmicDeriv logarithmic
  fun_prop

end
end Erdos513.ArithmeticChiDerivatives
