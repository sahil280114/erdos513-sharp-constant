/- Directed rational ingredients of the Section 10 prune tests: an upward
square root at scale `2^-40` and a lower bound of `cos(πt)` at a rational `t`,
both evaluable by the kernel and both proved sound.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8.2 and 10 (tex 575). Reused Lean foundations:
Tejasvi Singh Tomar (Apache-2.0; integer square root and Taylor enclosure
kernel). Prepared with AI assistance. -/
import Erdos513.SurrogateNormsPhaseCertificates

namespace Erdos513.DropPrune
open Certificates.IntervalKernel SurrogateSamples

/-- Scale `2^40` of the upward rational square roots. -/
def sqrtScale : ℕ := 2^40

/-- An upper bound of `√q`, a multiple of `2^-40`, for a rational `q≥0`. -/
def sqrtUpQ (q : ℚ) : ℚ :=
  (sqrtUp (q.num.toNat*sqrtScale^2/q.den+1):ℚ)/(sqrtScale:ℚ)

theorem sqrtUpQ_nonneg (q : ℚ) : 0≤sqrtUpQ q := by
  unfold sqrtUpQ
  positivity

theorem le_sqrtUpQ_sq {q : ℚ} (hq : 0≤q) : q≤(sqrtUpQ q)^2 := by
  have hd : 0<q.den := q.den_pos
  have hnum : (q.num.toNat:ℤ)=q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hq' : q=(q.num.toNat:ℚ)/(q.den:ℚ) := by
    conv_lhs => rw [←Rat.num_div_den q,←hnum,Int.cast_natCast]
  have h1 : q.num.toNat*sqrtScale^2<(q.num.toNat*sqrtScale^2/q.den+1)*q.den :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have h2 := sqrtUp_spec (q.num.toNat*sqrtScale^2/q.den+1)
  have h3 : q.num.toNat*sqrtScale^2≤
      sqrtUp (q.num.toNat*sqrtScale^2/q.den+1)^2*q.den := by
    calc q.num.toNat*sqrtScale^2≤(q.num.toNat*sqrtScale^2/q.den+1)*q.den := h1.le
      _ ≤ sqrtUp (q.num.toNat*sqrtScale^2/q.den+1)*
          sqrtUp (q.num.toNat*sqrtScale^2/q.den+1)*q.den := Nat.mul_le_mul_right q.den h2
      _ = _ := by ring
  have hS : (0:ℚ)<(sqrtScale:ℚ) := by norm_num [sqrtScale]
  have hdq : (0:ℚ)<(q.den:ℚ) := by exact_mod_cast hd
  unfold sqrtUpQ
  rw [div_pow]
  conv_lhs => rw [hq']
  rw [div_le_div_iff₀ hdq (pow_pos hS 2)]
  exact_mod_cast h3

/-- Soundness of the upward root. -/
theorem sqrt_le_sqrtUpQ {q : ℚ} (hq : 0≤q) : Real.sqrt (q:ℝ)≤(sqrtUpQ q:ℝ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by exact_mod_cast sqrtUpQ_nonneg q,?_⟩
  exact_mod_cast le_sqrtUpQ_sq hq

/-- A rational lower bound of `cos(πt)`: the real part of the directed Taylor
enclosure of `exp(iπt)` (degree below 24, scale `2^-40`, 20-digit `π`) minus
its certified error. -/
def cosPiLower (t : ℚ) : ℚ := (phasePoint 40 24 t).1-phaseError 40 24 t

/-- Validity range `2|πt|≤25` of that Taylor enclosure. -/
def cosPiValid (t : ℚ) : Bool :=
  decide (2*|(piApprox*t).num|≤((24+1:ℕ):ℤ)*(piApprox*t).den)

/-- Soundness of the lower cosine. -/
theorem cosPiLower_le (t : ℚ) (h : cosPiValid t=true) :
    (cosPiLower t:ℝ)≤Real.cos (Real.pi*(t:ℝ)) := by
  have he := phasePoint_error 40 24 t (by norm_num) (of_decide_eq_true h)
  have h2 := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re] at h2
  have hp : (pointValue (phasePoint 40 24 t)).re=((phasePoint 40 24 t).1:ℝ) := rfl
  rw [hp] at h2
  have h3 := (abs_le.mp h2).1
  unfold cosPiLower
  rw [Rat.cast_sub]
  linarith

end Erdos513.DropPrune
