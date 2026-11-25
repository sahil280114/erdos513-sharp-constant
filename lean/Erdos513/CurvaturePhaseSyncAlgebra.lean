/- Algebraic and exact rational bounds for the Section 11 phase argument.
The cubic-sector estimate is proved by a completed square, with no inverse
trigonometric endpoint argument. Hexagon2611.00583v1. AI-assisted proof. -/
import Erdos513.ArithmeticSectorSupportBasic
import Erdos513.ArithmeticA3

namespace Erdos513.CurvaturePhaseSyncAlgebra
noncomputable section

def radius : ℝ := 8/25
def cosine : ℝ := 161/289
def sine : ℝ := 240/289
def imagCeiling : ℝ := radius*sine
def evenError : ℝ := radius^6+2*radius^15/(1-radius^6)
def oddError : ℝ := radius^3+radius^6+2*radius^10/(1-radius^5)
def quadratic : ℝ := 3*radius/cosine-1
def linear : ℝ := quadratic*imagCeiling+2*oddError

theorem re_square_mul_le {u v : ℂ} {R c : ℝ} (hc : 0<c)
    (hv : ‖v‖≤R) (hsector : v.re≤-c*‖v‖) :
    (u^2*v).re≤R/c*u.im^2 := by
  by_cases hv0 : v=0
  · have hR : 0≤R := (norm_nonneg v).trans hv
    simp only [hv0,mul_zero,Complex.zero_re]
    exact mul_nonneg (div_nonneg hR hc.le) (sq_nonneg _)
  · have hn : 0<‖v‖ := norm_pos_iff.mpr hv0
    have hp : 0< -v.re := by nlinarith
    have hnorm := ArithmeticSectorSupport.normSq_coordinates v
    have hs : (-v.re)*(u^2*v).re≤‖v‖^2*u.im^2 := by
      simp only [pow_two,Complex.mul_re,Complex.mul_im]
      nlinarith [sq_nonneg (v.re*u.re-v.im*u.im),
        congrArg (fun x : ℝ => x*u.im^2) hnorm]
    have hrat : ‖v‖^2/(-v.re)≤R/c := by
      apply (div_le_div_iff₀ hp hc).mpr
      have h1 := mul_le_mul_of_nonneg_left hsector hn.le
      have h2 := mul_le_mul_of_nonneg_right hv hp.le
      nlinarith
    have hbase : (u^2*v).re≤(‖v‖^2/(-v.re))*u.im^2 := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hp).mpr
      nlinarith
    exact hbase.trans (mul_le_mul_of_nonneg_right hrat (sq_nonneg _))

theorem imag_le {u : ℂ} (hu : ‖u‖≤radius) (hs : u.re≤-cosine*‖u‖) :
    |u.im| ≤ imagCeiling := by
  have hn := ArithmeticSectorSupport.normSq_coordinates u
  have h0 := norm_nonneg u
  have hc : 0<cosine := by norm_num [cosine]
  have hd : 0<sine := by norm_num [sine]
  have hcd : cosine^2+sine^2=1 := by norm_num [cosine,sine]
  have hr : 0≤radius := by norm_num [radius]
  have hp : u.re^2≥cosine^2*‖u‖^2 := by
    nlinarith [mul_nonneg hc.le h0]
  have hunit := congrArg (fun x : ℝ => x*‖u‖^2) hcd
  have hb : u.im^2≤sine^2*‖u‖^2 := by nlinarith
  have hnorm : |u.im|≤sine*‖u‖ := by
    nlinarith [sq_abs u.im,abs_nonneg u.im,mul_nonneg hd.le h0]
  dsimp [imagCeiling]
  nlinarith

theorem rational_bounds :
    0≤evenError ∧ 0≤oddError ∧ 0≤quadratic ∧ 0≤linear ∧
    linear≤2*imagCeiling ∧
    linear*imagCeiling+6*evenError<3-ArithmeticA3.cap^2 ∧
    0<1-radius/cosine*imagCeiling^2-evenError := by
  norm_num [evenError,oddError,quadratic,linear,imagCeiling,radius,cosine,sine,ArithmeticA3.cap]

theorem bilinear_box_bound {s t S K : ℝ} (hs : s∈Set.Icc 0 S)
    (ht : t∈Set.Icc 0 S) (hK : 0≤K) (hKS : K≤2*S) :
    K*(s+t)-2*s*t≤K*S := by
  by_cases h : 0≤K-2*t
  · have hh := mul_le_mul_of_nonneg_right hs.2 h
    have h0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith : K-2*S≤0)
    nlinarith
  · have hh := mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_ge h)
    have h0 := mul_le_mul_of_nonneg_left ht.2 hK
    nlinarith

theorem bracket_lt {s t : ℝ} (hs : s∈Set.Icc 0 imagCeiling)
    (ht : t∈Set.Icc 0 imagCeiling) :
    quadratic*(s^2+t^2)-2*s*t+2*oddError*(s+t)+6*evenError<
      3-ArithmeticA3.cap^2 := by
  obtain ⟨he,hh,hq,hK,hKS,hbound,hpos⟩ := rational_bounds
  have hs2 : s^2 ≤ imagCeiling*s := by nlinarith [hs.1,hs.2]
  have ht2 : t^2 ≤ imagCeiling*t := by nlinarith [ht.1,ht.2]
  have hb := bilinear_box_bound hs ht hK hKS
  have hp := mul_le_mul_of_nonneg_left (add_le_add hs2 ht2) hq
  dsimp [linear] at hb
  dsimp [linear] at hbound
  nlinarith

theorem norm_gap_square {o s h : ℝ} (hs : 0≤s) (hh : 0≤h) (ho : s-h≤|o|) :
    s^2-2*s*h≤o^2 := by
  by_cases hp : h≤s
  · have h0 : 0≤s-h := by linarith
    nlinarith [sq_abs o,abs_nonneg o]
  · nlinarith [sq_nonneg o]

/-- The exact rational corner allowance contradicts the two capped angles. -/
theorem impossible_even_odd {E O s t : ℝ}
    (hs : s∈Set.Icc 0 imagCeiling) (ht : t∈Set.Icc 0 imagCeiling)
    (hE : Real.sqrt 3*(1-radius/(2*cosine)*(s^2+t^2)-evenError)≤E)
    (hO : s+t-oddError≤|O|)
    (hcap : E^2+O^2≤ArithmeticA3.cap^2) : False := by
  obtain ⟨he,hh,hq,hK,hKS,hbound,hpos⟩ := rational_bounds
  have hc : 0<cosine := by norm_num [cosine]
  have hr : 0≤radius := by norm_num [radius]
  have hs2 : s^2 ≤ imagCeiling^2 := by nlinarith [hs.1,hs.2]
  have ht2 : t^2 ≤ imagCeiling^2 := by nlinarith [ht.1,ht.2]
  have ha : 0≤radius/(2*cosine) := div_nonneg hr (by positivity)
  have hlowpos : 0<1-radius/(2*cosine)*(s^2+t^2)-evenError := by
    have hm := mul_le_mul_of_nonneg_left (add_le_add hs2 ht2) ha
    have heq : radius/(2*cosine)*(imagCeiling^2+imagCeiling^2)=
        radius/cosine*imagCeiling^2 := by ring
    rw [heq] at hm
    linarith
  have hsqrt : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hsqrtpos : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hEsq : 3*(1-radius/(2*cosine)*(s^2+t^2)-evenError)^2≤E^2 := by
    have h0 := mul_pos hsqrtpos hlowpos
    have hh' := mul_self_le_mul_self h0.le hE
    nlinarith
  have hOsq := norm_gap_square (show 0≤s+t from add_nonneg hs.1 ht.1) hh hO
  have hbracket := bracket_lt hs ht
  have hrem := sq_nonneg (radius/(2*cosine)*(s^2+t^2)+evenError)
  have hid : 6*(radius/(2*cosine))=3*radius/cosine := by ring
  dsimp [quadratic] at hbracket
  nlinarith

end
end Erdos513.CurvaturePhaseSyncAlgebra
