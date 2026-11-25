/- The actual even and odd parts of the bilateral profile at ±pi/6.
All discarded terms are bounded by the genuine Gaussian series tail.
Section 11 phase synchronization, Hexagon2611.00583v1. AI-assisted proof. -/
import Erdos513.CurvatureProfiles
import Erdos513.CurvaturePhaseSyncAlgebra

namespace Erdos513.CurvatureTwoAngles
open CurvatureProfiles
open scoped BigOperators
noncomputable section

def angle : ℝ := Real.pi/6
def evenPart (w : Curvatures) (k : ℤ) : ℂ := (profile w k angle+profile w k (-angle))/2
def oddPart (w : Curvatures) (k : ℤ) : ℂ := (profile w k angle-profile w k (-angle))/2
def evenTruncation (w : Curvatures) (k : ℤ) (N : ℕ) : ℂ :=
  (truncatedProfile w k N angle+truncatedProfile w k N (-angle))/2
def oddTruncation (w : Curvatures) (k : ℤ) (N : ℕ) : ℂ :=
  (truncatedProfile w k N angle-truncatedProfile w k N (-angle))/2

theorem phase_cos_sin (n : ℕ) (θ : ℝ) : phase n θ=
    (Real.cos ((2*(n:ℝ)+1)*θ):ℂ)+(Real.sin ((2*(n:ℝ)+1)*θ):ℂ)*Complex.I :=
  Complex.exp_ofReal_mul_I _

theorem even_term (w : Curvatures) (k : ℤ) (θ : ℝ) (n : ℕ) :
    (profileTerm w k θ n+profileTerm w k (-θ) n)/2=
      (Real.cos ((2*(n:ℝ)+1)*θ):ℂ)*(positiveProduct w k n+negativeProduct w k n) := by
  simp only [profileTerm,phase_cos_sin,mul_neg,neg_neg,
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem odd_term (w : Curvatures) (k : ℤ) (θ : ℝ) (n : ℕ) :
    (profileTerm w k θ n-profileTerm w k (-θ) n)/2=
      Complex.I*(Real.sin ((2*(n:ℝ)+1)*θ):ℂ)*
        (positiveProduct w k n-negativeProduct w k n) := by
  simp only [profileTerm,phase_cos_sin,mul_neg,neg_neg,
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

theorem evenTruncation_sum (w : Curvatures) (k : ℤ) (N : ℕ) :
    evenTruncation w k N=∑ n∈Finset.range N,
      (Real.cos ((2*(n:ℝ)+1)*angle):ℂ)*(positiveProduct w k n+negativeProduct w k n) := by
  unfold evenTruncation truncatedProfile
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  exact even_term w k angle n

theorem oddTruncation_sum (w : Curvatures) (k : ℤ) (N : ℕ) :
    oddTruncation w k N=∑ n∈Finset.range N,
      Complex.I*(Real.sin ((2*(n:ℝ)+1)*angle):ℂ)*
        (positiveProduct w k n-negativeProduct w k n) := by
  unfold oddTruncation truncatedProfile
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  exact odd_term w k angle n

theorem angular_values :
    Real.cos angle=Real.sqrt 3/2 ∧ Real.sin angle=1/2 ∧
    Real.cos (3*angle)=0 ∧ Real.sin (3*angle)=1 ∧
    Real.cos (5*angle)= -Real.sqrt 3/2 ∧ Real.sin (5*angle)=1/2 ∧
    Real.cos (7*angle)= -Real.sqrt 3/2 ∧ Real.sin (7*angle)= -1/2 ∧
    Real.cos (9*angle)=0 := by
  have h3 : 3*angle=Real.pi/2 := by dsimp [angle]; ring
  have h5 : 5*angle=Real.pi-Real.pi/6 := by dsimp [angle]; ring
  have h7 : 7*angle=Real.pi/6+Real.pi := by dsimp [angle]; ring
  have h9 : 9*angle=Real.pi/2+Real.pi := by dsimp [angle]; ring
  rw [h3,h5,h7,h9]
  norm_num [angle,Real.cos_pi_div_six,Real.sin_pi_div_six,
    Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_add_pi,Real.sin_add_pi] <;> ring

theorem evenTruncation_five (w : Curvatures) (k : ℤ) :
    evenTruncation w k 5=(Real.sqrt 3:ℂ)-((Real.sqrt 3:ℂ)/2)*
      (positiveProduct w k 2+negativeProduct w k 2+positiveProduct w k 3+negativeProduct w k 3) := by
  obtain ⟨c0,s0,c1,s1,c2,s2,c3,s3,c4⟩ := angular_values
  rw [evenTruncation_sum]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_ofNat]
  norm_num only [mul_zero,zero_add,one_mul,show (2:ℝ)*1+1=3 by norm_num,
    show (2:ℝ)*2+1=5 by norm_num,show (2:ℝ)*3+1=7 by norm_num,
    show (2:ℝ)*4+1=9 by norm_num,c0,c1,c2,c3,c4,Complex.ofReal_zero,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  simp only [positiveProduct,negativeProduct,Finset.range_zero,Finset.prod_empty,pow_zero]
  ring

theorem oddTruncation_four (w : Curvatures) (k : ℤ) :
    oddTruncation w k 4=Complex.I*(w k-w (k-1))+
      (Complex.I/2)*(positiveProduct w k 2-negativeProduct w k 2)-
      (Complex.I/2)*(positiveProduct w k 3-negativeProduct w k 3) := by
  obtain ⟨c0,s0,c1,s1,c2,s2,c3,s3,c4⟩ := angular_values
  rw [oddTruncation_sum]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_ofNat]
  norm_num only [mul_zero,zero_add,one_mul,show (2:ℝ)*1+1=3 by norm_num,
    show (2:ℝ)*2+1=5 by norm_num,show (2:ℝ)*3+1=7 by norm_num,
    s0,s1,s2,s3,Complex.ofReal_zero,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  have hP0 : positiveProduct w k 0=1 := by simp [positiveProduct]
  have hM0 : negativeProduct w k 0=1 := by simp [negativeProduct]
  have hP1 : positiveProduct w k 1=w k := by simp [positiveProduct]
  have hM1 : negativeProduct w k 1=w (k-1) := by simp [negativeProduct]
  rw [hP0,hM0,hP1,hM1]
  ring

theorem norm_even_error {w : Curvatures} {R : ℝ}
    (hR : 0≤R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (N : ℕ) :
    ‖evenPart w k-evenTruncation w k N‖≤tailBound R N := by
  have h0 := norm_profile_sub_truncated_le hR hR1 hw k N angle
  have h1 := norm_profile_sub_truncated_le hR hR1 hw k N (-angle)
  have he : evenPart w k-evenTruncation w k N=
      ((profile w k angle-truncatedProfile w k N angle)+
        (profile w k (-angle)-truncatedProfile w k N (-angle)))/2 := by
    unfold evenPart evenTruncation
    ring
  rw [he,norm_div,Complex.norm_ofNat]
  have h := norm_add_le (profile w k angle-truncatedProfile w k N angle)
    (profile w k (-angle)-truncatedProfile w k N (-angle))
  linarith

theorem norm_odd_error {w : Curvatures} {R : ℝ}
    (hR : 0≤R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (N : ℕ) :
    ‖oddPart w k-oddTruncation w k N‖≤tailBound R N := by
  have h0 := norm_profile_sub_truncated_le hR hR1 hw k N angle
  have h1 := norm_profile_sub_truncated_le hR hR1 hw k N (-angle)
  have he : oddPart w k-oddTruncation w k N=
      ((profile w k angle-truncatedProfile w k N angle)-
        (profile w k (-angle)-truncatedProfile w k N (-angle)))/2 := by
    unfold oddPart oddTruncation
    ring
  rw [he,norm_div,Complex.norm_ofNat]
  have h := norm_sub_le (profile w k angle-truncatedProfile w k N angle)
    (profile w k (-angle)-truncatedProfile w k N (-angle))
  linarith

theorem real_even_odd_cap {w : Curvatures} {C : ℝ}
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (k : ℤ) :
    (evenPart w k).re^2+(oddPart w k).re^2≤C^2 := by
  have h0 := Complex.abs_re_le_norm (profile w k angle)
  have h1 := Complex.abs_re_le_norm (profile w k (-angle))
  have hc0 := hcap k angle
  have hc1 := hcap k (-angle)
  have hC : 0≤C := (norm_nonneg _).trans hc0
  have h0sq : (profile w k angle).re^2≤C^2 := by
    nlinarith [sq_abs (profile w k angle).re,abs_nonneg (profile w k angle).re]
  have h1sq : (profile w k (-angle)).re^2≤C^2 := by
    nlinarith [sq_abs (profile w k (-angle)).re,abs_nonneg (profile w k (-angle)).re]
  have hE : (evenPart w k).re=((profile w k angle).re+(profile w k (-angle)).re)/2 := by
    simp [evenPart,Complex.div_re]
  have hO : (oddPart w k).re=((profile w k angle).re-(profile w k (-angle)).re)/2 := by
    simp [oddPart,Complex.div_re]
  rw [hE,hO]
  nlinarith

end
end Erdos513.CurvatureTwoAngles
