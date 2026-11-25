/- The explicit two-sided eight-term Fourier test at a double knot.
Sections 5/7, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedTransport

namespace Erdos513.MixedTest

open Complex MixedFourier MixedTransport
open scoped BigOperators
noncomputable section

def frequencies (P D R : ℕ) : Fin 8 → ℤ :=
  ![-(D:ℤ),0,(D:ℤ),2*(D:ℤ),-(P:ℤ),(P:ℤ),(D:ℤ)+(R:ℤ),(D:ℤ)-(R:ℤ)]

def weights (x y : ℝ) (A B C : ℂ) : Fin 8 → ℂ :=
  ![star A/3,1,A,A^2/3,(x:ℂ)*star B/3,-(x:ℂ)*B/3,
    (y:ℂ)*A*C/3,-(y:ℂ)*A*star C/3]

def test (P D R : ℕ) (x y : ℝ) (A B C : ℂ) : ℝ → ℂ :=
  MixedFourier.polynomial (frequencies P D R) (weights x y A B C)

def numerator (x y : ℝ) : ℝ := 2+(x^2+y^2)/3

def rawPairing (h : ℤ → ℂ) (P D R : ℕ) (x y : ℝ) (A B C : ℂ) : ℂ :=
  ∑ j, h (frequencies P D R j)*star (weights x y A B C j)

theorem continuous_test (P D R : ℕ) (x y : ℝ) (A B C : ℂ) :
    Continuous (test P D R x y A B C) := MixedFourier.continuous_polynomial _ _

theorem rawPairing_identity (h : ℤ → ℂ) (P D R : ℕ) (x y : ℝ) (A B C : ℂ)
    (hzero : h 0=1) (hD : h (D:ℤ)=A)
    (hleft : h (-(P:ℤ))=(x:ℂ)*star B)
    (hright : h ((D:ℤ)+(R:ℤ))=(y:ℂ)*A*C)
    (hA : A*star A=1) (hB : B*star B=1) (hC : C*star C=1) :
    rawPairing h P D R x y A B C=(numerator x y:ℂ)+
      h (-(D:ℤ))*A/3+h (2*(D:ℤ))*(star A)^2/3-
      (x:ℂ)*h (P:ℤ)*star B/3-(y:ℂ)*h ((D:ℤ)-(R:ℤ))*star A*C/3 := by
  calc
    _ = 1+A*star A+(x:ℂ)^2*(B*star B)/3+
        (y:ℂ)^2*(A*star A)*(C*star C)/3+
        h (-(D:ℤ))*A/3+h (2*(D:ℤ))*(star A)^2/3-
        (x:ℂ)*h (P:ℤ)*star B/3-(y:ℂ)*h ((D:ℤ)-(R:ℤ))*star A*C/3 := by
      simp only [rawPairing,frequencies,weights,Fin.sum_univ_succ]
      norm_num only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
        Fin.sum_univ_zero,add_zero,Fin.reduceFinMk] at *
      rw [hzero,hD,hleft,hright]
      simp only [star_div₀,star_mul,star_neg,star_pow,star_star,star_ofNat,star_one,
        Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
      ring
    _ = _ := by rw [hA,hB,hC]; unfold numerator; push_cast; ring

theorem numerator_ge_two (x y : ℝ) : 2≤numerator x y := by
  unfold numerator
  nlinarith [sq_nonneg x,sq_nonneg y]

def lowerBoundary {f : ℂ → ℂ} (a : Knots f) (k : ℕ) : ℂ :=
  a.h k (-(a.gap k:ℤ))*a.phase k/3

def upperBoundary {f : ℂ → ℂ} (a : Knots f) (k : ℕ) : ℂ :=
  a.h k (2*(a.gap k:ℤ))*(star (a.phase k))^2/3

theorem norm_lowerBoundary_le {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    ‖lowerBoundary a k‖≤1/3 := by
  rw [lowerBoundary,norm_div,norm_mul,a.norm_phase k,mul_one]
  norm_num only [norm_ofNat]
  exact div_le_div_of_nonneg_right (a.norm_h_le k _) (by norm_num)

theorem norm_upperBoundary_le {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    ‖upperBoundary a k‖≤1/3 := by
  rw [upperBoundary,norm_div,norm_mul,norm_pow,norm_star,a.norm_phase k,one_pow,mul_one]
  norm_num only [norm_ofNat]
  exact div_le_div_of_nonneg_right (a.norm_h_le k _) (by norm_num)

theorem abs_re_lowerBoundary_le {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    |(lowerBoundary a k).re|≤1/3 :=
  (Complex.abs_re_le_norm _).trans (norm_lowerBoundary_le a k)

theorem abs_re_upperBoundary_le {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    |(upperBoundary a k).re|≤1/3 :=
  (Complex.abs_re_le_norm _).trans (norm_upperBoundary_le a k)

theorem left_cancellation {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    (a.decay k (a.gap k):ℂ)*a.h (k+1) (a.gap k:ℤ)*star (a.phase k)/3=
      upperBoundary a k := by
  rw [a.transport k,zpow_neg,zpow_natCast,Complex.ofReal_inv]
  change (a.decay k (a.gap k):ℂ)*(star (a.phase k)*(a.decay k (a.gap k):ℂ)⁻¹*
      a.h k ((a.gap k:ℤ)+(a.gap k:ℤ)))*star (a.phase k)/3=upperBoundary a k
  have hd : (a.decay k (a.gap k):ℂ)≠0 := by exact_mod_cast (a.decay_pos k _).ne'
  rw [show (a.gap k:ℤ)+(a.gap k:ℤ)=2*(a.gap k:ℤ) by ring]
  unfold upperBoundary
  field_simp

theorem right_cancellation {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    (a.decay k (a.gap (k+1)):ℂ)*a.h k ((a.gap k:ℤ)-(a.gap (k+1):ℤ))*
      star (a.phase k)*a.phase (k+1)/3=lowerBoundary a (k+1) := by
  rw [lowerBoundary,a.transport k,neg_neg,zpow_natCast]
  rw [show (a.gap k:ℤ)+ -(a.gap (k+1):ℤ)=(a.gap k:ℤ)-(a.gap (k+1):ℤ) by omega]
  unfold Knots.decay
  ring

def knotTest {f : ℂ → ℂ} (a : Knots f) (k : ℕ) : ℝ → ℂ :=
  test (a.gap k) (a.gap (k+1)) (a.gap (k+2))
    (a.decay k (a.gap k)) (a.decay (k+1) (a.gap (k+2)))
    (a.phase (k+1)) (a.phase k) (a.phase (k+2))

def knotNumerator {f : ℂ → ℂ} (a : Knots f) (k : ℕ) : ℝ :=
  numerator (a.decay k (a.gap k)) (a.decay (k+1) (a.gap (k+2)))

theorem actual_pairing {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f) (k : ℕ) :
    pairing (boundary f (a.radius (k+1)) (a.index (k+1)))
      (frequencies (a.gap k) (a.gap (k+1)) (a.gap (k+2)))
      (weights (a.decay k (a.gap k)) (a.decay (k+1) (a.gap (k+2)))
        (a.phase (k+1)) (a.phase k) (a.phase (k+2)))=
      (knotNumerator a k:ℂ)+(lowerBoundary a (k+1)-lowerBoundary a (k+2))+
        (upperBoundary a (k+1)-upperBoundary a k) := by
  simp only [pairing,coeff_boundary hf (a.radius_pos (k+1))]
  change rawPairing (a.h (k+1)) _ _ _ _ _ _ _ _= _
  rw [rawPairing_identity (a.h (k+1)) (a.gap k) (a.gap (k+1)) (a.gap (k+2))
    (a.decay k (a.gap k)) (a.decay (k+1) (a.gap (k+2)))
    (a.phase (k+1)) (a.phase k) (a.phase (k+2)) (a.h_zero (k+1)) rfl (a.left_anchor k)
    (by simpa only [Nat.add_assoc] using a.right_anchor (k+1))
    (a.phase_mul_star (k+1)) (a.phase_mul_star k) (a.phase_mul_star (k+2))]
  rw [left_cancellation a k]
  have hr := right_cancellation a (k+1)
  simp only [Nat.add_assoc] at hr
  rw [hr]
  unfold knotNumerator lowerBoundary upperBoundary
  ring

end
end Erdos513.MixedTest
