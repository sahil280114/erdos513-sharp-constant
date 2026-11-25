/- The exact uniform seven-term tail for all nine adjacent-pair rows.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPairRows
import Erdos513.CurvatureLaurentTruncation
import Erdos513.CurvatureVirtualTail

namespace Erdos513.ArithmeticPairTail
open CurvatureProfiles CurvatureCoefficientProducts CurvatureLaurentTruncation
open ArithmeticPair ArithmeticPairCaps ArithmeticPairProducts
noncomputable section

theorem scaled_left_term_bound {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (k : ℤ) {x : ℝ} (hx : 0<x) (hxR : x≤(radius:ℝ)) (hu : ‖w (k-1)‖=x)
    {z : ℂ} (hz : ‖z‖=1) (n d : ℕ) (hdn : d≤n) :
    ‖(radius:ℂ)^Theta.triangular d*term w k ((x:ℂ)*(radius:ℂ)^d*z) n‖≤
      2*(radius:ℝ)^Theta.triangular (n-d) := by
  let R : ℝ := radius
  have hR : 0<R := radius_pos
  have hR1 : R≤1 := radius_lt_one.le
  have harg : ‖(x:ℂ)*(radius:ℂ)^d*z‖=x*R^d := by
    simp [norm_mul,norm_pow,hz,Complex.norm_ratCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hx,abs_of_pos hR,R,radius]
  have harg1 : x*R^d≤1 := (mul_le_mul hxR (pow_le_one₀ hR.le hR1)
    (pow_nonneg hR.le _) hR.le).trans (by simpa using hR1)
  have hneg : ‖(radius:ℂ)^Theta.triangular d*
      (negativeProduct w k (n+1)*(((x:ℂ)*(radius:ℂ)^d*z)⁻¹)^(n+1))‖≤
      R^Theta.triangular (n-d) := by
    rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_inv,harg,negativeProduct_succ,
      norm_mul,norm_pow,hu]
    have hcast : ‖(radius:ℂ)‖=R := by norm_num [R,radius]
    rw [hcast]
    calc
      _ ≤ R^Theta.triangular d*(x^(n+1)*R^Theta.triangular n*((x*R^d)⁻¹)^(n+1)) := by
        gcongr
        exact norm_negativeProduct_le hR.le hw (k-1) n
      _ = x^(n+1)*(R^Theta.triangular d*R^Theta.triangular n)*((x*R^d)⁻¹)^(n+1) := by ring
      _ = _ := by
        have hp : R^Theta.triangular d*R^Theta.triangular n=
            R^Theta.triangular (n-d)*(R^d)^(n+1) := by
          rw [←pow_add,add_comm (Theta.triangular d),
            CurvatureVirtualTail.triangular_sub_depth n d hdn,pow_add,pow_mul]
        rw [hp]
        simp only [mul_inv_rev,mul_pow,inv_pow]
        field_simp
  have hpos : ‖(radius:ℂ)^Theta.triangular d*
      (positiveProduct w k (n+1)*((x:ℂ)*(radius:ℂ)^d*z)^(n+2))‖≤
      R^Theta.triangular (n-d) := by
    rw [norm_mul,norm_mul,norm_pow,norm_pow,harg]
    have hcast : ‖(radius:ℂ)‖=R := by norm_num [R,radius]
    rw [hcast]
    calc
      _ ≤ 1*(R^Theta.triangular (n+1)*1) := by
        gcongr
        · exact pow_le_one₀ hR.le hR1
        · exact norm_positiveProduct_le hR.le hw k (n+1)
        · exact pow_le_one₀ (mul_nonneg hx.le (pow_nonneg hR.le _)) harg1
      _ ≤ _ := by
        simpa using pow_le_pow_of_le_one hR.le hR1
          (ArithmeticWindow.triangular_mono (show n-d≤n+1 by omega))
  rw [term,mul_add]
  have h := (norm_add_le _ _).trans (add_le_add hneg hpos)
  simpa only [two_mul] using h

theorem geometric_majorant (j d : ℕ) (hd : d≤2) :
    2*(radius:ℝ)^Theta.triangular (j+7-d)≤(2*(radius:ℝ)^15)*((radius:ℝ)^6)^j := by
  have ht : 15+6*j≤Theta.triangular (j+7-d) := by
    have h := triangular_add_lower 5 (j+(2-d))
    change 15+6*(j+(2-d))≤Theta.triangular (5+(j+(2-d))) at h
    rw [show 5+(j+(2-d))=j+7-d by omega] at h
    omega
  calc
    _ ≤ 2*(radius:ℝ)^(15+6*j) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one radius_pos.le radius_lt_one.le ht) (by norm_num)
    _ = _ := by rw [pow_add,pow_mul]; ring

theorem norm_left_sub_truncation_le {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (k : ℤ) {x : ℝ} (hx : 0<x) (hxR : x≤(radius:ℝ)) (hu : ‖w (k-1)‖=x)
    {z : ℂ} (hz : ‖z‖=1) (d : ℕ) (hd : d≤2) :
    ‖left w k (radius:ℝ) x d z-(radius:ℂ)^Theta.triangular d*
      truncation w k ((x:ℂ)*(radius:ℂ)^d*z) 7‖≤tail := by
  have h := norm_scaled_remainder_le radius_pos radius_lt_one hw k
    ((x:ℂ)*(radius:ℂ)^d*z) ((radius:ℂ)^Theta.triangular d) 7
    (pow_nonneg radius_pos.le 6) (pow_lt_one₀ radius_pos.le radius_lt_one (by omega : (6:ℕ)≠0))
    (fun j => (scaled_left_term_bound hw k hx hxR hu hz (j+7) d (by omega)).trans
      (geometric_majorant j d hd))
  simpa only [left,tail,Complex.ofReal_ratCast] using h

def leftTruncation (w : Curvatures) (k : ℤ) (x : ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  (radius:ℂ)^Theta.triangular d*truncation w k ((x:ℂ)*(radius:ℂ)^d*z) 7
def rightTruncation (w : Curvatures) (k : ℤ) (y : ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  (y:ℂ)*(radius:ℂ)^(Theta.triangular d+d)*truncation w k (z/((y:ℂ)*(radius:ℂ)^d)) 7

theorem rightTruncation_eq_reflected (w : Curvatures) (k : ℤ) {y : ℝ}
    (hy : y≠0) (d : ℕ) {z : ℂ} (hz : z≠0) :
    rightTruncation w k y d z=z*leftTruncation (CurvatureReflection.reflect w) (-k) y d z⁻¹ := by
  have hR0 : (radius:ℂ)≠0 := by norm_num [radius]
  have hy0 : (y:ℂ)≠0 := by exact_mod_cast hy
  rw [leftTruncation,truncation_reflect' w k
    (mul_ne_zero (mul_ne_zero hy0 (pow_ne_zero _ hR0)) (inv_ne_zero hz))]
  have he : ((y:ℂ)*(radius:ℂ)^d*z⁻¹)⁻¹=z/((y:ℂ)*(radius:ℂ)^d) := by field_simp
  rw [he,rightTruncation,pow_add]
  field_simp
  <;> ring

theorem norm_right_sub_truncation_le {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (k : ℤ) {y : ℝ} (hy : 0<y) (hyR : y≤(radius:ℝ)) (hv : ‖w k‖=y)
    {z : ℂ} (hz : ‖z‖=1) (d : ℕ) (hd : d≤2) :
    ‖right w k (radius:ℝ) y d z-rightTruncation w k y d z‖≤tail := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [right_eq_reflected_left w k radius_pos.ne' hy.ne' d hz0,
    rightTruncation_eq_reflected w k hy.ne' d hz0,←mul_sub,norm_mul,hz,one_mul]
  exact norm_left_sub_truncation_le (CurvatureReflection.bounded_reflect hw) (-k) hy hyR
    (by simpa [CurvatureReflection.reflect] using hv) (by simp [norm_inv,hz]) d hd

theorem norm_base_sub_truncation_le {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (k : ℤ) {z : ℂ} (hz : ‖z‖=1) :
    ‖CurvatureLaurent.laurent w k z-truncation w k z 7‖≤tail := by
  have hb (j : ℕ) : ‖(1:ℂ)*term w k z (j+7)‖≤(2*(radius:ℝ)^15)*((radius:ℝ)^6)^j := by
    have hn := norm_negativeProduct_le radius_pos.le hw k (j+7+1)
    have hp := norm_positiveProduct_le radius_pos.le hw k (j+7+1)
    have h := norm_add_le
      (negativeProduct w k (j+7+1)*(z⁻¹)^(j+7+1))
      (positiveProduct w k (j+7+1)*z^(j+7+2))
    simp only [norm_mul,norm_pow,norm_inv,hz,inv_one,one_pow,mul_one] at h
    have ht : ‖term w k z (j+7)‖≤2*(radius:ℝ)^Theta.triangular (j+7) := by
      have hpow := pow_le_pow_of_le_one radius_pos.le radius_lt_one.le
        (ArithmeticWindow.triangular_mono (show j+7≤j+7+1 by omega))
      change ‖term w k z (j+7)‖≤_ at h
      linarith
    simpa only [one_mul,Nat.sub_zero] using ht.trans (geometric_majorant j 0 (by omega))
  have h := norm_scaled_remainder_le radius_pos radius_lt_one hw k z 1 7
    (pow_nonneg radius_pos.le 6) (pow_lt_one₀ radius_pos.le radius_lt_one (by omega : (6:ℕ)≠0)) hb
  simpa only [one_mul,tail] using h

def circleTruncation (w : Curvatures) (k : ℤ) (x y : ℝ) (g : ℕ) (z : ℂ) : ℂ :=
  if g=0 then truncation w k z 7 else if leftGroup g then leftTruncation w k x (depth g) z
  else rightTruncation w k y (depth g) z

theorem norm_circle_sub_truncation_le {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (k : ℤ) {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : ‖w (k-1)‖=x) (hv : ‖w k‖=y) (g : ℕ)
    {z : ℂ} (hz : ‖z‖=1) :
    ‖ArithmeticPairRows.circle w k x y g z-circleTruncation w k x y g z‖≤tail := by
  have hd : depth g≤2 := by unfold depth; split <;> exact min_le_right _ _
  have hxR : x≤(radius:ℝ) := hu ▸ hw (k-1)
  have hyR : y≤(radius:ℝ) := hv ▸ hw k
  unfold ArithmeticPairRows.circle circleTruncation
  split
  · exact norm_base_sub_truncation_le hw k hz
  · split
    · exact norm_left_sub_truncation_le hw k hx hxR hu hz (depth g) hd
    · exact norm_right_sub_truncation_le hw k hy hyR hv hz (depth g) hd

end
end Erdos513.ArithmeticPairTail
