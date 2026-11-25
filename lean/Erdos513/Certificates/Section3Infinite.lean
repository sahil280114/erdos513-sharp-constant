import Erdos513.Certificates.Section3Theta
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos513.Certificates.Section3

open scoped BigOperators

theorem oddCosine_abs_le (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ n : ℕ, |Theta.oddCosine n y| ≤ 3^n := by
  apply Nat.twoStepInduction
  · simp [Theta.oddCosine]
  · simp only [Theta.oddCosine, pow_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro n h0 h1
    have hf : |4*y-2| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      |Theta.oddCosine (n+2) y| ≤ |4*y-2| * |Theta.oddCosine (n+1) y| + |Theta.oddCosine n y| := by
        simpa only [Theta.oddCosine, abs_mul] using
          abs_sub ((4*y-2)*Theta.oddCosine (n+1) y) (Theta.oddCosine n y)
      _ ≤ 2*3^(n+1)+3^n := by gcongr
      _ ≤ 3^(n+2) := by
        norm_num [pow_add]
        nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤3) n]

theorem triangular_tail_lower (n : ℕ) : 45+10*n ≤ Theta.triangular (n+9) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+9=(n+9)+1 by omega,Theta.triangular_succ]
    omega

def tailRatio : ℚ := 3*q^10
def tailMajorant : ℚ := 3^9*q^45/(1-tailRatio)

theorem tailRatio_bounds : 0 ≤ tailRatio ∧ tailRatio < 1 := by decide +kernel
theorem tailMajorant_bounds : 0 ≤ tailMajorant ∧ 2*tailMajorant < 1/10^20 := by decide +kernel
theorem q_le_one : q ≤ 1 := by decide +kernel

noncomputable def innerTerm (y : ℝ) (n : ℕ) : ℂ :=
  ((q:ℂ)*Theta.arc (t:ℝ))^Theta.triangular n * (Theta.oddCosine n y:ℂ)

theorem innerTerm_norm_le (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    ‖innerTerm y n‖ ≤ (q:ℝ)^Theta.triangular n * 3^n := by
  have hq : ‖(q:ℂ)‖ = (q:ℝ) := by norm_num [q]
  simp only [innerTerm, norm_mul, norm_pow,Theta.norm_arc,mul_one,hq,
    Complex.norm_real,Real.norm_eq_abs]
  have hq0 : (0:ℝ)≤q := by exact_mod_cast q_positive_small.1.le
  exact mul_le_mul_of_nonneg_left (oddCosine_abs_le y hy hy1 n) (pow_nonneg hq0 _)

theorem tail_term_bound (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    ‖innerTerm y (n+9)‖ ≤ ((3:ℝ)^9*(q:ℝ)^45) * (tailRatio:ℝ)^n := by
  have hq0 : (0:ℝ)≤q := by exact_mod_cast q_positive_small.1.le
  have hq1 : (q:ℝ)≤1 := by exact_mod_cast q_le_one
  calc
    _ ≤ (q:ℝ)^Theta.triangular (n+9)*3^(n+9) := innerTerm_norm_le y hy hy1 (n+9)
    _ ≤ (q:ℝ)^(45+10*n)*3^(n+9) := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq0 hq1 (triangular_tail_lower n)) (by positivity)
    _ = _ := by
      simp [tailRatio,pow_add,pow_mul,mul_pow]
      ring

theorem tail_majorant_hasSum :
    HasSum (fun n:ℕ => ((3:ℝ)^9*(q:ℝ)^45)*(tailRatio:ℝ)^n) (tailMajorant:ℝ) := by
  have h0 : (0:ℝ)≤tailRatio := by exact_mod_cast tailRatio_bounds.1
  have h1 : (tailRatio:ℝ)<1 := by exact_mod_cast tailRatio_bounds.2
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left ((3:ℝ)^9*(q:ℝ)^45)
  simpa [tailMajorant,div_eq_mul_inv] using h

theorem innerTerm_summable (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Summable (innerTerm y) := by
  have htail : Summable (fun n:ℕ => innerTerm y (n+9)) :=
    tail_majorant_hasSum.summable.of_norm_bounded (tail_term_bound y hy hy1)
  exact (summable_nat_add_iff 9).1 htail

noncomputable def tailSeries (y : ℝ) : ℂ := ∑' n:ℕ, innerTerm y (n+9)

theorem tailSeries_norm_le (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖tailSeries y‖ ≤ (tailMajorant:ℝ) := by
  exact tsum_of_norm_bounded tail_majorant_hasSum (tail_term_bound y hy hy1)

theorem innerSeries_split (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Theta.innerSeries (q:ℝ) (t:ℝ) y = truncatedInner y + tailSeries y := by
  have h := (innerTerm_summable y hy hy1).sum_add_tsum_nat_add 9
  simpa [Theta.innerSeries,truncatedInner,tailSeries,innerTerm] using h.symm

theorem scaled_truncated_norm_le (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    2*Real.sqrt y*‖truncatedInner y‖ ≤ (U:ℝ) := by
  have h := truncated_theta_bound y hy hy1
  have hU : (0:ℝ)≤U := by norm_num [U]
  have ha : 0≤2*Real.sqrt y*‖truncatedInner y‖ := by positivity
  have hs : (2*Real.sqrt y*‖truncatedInner y‖)^2 ≤ (U:ℝ)^2 := by
    calc
      _ = 4*y*‖truncatedInner y‖^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hy]
        ring
      _ ≤ _ := by simpa [truncatedInner,Complex.normSq_eq_norm_sq] using h
  nlinarith

theorem scaled_full_norm_le (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    2*Real.sqrt y*‖Theta.innerSeries (q:ℝ) (t:ℝ) y‖ ≤ (U:ℝ)+(1/10^20:ℝ) := by
  have hs := scaled_truncated_norm_le y hy hy1
  have ht := tailSeries_norm_le y hy hy1
  have hroot : Real.sqrt y ≤ 1 := by
    nlinarith [Real.sqrt_nonneg y,Real.sq_sqrt hy]
  have ht0 : (0:ℝ)≤tailMajorant := by exact_mod_cast tailMajorant_bounds.1
  have ht1 : 2*(tailMajorant:ℝ)<(1/10^20:ℝ) := by
    have hc : ((2*tailMajorant : ℚ):ℝ) < ((1/10^20 : ℚ):ℝ) :=
      Rat.cast_lt.mpr tailMajorant_bounds.2
    norm_num only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at hc
    convert hc using 1
    norm_num
  have htail : 2*Real.sqrt y*‖tailSeries y‖ ≤ 2*(tailMajorant:ℝ) := by
    calc
      _ ≤ 2*1*(tailMajorant:ℝ) := by gcongr
      _ = _ := by ring
  rw [innerSeries_split y hy hy1]
  calc
    _ ≤ 2*Real.sqrt y*(‖truncatedInner y‖+‖tailSeries y‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by nlinarith

/-- Full infinite-series upper bound for the actual theta function at the
explicit rational parameters of Section3. -/
theorem full_theta_squared_bound (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Theta.squaredValue (q:ℝ) (t:ℝ) y ≤ ((U:ℝ)+(1/10^20:ℝ))^2 := by
  have hs := scaled_full_norm_le y hy hy1
  have hU : (0:ℝ)≤U := by norm_num [U]
  calc
    _ = (2*Real.sqrt y*‖Theta.innerSeries (q:ℝ) (t:ℝ) y‖)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hy]
      simp only [Theta.squaredValue,Complex.normSq_eq_norm_sq]
      ring
    _ ≤ _ := by gcongr

theorem full_theta_squared_lt (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Theta.squaredValue (q:ℝ) (t:ℝ) y < (170917143/10^8:ℝ)^2 := by
  have hb := full_theta_squared_bound y hy hy1
  have hu : (U:ℝ)+(1/10^20:ℝ) < (170917143/10^8:ℝ) := by norm_num [U]
  have h0 : (0:ℝ) ≤ U := by norm_num [U]
  nlinarith

theorem explicit_activeNorm_lt :
    Theta.activeNorm (q:ℝ) (t:ℝ) < (170917143/10^8:ℝ) := by
  rw [Theta.activeNorm]
  exact (Real.sqrt_lt' (by norm_num)).mpr
    (full_theta_squared_lt 1 (by norm_num) (by norm_num))

end Erdos513.Certificates.Section3
