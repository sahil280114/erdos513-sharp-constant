/-
Connecting the exact Section 3 rational certificate to the actual bilateral
circle norm. This is a theorem about the analytic series, not only its truncation.
-/
import Erdos513.ThetaPairing
import Erdos513.Certificates.Section3Infinite

namespace Erdos513.Certificates.Section3

theorem q_real_mem_Ioo : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  norm_num [q]

/-- The certified finite polynomial and Gaussian tail bound control the actual
bilateral circle norm at the explicit rational parameters. -/
theorem explicit_bilateralNorm_le :
    Theta.bilateralNorm (q : ℝ) (t : ℝ) ≤ (U : ℝ) + (1 / 10^20 : ℝ) := by
  apply Theta.bilateralNorm_le_of_squaredValue_le _ _ q_real_mem_Ioo.1 q_real_mem_Ioo.2
  · norm_num [U]
  · intro y hy
    exact full_theta_squared_bound y hy.1 hy.2

theorem explicit_bilateralNorm_lt :
    Theta.bilateralNorm (q : ℝ) (t : ℝ) < (170917143 / 10^8 : ℝ) := by
  apply explicit_bilateralNorm_le.trans_lt
  norm_num [U]

/-- The reciprocal circle norm exceeds the claimed numerical lower enclosure. -/
theorem explicit_bilateralNorm_inv_gt :
    (10^8 / 170917143 : ℝ) < (Theta.bilateralNorm (q : ℝ) (t : ℝ))⁻¹ := by
  have hpos := Theta.bilateralNorm_pos (q : ℝ) (t : ℝ) q_real_mem_Ioo.1 q_real_mem_Ioo.2
  have h := one_div_lt_one_div_of_lt hpos explicit_bilateralNorm_lt
  norm_num only [one_div, inv_div] at h
  norm_num only [show (10 : ℝ) ^ 8 = 100000000 by norm_num]
  exact h

end Erdos513.Certificates.Section3
