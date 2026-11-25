/-
A complete numerical lower bound for the actual Erdős513 constant.
This is one side of the original sharp-value problem, not its full solution.
The construction and number are from Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1, Sections2--3, retaining the He--Tang family attribution.
-/
import Erdos513.ThetaLimit
import Erdos513.ThetaExplicitBound

namespace Erdos513.NumericalLowerBound

open Certificates.Section3

/-- The explicit entire function has the actual limit inferior claimed by its
bilateral construction. -/
theorem explicit_function_lowerRatio :
    Analytic.lowerRatio (Theta.entire (q : ℝ) (t : ℝ)) =
      (Theta.bilateralNorm (q : ℝ) (t : ℝ))⁻¹ :=
  Theta.lowerRatio_entire (q : ℝ) (t : ℝ) q_real_mem_Ioo.1 q_real_mem_Ioo.2

/-- The complete certified numerical lower enclosure for the genuine constant B. -/
theorem B_gt_rational : (100000000 / 170917143 : ℝ) < Mt51a.B := by
  have h := explicit_bilateralNorm_inv_gt.trans_le
    (Theta.inv_bilateralNorm_le_B (q : ℝ) (t : ℝ) q_real_mem_Ioo.1 q_real_mem_Ioo.2)
  norm_num at h
  exact h

/-- Convenient outward decimal consequence; not an exact value of B. -/
theorem B_gt_decimal : (58507881798 / 100000000000 : ℝ) < Mt51a.B := by
  have h : (58507881798 / 100000000000 : ℝ) < 100000000 / 170917143 := by norm_num
  exact h.trans B_gt_rational

end Erdos513.NumericalLowerBound
