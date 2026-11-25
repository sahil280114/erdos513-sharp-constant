import Erdos513.Certificates.SpectralNodeEquations
import Erdos513.RawSpectral

/-! Exact identifications of the complex powers and real polynomials occurring
in the finite spectral graph. The statements refer to the mathematical
definitions used by the actual infinite raw sums. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Erdos513.Certificates.Spectral
open Erdos513.Certificates.IntervalKernel Erdos513.SpectralPolynomials

noncomputable def inputCurvature (env : ℕ → ℝ) : ℂ := (env 0:ℂ)*Erdos513.Theta.arc (env 1)

theorem graph_curvature_re (env : ℕ → ℝ) :
    Annotated.value graph env 18 = (inputCurvature env).re := by
  simp only [graph_node_18, graph_node_17, graph_node_16, graph_node_15, graph_node_14, graph_node_13, graph_node_12, graph_node_11, graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_4, graph_node_1, graph_node_0]
  simp [inputCurvature, Erdos513.Theta.arc, Complex.mul_re, Complex.mul_im]
  ring

theorem graph_curvature_im (env : ℕ → ℝ) :
    Annotated.value graph env 21 = (inputCurvature env).im := by
  simp only [graph_node_21, graph_node_20, graph_node_19, graph_node_14, graph_node_13, graph_node_12, graph_node_11, graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_4, graph_node_1, graph_node_0]
  simp [inputCurvature, Erdos513.Theta.arc, Complex.mul_re, Complex.mul_im]
  ring

theorem graph_power_0_re (env : ℕ → ℝ) :
    Annotated.value graph env 4 = ((inputCurvature env)^0).re := by
  simp [graph_node_4]

theorem graph_power_0_im (env : ℕ → ℝ) :
    Annotated.value graph env 5 = ((inputCurvature env)^0).im := by
  simp [graph_node_5]

theorem graph_power_1_re (env : ℕ → ℝ) :
    Annotated.value graph env 25 = ((inputCurvature env)^1).re := by
  calc
    _ = ((inputCurvature env)^0*inputCurvature env).re := by
      simp only [graph_node_25, graph_node_24, graph_node_23, graph_node_22, graph_power_0_re, graph_power_0_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_1_im (env : ℕ → ℝ) :
    Annotated.value graph env 28 = ((inputCurvature env)^1).im := by
  calc
    _ = ((inputCurvature env)^0*inputCurvature env).im := by
      simp only [graph_node_28, graph_node_27, graph_node_26, graph_power_0_re, graph_power_0_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_2_re (env : ℕ → ℝ) :
    Annotated.value graph env 32 = ((inputCurvature env)^2).re := by
  calc
    _ = ((inputCurvature env)^1*inputCurvature env).re := by
      simp only [graph_node_32, graph_node_31, graph_node_30, graph_node_29, graph_power_1_re, graph_power_1_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_2_im (env : ℕ → ℝ) :
    Annotated.value graph env 35 = ((inputCurvature env)^2).im := by
  calc
    _ = ((inputCurvature env)^1*inputCurvature env).im := by
      simp only [graph_node_35, graph_node_34, graph_node_33, graph_power_1_re, graph_power_1_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_3_re (env : ℕ → ℝ) :
    Annotated.value graph env 39 = ((inputCurvature env)^3).re := by
  calc
    _ = ((inputCurvature env)^2*inputCurvature env).re := by
      simp only [graph_node_39, graph_node_38, graph_node_37, graph_node_36, graph_power_2_re, graph_power_2_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_3_im (env : ℕ → ℝ) :
    Annotated.value graph env 42 = ((inputCurvature env)^3).im := by
  calc
    _ = ((inputCurvature env)^2*inputCurvature env).im := by
      simp only [graph_node_42, graph_node_41, graph_node_40, graph_power_2_re, graph_power_2_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_4_re (env : ℕ → ℝ) :
    Annotated.value graph env 46 = ((inputCurvature env)^4).re := by
  calc
    _ = ((inputCurvature env)^3*inputCurvature env).re := by
      simp only [graph_node_46, graph_node_45, graph_node_44, graph_node_43, graph_power_3_re, graph_power_3_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_4_im (env : ℕ → ℝ) :
    Annotated.value graph env 49 = ((inputCurvature env)^4).im := by
  calc
    _ = ((inputCurvature env)^3*inputCurvature env).im := by
      simp only [graph_node_49, graph_node_48, graph_node_47, graph_power_3_re, graph_power_3_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_5_re (env : ℕ → ℝ) :
    Annotated.value graph env 53 = ((inputCurvature env)^5).re := by
  calc
    _ = ((inputCurvature env)^4*inputCurvature env).re := by
      simp only [graph_node_53, graph_node_52, graph_node_51, graph_node_50, graph_power_4_re, graph_power_4_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_5_im (env : ℕ → ℝ) :
    Annotated.value graph env 56 = ((inputCurvature env)^5).im := by
  calc
    _ = ((inputCurvature env)^4*inputCurvature env).im := by
      simp only [graph_node_56, graph_node_55, graph_node_54, graph_power_4_re, graph_power_4_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_6_re (env : ℕ → ℝ) :
    Annotated.value graph env 60 = ((inputCurvature env)^6).re := by
  calc
    _ = ((inputCurvature env)^5*inputCurvature env).re := by
      simp only [graph_node_60, graph_node_59, graph_node_58, graph_node_57, graph_power_5_re, graph_power_5_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_6_im (env : ℕ → ℝ) :
    Annotated.value graph env 63 = ((inputCurvature env)^6).im := by
  calc
    _ = ((inputCurvature env)^5*inputCurvature env).im := by
      simp only [graph_node_63, graph_node_62, graph_node_61, graph_power_5_re, graph_power_5_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_7_re (env : ℕ → ℝ) :
    Annotated.value graph env 67 = ((inputCurvature env)^7).re := by
  calc
    _ = ((inputCurvature env)^6*inputCurvature env).re := by
      simp only [graph_node_67, graph_node_66, graph_node_65, graph_node_64, graph_power_6_re, graph_power_6_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_7_im (env : ℕ → ℝ) :
    Annotated.value graph env 70 = ((inputCurvature env)^7).im := by
  calc
    _ = ((inputCurvature env)^6*inputCurvature env).im := by
      simp only [graph_node_70, graph_node_69, graph_node_68, graph_power_6_re, graph_power_6_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_8_re (env : ℕ → ℝ) :
    Annotated.value graph env 74 = ((inputCurvature env)^8).re := by
  calc
    _ = ((inputCurvature env)^7*inputCurvature env).re := by
      simp only [graph_node_74, graph_node_73, graph_node_72, graph_node_71, graph_power_7_re, graph_power_7_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_8_im (env : ℕ → ℝ) :
    Annotated.value graph env 77 = ((inputCurvature env)^8).im := by
  calc
    _ = ((inputCurvature env)^7*inputCurvature env).im := by
      simp only [graph_node_77, graph_node_76, graph_node_75, graph_power_7_re, graph_power_7_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_9_re (env : ℕ → ℝ) :
    Annotated.value graph env 81 = ((inputCurvature env)^9).re := by
  calc
    _ = ((inputCurvature env)^8*inputCurvature env).re := by
      simp only [graph_node_81, graph_node_80, graph_node_79, graph_node_78, graph_power_8_re, graph_power_8_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_9_im (env : ℕ → ℝ) :
    Annotated.value graph env 84 = ((inputCurvature env)^9).im := by
  calc
    _ = ((inputCurvature env)^8*inputCurvature env).im := by
      simp only [graph_node_84, graph_node_83, graph_node_82, graph_power_8_re, graph_power_8_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_10_re (env : ℕ → ℝ) :
    Annotated.value graph env 88 = ((inputCurvature env)^10).re := by
  calc
    _ = ((inputCurvature env)^9*inputCurvature env).re := by
      simp only [graph_node_88, graph_node_87, graph_node_86, graph_node_85, graph_power_9_re, graph_power_9_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_10_im (env : ℕ → ℝ) :
    Annotated.value graph env 91 = ((inputCurvature env)^10).im := by
  calc
    _ = ((inputCurvature env)^9*inputCurvature env).im := by
      simp only [graph_node_91, graph_node_90, graph_node_89, graph_power_9_re, graph_power_9_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_11_re (env : ℕ → ℝ) :
    Annotated.value graph env 95 = ((inputCurvature env)^11).re := by
  calc
    _ = ((inputCurvature env)^10*inputCurvature env).re := by
      simp only [graph_node_95, graph_node_94, graph_node_93, graph_node_92, graph_power_10_re, graph_power_10_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_11_im (env : ℕ → ℝ) :
    Annotated.value graph env 98 = ((inputCurvature env)^11).im := by
  calc
    _ = ((inputCurvature env)^10*inputCurvature env).im := by
      simp only [graph_node_98, graph_node_97, graph_node_96, graph_power_10_re, graph_power_10_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_12_re (env : ℕ → ℝ) :
    Annotated.value graph env 102 = ((inputCurvature env)^12).re := by
  calc
    _ = ((inputCurvature env)^11*inputCurvature env).re := by
      simp only [graph_node_102, graph_node_101, graph_node_100, graph_node_99, graph_power_11_re, graph_power_11_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_12_im (env : ℕ → ℝ) :
    Annotated.value graph env 105 = ((inputCurvature env)^12).im := by
  calc
    _ = ((inputCurvature env)^11*inputCurvature env).im := by
      simp only [graph_node_105, graph_node_104, graph_node_103, graph_power_11_re, graph_power_11_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_13_re (env : ℕ → ℝ) :
    Annotated.value graph env 109 = ((inputCurvature env)^13).re := by
  calc
    _ = ((inputCurvature env)^12*inputCurvature env).re := by
      simp only [graph_node_109, graph_node_108, graph_node_107, graph_node_106, graph_power_12_re, graph_power_12_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_13_im (env : ℕ → ℝ) :
    Annotated.value graph env 112 = ((inputCurvature env)^13).im := by
  calc
    _ = ((inputCurvature env)^12*inputCurvature env).im := by
      simp only [graph_node_112, graph_node_111, graph_node_110, graph_power_12_re, graph_power_12_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_14_re (env : ℕ → ℝ) :
    Annotated.value graph env 116 = ((inputCurvature env)^14).re := by
  calc
    _ = ((inputCurvature env)^13*inputCurvature env).re := by
      simp only [graph_node_116, graph_node_115, graph_node_114, graph_node_113, graph_power_13_re, graph_power_13_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_14_im (env : ℕ → ℝ) :
    Annotated.value graph env 119 = ((inputCurvature env)^14).im := by
  calc
    _ = ((inputCurvature env)^13*inputCurvature env).im := by
      simp only [graph_node_119, graph_node_118, graph_node_117, graph_power_13_re, graph_power_13_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_15_re (env : ℕ → ℝ) :
    Annotated.value graph env 123 = ((inputCurvature env)^15).re := by
  calc
    _ = ((inputCurvature env)^14*inputCurvature env).re := by
      simp only [graph_node_123, graph_node_122, graph_node_121, graph_node_120, graph_power_14_re, graph_power_14_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_15_im (env : ℕ → ℝ) :
    Annotated.value graph env 126 = ((inputCurvature env)^15).im := by
  calc
    _ = ((inputCurvature env)^14*inputCurvature env).im := by
      simp only [graph_node_126, graph_node_125, graph_node_124, graph_power_14_re, graph_power_14_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_16_re (env : ℕ → ℝ) :
    Annotated.value graph env 130 = ((inputCurvature env)^16).re := by
  calc
    _ = ((inputCurvature env)^15*inputCurvature env).re := by
      simp only [graph_node_130, graph_node_129, graph_node_128, graph_node_127, graph_power_15_re, graph_power_15_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_16_im (env : ℕ → ℝ) :
    Annotated.value graph env 133 = ((inputCurvature env)^16).im := by
  calc
    _ = ((inputCurvature env)^15*inputCurvature env).im := by
      simp only [graph_node_133, graph_node_132, graph_node_131, graph_power_15_re, graph_power_15_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_17_re (env : ℕ → ℝ) :
    Annotated.value graph env 137 = ((inputCurvature env)^17).re := by
  calc
    _ = ((inputCurvature env)^16*inputCurvature env).re := by
      simp only [graph_node_137, graph_node_136, graph_node_135, graph_node_134, graph_power_16_re, graph_power_16_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_17_im (env : ℕ → ℝ) :
    Annotated.value graph env 140 = ((inputCurvature env)^17).im := by
  calc
    _ = ((inputCurvature env)^16*inputCurvature env).im := by
      simp only [graph_node_140, graph_node_139, graph_node_138, graph_power_16_re, graph_power_16_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_18_re (env : ℕ → ℝ) :
    Annotated.value graph env 144 = ((inputCurvature env)^18).re := by
  calc
    _ = ((inputCurvature env)^17*inputCurvature env).re := by
      simp only [graph_node_144, graph_node_143, graph_node_142, graph_node_141, graph_power_17_re, graph_power_17_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_18_im (env : ℕ → ℝ) :
    Annotated.value graph env 147 = ((inputCurvature env)^18).im := by
  calc
    _ = ((inputCurvature env)^17*inputCurvature env).im := by
      simp only [graph_node_147, graph_node_146, graph_node_145, graph_power_17_re, graph_power_17_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_19_re (env : ℕ → ℝ) :
    Annotated.value graph env 151 = ((inputCurvature env)^19).re := by
  calc
    _ = ((inputCurvature env)^18*inputCurvature env).re := by
      simp only [graph_node_151, graph_node_150, graph_node_149, graph_node_148, graph_power_18_re, graph_power_18_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_19_im (env : ℕ → ℝ) :
    Annotated.value graph env 154 = ((inputCurvature env)^19).im := by
  calc
    _ = ((inputCurvature env)^18*inputCurvature env).im := by
      simp only [graph_node_154, graph_node_153, graph_node_152, graph_power_18_re, graph_power_18_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_20_re (env : ℕ → ℝ) :
    Annotated.value graph env 158 = ((inputCurvature env)^20).re := by
  calc
    _ = ((inputCurvature env)^19*inputCurvature env).re := by
      simp only [graph_node_158, graph_node_157, graph_node_156, graph_node_155, graph_power_19_re, graph_power_19_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_20_im (env : ℕ → ℝ) :
    Annotated.value graph env 161 = ((inputCurvature env)^20).im := by
  calc
    _ = ((inputCurvature env)^19*inputCurvature env).im := by
      simp only [graph_node_161, graph_node_160, graph_node_159, graph_power_19_re, graph_power_19_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_21_re (env : ℕ → ℝ) :
    Annotated.value graph env 165 = ((inputCurvature env)^21).re := by
  calc
    _ = ((inputCurvature env)^20*inputCurvature env).re := by
      simp only [graph_node_165, graph_node_164, graph_node_163, graph_node_162, graph_power_20_re, graph_power_20_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_21_im (env : ℕ → ℝ) :
    Annotated.value graph env 168 = ((inputCurvature env)^21).im := by
  calc
    _ = ((inputCurvature env)^20*inputCurvature env).im := by
      simp only [graph_node_168, graph_node_167, graph_node_166, graph_power_20_re, graph_power_20_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_22_re (env : ℕ → ℝ) :
    Annotated.value graph env 172 = ((inputCurvature env)^22).re := by
  calc
    _ = ((inputCurvature env)^21*inputCurvature env).re := by
      simp only [graph_node_172, graph_node_171, graph_node_170, graph_node_169, graph_power_21_re, graph_power_21_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_22_im (env : ℕ → ℝ) :
    Annotated.value graph env 175 = ((inputCurvature env)^22).im := by
  calc
    _ = ((inputCurvature env)^21*inputCurvature env).im := by
      simp only [graph_node_175, graph_node_174, graph_node_173, graph_power_21_re, graph_power_21_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_23_re (env : ℕ → ℝ) :
    Annotated.value graph env 179 = ((inputCurvature env)^23).re := by
  calc
    _ = ((inputCurvature env)^22*inputCurvature env).re := by
      simp only [graph_node_179, graph_node_178, graph_node_177, graph_node_176, graph_power_22_re, graph_power_22_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_23_im (env : ℕ → ℝ) :
    Annotated.value graph env 182 = ((inputCurvature env)^23).im := by
  calc
    _ = ((inputCurvature env)^22*inputCurvature env).im := by
      simp only [graph_node_182, graph_node_181, graph_node_180, graph_power_22_re, graph_power_22_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_24_re (env : ℕ → ℝ) :
    Annotated.value graph env 186 = ((inputCurvature env)^24).re := by
  calc
    _ = ((inputCurvature env)^23*inputCurvature env).re := by
      simp only [graph_node_186, graph_node_185, graph_node_184, graph_node_183, graph_power_23_re, graph_power_23_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_24_im (env : ℕ → ℝ) :
    Annotated.value graph env 189 = ((inputCurvature env)^24).im := by
  calc
    _ = ((inputCurvature env)^23*inputCurvature env).im := by
      simp only [graph_node_189, graph_node_188, graph_node_187, graph_power_23_re, graph_power_23_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_25_re (env : ℕ → ℝ) :
    Annotated.value graph env 193 = ((inputCurvature env)^25).re := by
  calc
    _ = ((inputCurvature env)^24*inputCurvature env).re := by
      simp only [graph_node_193, graph_node_192, graph_node_191, graph_node_190, graph_power_24_re, graph_power_24_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_25_im (env : ℕ → ℝ) :
    Annotated.value graph env 196 = ((inputCurvature env)^25).im := by
  calc
    _ = ((inputCurvature env)^24*inputCurvature env).im := by
      simp only [graph_node_196, graph_node_195, graph_node_194, graph_power_24_re, graph_power_24_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_26_re (env : ℕ → ℝ) :
    Annotated.value graph env 200 = ((inputCurvature env)^26).re := by
  calc
    _ = ((inputCurvature env)^25*inputCurvature env).re := by
      simp only [graph_node_200, graph_node_199, graph_node_198, graph_node_197, graph_power_25_re, graph_power_25_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_26_im (env : ℕ → ℝ) :
    Annotated.value graph env 203 = ((inputCurvature env)^26).im := by
  calc
    _ = ((inputCurvature env)^25*inputCurvature env).im := by
      simp only [graph_node_203, graph_node_202, graph_node_201, graph_power_25_re, graph_power_25_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_27_re (env : ℕ → ℝ) :
    Annotated.value graph env 207 = ((inputCurvature env)^27).re := by
  calc
    _ = ((inputCurvature env)^26*inputCurvature env).re := by
      simp only [graph_node_207, graph_node_206, graph_node_205, graph_node_204, graph_power_26_re, graph_power_26_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_27_im (env : ℕ → ℝ) :
    Annotated.value graph env 210 = ((inputCurvature env)^27).im := by
  calc
    _ = ((inputCurvature env)^26*inputCurvature env).im := by
      simp only [graph_node_210, graph_node_209, graph_node_208, graph_power_26_re, graph_power_26_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_28_re (env : ℕ → ℝ) :
    Annotated.value graph env 214 = ((inputCurvature env)^28).re := by
  calc
    _ = ((inputCurvature env)^27*inputCurvature env).re := by
      simp only [graph_node_214, graph_node_213, graph_node_212, graph_node_211, graph_power_27_re, graph_power_27_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_28_im (env : ℕ → ℝ) :
    Annotated.value graph env 217 = ((inputCurvature env)^28).im := by
  calc
    _ = ((inputCurvature env)^27*inputCurvature env).im := by
      simp only [graph_node_217, graph_node_216, graph_node_215, graph_power_27_re, graph_power_27_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_29_re (env : ℕ → ℝ) :
    Annotated.value graph env 221 = ((inputCurvature env)^29).re := by
  calc
    _ = ((inputCurvature env)^28*inputCurvature env).re := by
      simp only [graph_node_221, graph_node_220, graph_node_219, graph_node_218, graph_power_28_re, graph_power_28_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_29_im (env : ℕ → ℝ) :
    Annotated.value graph env 224 = ((inputCurvature env)^29).im := by
  calc
    _ = ((inputCurvature env)^28*inputCurvature env).im := by
      simp only [graph_node_224, graph_node_223, graph_node_222, graph_power_28_re, graph_power_28_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_30_re (env : ℕ → ℝ) :
    Annotated.value graph env 228 = ((inputCurvature env)^30).re := by
  calc
    _ = ((inputCurvature env)^29*inputCurvature env).re := by
      simp only [graph_node_228, graph_node_227, graph_node_226, graph_node_225, graph_power_29_re, graph_power_29_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_30_im (env : ℕ → ℝ) :
    Annotated.value graph env 231 = ((inputCurvature env)^30).im := by
  calc
    _ = ((inputCurvature env)^29*inputCurvature env).im := by
      simp only [graph_node_231, graph_node_230, graph_node_229, graph_power_29_re, graph_power_29_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_31_re (env : ℕ → ℝ) :
    Annotated.value graph env 235 = ((inputCurvature env)^31).re := by
  calc
    _ = ((inputCurvature env)^30*inputCurvature env).re := by
      simp only [graph_node_235, graph_node_234, graph_node_233, graph_node_232, graph_power_30_re, graph_power_30_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_31_im (env : ℕ → ℝ) :
    Annotated.value graph env 238 = ((inputCurvature env)^31).im := by
  calc
    _ = ((inputCurvature env)^30*inputCurvature env).im := by
      simp only [graph_node_238, graph_node_237, graph_node_236, graph_power_30_re, graph_power_30_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_32_re (env : ℕ → ℝ) :
    Annotated.value graph env 242 = ((inputCurvature env)^32).re := by
  calc
    _ = ((inputCurvature env)^31*inputCurvature env).re := by
      simp only [graph_node_242, graph_node_241, graph_node_240, graph_node_239, graph_power_31_re, graph_power_31_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_32_im (env : ℕ → ℝ) :
    Annotated.value graph env 245 = ((inputCurvature env)^32).im := by
  calc
    _ = ((inputCurvature env)^31*inputCurvature env).im := by
      simp only [graph_node_245, graph_node_244, graph_node_243, graph_power_31_re, graph_power_31_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_33_re (env : ℕ → ℝ) :
    Annotated.value graph env 249 = ((inputCurvature env)^33).re := by
  calc
    _ = ((inputCurvature env)^32*inputCurvature env).re := by
      simp only [graph_node_249, graph_node_248, graph_node_247, graph_node_246, graph_power_32_re, graph_power_32_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_33_im (env : ℕ → ℝ) :
    Annotated.value graph env 252 = ((inputCurvature env)^33).im := by
  calc
    _ = ((inputCurvature env)^32*inputCurvature env).im := by
      simp only [graph_node_252, graph_node_251, graph_node_250, graph_power_32_re, graph_power_32_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_34_re (env : ℕ → ℝ) :
    Annotated.value graph env 256 = ((inputCurvature env)^34).re := by
  calc
    _ = ((inputCurvature env)^33*inputCurvature env).re := by
      simp only [graph_node_256, graph_node_255, graph_node_254, graph_node_253, graph_power_33_re, graph_power_33_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_34_im (env : ℕ → ℝ) :
    Annotated.value graph env 259 = ((inputCurvature env)^34).im := by
  calc
    _ = ((inputCurvature env)^33*inputCurvature env).im := by
      simp only [graph_node_259, graph_node_258, graph_node_257, graph_power_33_re, graph_power_33_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_35_re (env : ℕ → ℝ) :
    Annotated.value graph env 263 = ((inputCurvature env)^35).re := by
  calc
    _ = ((inputCurvature env)^34*inputCurvature env).re := by
      simp only [graph_node_263, graph_node_262, graph_node_261, graph_node_260, graph_power_34_re, graph_power_34_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_35_im (env : ℕ → ℝ) :
    Annotated.value graph env 266 = ((inputCurvature env)^35).im := by
  calc
    _ = ((inputCurvature env)^34*inputCurvature env).im := by
      simp only [graph_node_266, graph_node_265, graph_node_264, graph_power_34_re, graph_power_34_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_36_re (env : ℕ → ℝ) :
    Annotated.value graph env 270 = ((inputCurvature env)^36).re := by
  calc
    _ = ((inputCurvature env)^35*inputCurvature env).re := by
      simp only [graph_node_270, graph_node_269, graph_node_268, graph_node_267, graph_power_35_re, graph_power_35_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_36_im (env : ℕ → ℝ) :
    Annotated.value graph env 273 = ((inputCurvature env)^36).im := by
  calc
    _ = ((inputCurvature env)^35*inputCurvature env).im := by
      simp only [graph_node_273, graph_node_272, graph_node_271, graph_power_35_re, graph_power_35_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_zero_co_0 (env : ℕ → ℝ) :
    Annotated.value graph env 325 = cosTerm 0 (1:ℝ) := by
  simp only [graph_node_325, graph_node_322, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_co_1 (env : ℕ → ℝ) :
    Annotated.value graph env 326 = cosTerm 1 (1:ℝ) := by
  simp only [graph_node_326, graph_node_322, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_co_2 (env : ℕ → ℝ) :
    Annotated.value graph env 327 = cosTerm 2 (1:ℝ) := by
  simp only [graph_node_327, graph_node_322, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_co_3 (env : ℕ → ℝ) :
    Annotated.value graph env 328 = cosTerm 3 (1:ℝ) := by
  simp only [graph_node_328, graph_node_322, graph_node_288, graph_node_287, graph_node_286, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_co_4 (env : ℕ → ℝ) :
    Annotated.value graph env 329 = cosTerm 4 (1:ℝ) := by
  simp only [graph_node_329, graph_node_322, graph_node_294, graph_node_293, graph_node_292, graph_node_288, graph_node_287, graph_node_286, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_co_5 (env : ℕ → ℝ) :
    Annotated.value graph env 330 = cosTerm 5 (1:ℝ) := by
  simp only [graph_node_330, graph_node_322, graph_node_300, graph_node_299, graph_node_298, graph_node_294, graph_node_293, graph_node_292, graph_node_288, graph_node_287, graph_node_286, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_co_6 (env : ℕ → ℝ) :
    Annotated.value graph env 331 = cosTerm 6 (1:ℝ) := by
  simp only [graph_node_331, graph_node_322, graph_node_306, graph_node_305, graph_node_304, graph_node_300, graph_node_299, graph_node_298, graph_node_294, graph_node_293, graph_node_292, graph_node_288, graph_node_287, graph_node_286, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_co_7 (env : ℕ → ℝ) :
    Annotated.value graph env 332 = cosTerm 7 (1:ℝ) := by
  simp only [graph_node_332, graph_node_322, graph_node_312, graph_node_311, graph_node_310, graph_node_306, graph_node_305, graph_node_304, graph_node_300, graph_node_299, graph_node_298, graph_node_294, graph_node_293, graph_node_292, graph_node_288, graph_node_287, graph_node_286, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_co_8 (env : ℕ → ℝ) :
    Annotated.value graph env 333 = cosTerm 8 (1:ℝ) := by
  simp only [graph_node_333, graph_node_322, graph_node_318, graph_node_317, graph_node_316, graph_node_312, graph_node_311, graph_node_310, graph_node_306, graph_node_305, graph_node_304, graph_node_300, graph_node_299, graph_node_298, graph_node_294, graph_node_293, graph_node_292, graph_node_288, graph_node_287, graph_node_286, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_si_0 (env : ℕ → ℝ) :
    Annotated.value graph env 334 = sinTerm 0 (1:ℝ) := by
  simp only [graph_node_334, graph_node_324, graph_node_323, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_si_1 (env : ℕ → ℝ) :
    Annotated.value graph env 335 = sinTerm 1 (1:ℝ) := by
  simp only [graph_node_335, graph_node_324, graph_node_323, graph_node_279, graph_node_275, graph_node_274, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_si_2 (env : ℕ → ℝ) :
    Annotated.value graph env 336 = sinTerm 2 (1:ℝ) := by
  simp only [graph_node_336, graph_node_324, graph_node_323, graph_node_285, graph_node_284, graph_node_281, graph_node_280, graph_node_279, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_si_3 (env : ℕ → ℝ) :
    Annotated.value graph env 337 = sinTerm 3 (1:ℝ) := by
  simp only [graph_node_337, graph_node_324, graph_node_323, graph_node_291, graph_node_290, graph_node_289, graph_node_285, graph_node_284, graph_node_281, graph_node_280, graph_node_279, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_si_4 (env : ℕ → ℝ) :
    Annotated.value graph env 338 = sinTerm 4 (1:ℝ) := by
  simp only [graph_node_338, graph_node_324, graph_node_323, graph_node_297, graph_node_296, graph_node_295, graph_node_291, graph_node_290, graph_node_289, graph_node_285, graph_node_284, graph_node_281, graph_node_280, graph_node_279, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_si_5 (env : ℕ → ℝ) :
    Annotated.value graph env 339 = sinTerm 5 (1:ℝ) := by
  simp only [graph_node_339, graph_node_324, graph_node_323, graph_node_303, graph_node_302, graph_node_301, graph_node_297, graph_node_296, graph_node_295, graph_node_291, graph_node_290, graph_node_289, graph_node_285, graph_node_284, graph_node_281, graph_node_280, graph_node_279, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_si_6 (env : ℕ → ℝ) :
    Annotated.value graph env 340 = sinTerm 6 (1:ℝ) := by
  simp only [graph_node_340, graph_node_324, graph_node_323, graph_node_309, graph_node_308, graph_node_307, graph_node_303, graph_node_302, graph_node_301, graph_node_297, graph_node_296, graph_node_295, graph_node_291, graph_node_290, graph_node_289, graph_node_285, graph_node_284, graph_node_281, graph_node_280, graph_node_279, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_si_7 (env : ℕ → ℝ) :
    Annotated.value graph env 341 = sinTerm 7 (1:ℝ) := by
  simp only [graph_node_341, graph_node_324, graph_node_323, graph_node_315, graph_node_314, graph_node_313, graph_node_309, graph_node_308, graph_node_307, graph_node_303, graph_node_302, graph_node_301, graph_node_297, graph_node_296, graph_node_295, graph_node_291, graph_node_290, graph_node_289, graph_node_285, graph_node_284, graph_node_281, graph_node_280, graph_node_279, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_zero_si_8 (env : ℕ → ℝ) :
    Annotated.value graph env 342 = sinTerm 8 (1:ℝ) := by
  simp only [graph_node_342, graph_node_324, graph_node_323, graph_node_321, graph_node_320, graph_node_319, graph_node_315, graph_node_314, graph_node_313, graph_node_309, graph_node_308, graph_node_307, graph_node_303, graph_node_302, graph_node_301, graph_node_297, graph_node_296, graph_node_295, graph_node_291, graph_node_290, graph_node_289, graph_node_285, graph_node_284, graph_node_281, graph_node_280, graph_node_279, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_co_0 (env : ℕ → ℝ) :
    Annotated.value graph env 1392 = cosTerm 0 (env 3) := by
  simp only [graph_node_1392, graph_node_1388, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_co_1 (env : ℕ → ℝ) :
    Annotated.value graph env 1393 = cosTerm 1 (env 3) := by
  simp only [graph_node_1393, graph_node_1388, graph_node_1345, graph_node_1344, graph_node_277, graph_node_276, graph_node_274, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_co_2 (env : ℕ → ℝ) :
    Annotated.value graph env 1394 = cosTerm 2 (env 3) := by
  simp only [graph_node_1394, graph_node_1388, graph_node_1349, graph_node_1348, graph_node_1347, graph_node_1345, graph_node_1344, graph_node_280, graph_node_277, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_co_3 (env : ℕ → ℝ) :
    Annotated.value graph env 1395 = cosTerm 3 (env 3) := by
  simp only [graph_node_1395, graph_node_1388, graph_node_1354, graph_node_1353, graph_node_1352, graph_node_1349, graph_node_1348, graph_node_1347, graph_node_1345, graph_node_1344, graph_node_280, graph_node_277, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_co_4 (env : ℕ → ℝ) :
    Annotated.value graph env 1396 = cosTerm 4 (env 3) := by
  simp only [graph_node_1396, graph_node_1388, graph_node_1360, graph_node_1359, graph_node_1358, graph_node_1354, graph_node_1353, graph_node_1352, graph_node_1349, graph_node_1348, graph_node_1347, graph_node_1345, graph_node_1344, graph_node_280, graph_node_277, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_co_5 (env : ℕ → ℝ) :
    Annotated.value graph env 1397 = cosTerm 5 (env 3) := by
  simp only [graph_node_1397, graph_node_1388, graph_node_1366, graph_node_1365, graph_node_1364, graph_node_1360, graph_node_1359, graph_node_1358, graph_node_1354, graph_node_1353, graph_node_1352, graph_node_1349, graph_node_1348, graph_node_1347, graph_node_1345, graph_node_1344, graph_node_280, graph_node_277, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_co_6 (env : ℕ → ℝ) :
    Annotated.value graph env 1398 = cosTerm 6 (env 3) := by
  simp only [graph_node_1398, graph_node_1388, graph_node_1372, graph_node_1371, graph_node_1370, graph_node_1366, graph_node_1365, graph_node_1364, graph_node_1360, graph_node_1359, graph_node_1358, graph_node_1354, graph_node_1353, graph_node_1352, graph_node_1349, graph_node_1348, graph_node_1347, graph_node_1345, graph_node_1344, graph_node_280, graph_node_277, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_co_7 (env : ℕ → ℝ) :
    Annotated.value graph env 1399 = cosTerm 7 (env 3) := by
  simp only [graph_node_1399, graph_node_1388, graph_node_1378, graph_node_1377, graph_node_1376, graph_node_1372, graph_node_1371, graph_node_1370, graph_node_1366, graph_node_1365, graph_node_1364, graph_node_1360, graph_node_1359, graph_node_1358, graph_node_1354, graph_node_1353, graph_node_1352, graph_node_1349, graph_node_1348, graph_node_1347, graph_node_1345, graph_node_1344, graph_node_280, graph_node_277, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_co_8 (env : ℕ → ℝ) :
    Annotated.value graph env 1400 = cosTerm 8 (env 3) := by
  simp only [graph_node_1400, graph_node_1388, graph_node_1384, graph_node_1383, graph_node_1382, graph_node_1378, graph_node_1377, graph_node_1376, graph_node_1372, graph_node_1371, graph_node_1370, graph_node_1366, graph_node_1365, graph_node_1364, graph_node_1360, graph_node_1359, graph_node_1358, graph_node_1354, graph_node_1353, graph_node_1352, graph_node_1349, graph_node_1348, graph_node_1347, graph_node_1345, graph_node_1344, graph_node_280, graph_node_277, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [cosTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_si_0 (env : ℕ → ℝ) :
    Annotated.value graph env 1401 = sinTerm 0 (env 3) := by
  simp only [graph_node_1401, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_si_1 (env : ℕ → ℝ) :
    Annotated.value graph env 1402 = sinTerm 1 (env 3) := by
  simp only [graph_node_1402, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1346, graph_node_1344, graph_node_274, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_si_2 (env : ℕ → ℝ) :
    Annotated.value graph env 1403 = sinTerm 2 (env 3) := by
  simp only [graph_node_1403, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1351, graph_node_1350, graph_node_1347, graph_node_1346, graph_node_1344, graph_node_280, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_si_3 (env : ℕ → ℝ) :
    Annotated.value graph env 1404 = sinTerm 3 (env 3) := by
  simp only [graph_node_1404, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1357, graph_node_1356, graph_node_1355, graph_node_1351, graph_node_1350, graph_node_1347, graph_node_1346, graph_node_1344, graph_node_280, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_si_4 (env : ℕ → ℝ) :
    Annotated.value graph env 1405 = sinTerm 4 (env 3) := by
  simp only [graph_node_1405, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1363, graph_node_1362, graph_node_1361, graph_node_1357, graph_node_1356, graph_node_1355, graph_node_1351, graph_node_1350, graph_node_1347, graph_node_1346, graph_node_1344, graph_node_280, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_si_5 (env : ℕ → ℝ) :
    Annotated.value graph env 1406 = sinTerm 5 (env 3) := by
  simp only [graph_node_1406, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1369, graph_node_1368, graph_node_1367, graph_node_1363, graph_node_1362, graph_node_1361, graph_node_1357, graph_node_1356, graph_node_1355, graph_node_1351, graph_node_1350, graph_node_1347, graph_node_1346, graph_node_1344, graph_node_280, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_si_6 (env : ℕ → ℝ) :
    Annotated.value graph env 1407 = sinTerm 6 (env 3) := by
  simp only [graph_node_1407, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1375, graph_node_1374, graph_node_1373, graph_node_1369, graph_node_1368, graph_node_1367, graph_node_1363, graph_node_1362, graph_node_1361, graph_node_1357, graph_node_1356, graph_node_1355, graph_node_1351, graph_node_1350, graph_node_1347, graph_node_1346, graph_node_1344, graph_node_280, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_si_7 (env : ℕ → ℝ) :
    Annotated.value graph env 1408 = sinTerm 7 (env 3) := by
  simp only [graph_node_1408, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1381, graph_node_1380, graph_node_1379, graph_node_1375, graph_node_1374, graph_node_1373, graph_node_1369, graph_node_1368, graph_node_1367, graph_node_1363, graph_node_1362, graph_node_1361, graph_node_1357, graph_node_1356, graph_node_1355, graph_node_1351, graph_node_1350, graph_node_1347, graph_node_1346, graph_node_1344, graph_node_280, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_interior_si_8 (env : ℕ → ℝ) :
    Annotated.value graph env 1409 = sinTerm 8 (env 3) := by
  simp only [graph_node_1409, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1387, graph_node_1386, graph_node_1385, graph_node_1381, graph_node_1380, graph_node_1379, graph_node_1375, graph_node_1374, graph_node_1373, graph_node_1369, graph_node_1368, graph_node_1367, graph_node_1363, graph_node_1362, graph_node_1361, graph_node_1357, graph_node_1356, graph_node_1355, graph_node_1351, graph_node_1350, graph_node_1347, graph_node_1346, graph_node_1344, graph_node_280, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_3]
  norm_num [sinTerm, Erdos513.Theta.oddCosine, oddSine] <;> ring_nf <;> simp

theorem graph_p_1 (env : ℕ → ℝ) :
    Annotated.value graph env 568 = pCoeff 1 (env 2) := by
  simp only [graph_node_568, graph_node_567, graph_node_5, graph_node_4, graph_node_2]
  norm_num [pCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_p_2 (env : ℕ → ℝ) :
    Annotated.value graph env 603 = pCoeff 2 (env 2) := by
  simp only [graph_node_603, graph_node_602, graph_node_601, graph_node_600, graph_node_514, graph_node_513, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [pCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_p_3 (env : ℕ → ℝ) :
    Annotated.value graph env 653 = pCoeff 3 (env 2) := by
  simp only [graph_node_653, graph_node_652, graph_node_651, graph_node_650, graph_node_649, graph_node_648, graph_node_517, graph_node_516, graph_node_514, graph_node_513, graph_node_276, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [pCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_p_4 (env : ℕ → ℝ) :
    Annotated.value graph env 713 = pCoeff 4 (env 2) := by
  simp only [graph_node_713, graph_node_712, graph_node_711, graph_node_710, graph_node_709, graph_node_708, graph_node_707, graph_node_524, graph_node_523, graph_node_522, graph_node_517, graph_node_516, graph_node_514, graph_node_513, graph_node_276, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [pCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_p_5 (env : ℕ → ℝ) :
    Annotated.value graph env 785 = pCoeff 5 (env 2) := by
  simp only [graph_node_785, graph_node_784, graph_node_783, graph_node_782, graph_node_781, graph_node_780, graph_node_779, graph_node_778, graph_node_777, graph_node_776, graph_node_775, graph_node_533, graph_node_532, graph_node_531, graph_node_524, graph_node_523, graph_node_522, graph_node_517, graph_node_516, graph_node_514, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [pCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_p_6 (env : ℕ → ℝ) :
    Annotated.value graph env 865 = pCoeff 6 (env 2) := by
  simp only [graph_node_865, graph_node_864, graph_node_863, graph_node_862, graph_node_861, graph_node_860, graph_node_859, graph_node_858, graph_node_857, graph_node_856, graph_node_855, graph_node_854, graph_node_775, graph_node_591, graph_node_542, graph_node_541, graph_node_540, graph_node_533, graph_node_532, graph_node_531, graph_node_524, graph_node_523, graph_node_522, graph_node_517, graph_node_516, graph_node_514, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [pCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_p_7 (env : ℕ → ℝ) :
    Annotated.value graph env 957 = pCoeff 7 (env 2) := by
  simp only [graph_node_957, graph_node_956, graph_node_955, graph_node_954, graph_node_953, graph_node_952, graph_node_951, graph_node_950, graph_node_949, graph_node_948, graph_node_947, graph_node_946, graph_node_945, graph_node_944, graph_node_943, graph_node_775, graph_node_591, graph_node_551, graph_node_550, graph_node_549, graph_node_542, graph_node_541, graph_node_540, graph_node_533, graph_node_532, graph_node_531, graph_node_524, graph_node_523, graph_node_522, graph_node_517, graph_node_516, graph_node_514, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [pCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_p_8 (env : ℕ → ℝ) :
    Annotated.value graph env 1059 = pCoeff 8 (env 2) := by
  simp only [graph_node_1059, graph_node_1058, graph_node_1057, graph_node_1056, graph_node_1055, graph_node_1054, graph_node_1053, graph_node_1052, graph_node_1051, graph_node_1050, graph_node_1049, graph_node_1048, graph_node_1047, graph_node_1046, graph_node_1045, graph_node_1044, graph_node_943, graph_node_775, graph_node_757, graph_node_591, graph_node_560, graph_node_559, graph_node_558, graph_node_551, graph_node_550, graph_node_549, graph_node_542, graph_node_541, graph_node_540, graph_node_533, graph_node_532, graph_node_531, graph_node_524, graph_node_523, graph_node_522, graph_node_517, graph_node_516, graph_node_514, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [pCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_s_1 (env : ℕ → ℝ) :
    Annotated.value graph env 568 = sCoeff 1 (env 2) := by
  simp only [graph_node_568, graph_node_567, graph_node_5, graph_node_4, graph_node_2]
  norm_num [sCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_s_2 (env : ℕ → ℝ) :
    Annotated.value graph env 605 = sCoeff 2 (env 2) := by
  simp only [graph_node_605, graph_node_604, graph_node_601, graph_node_600, graph_node_515, graph_node_513, graph_node_12, graph_node_5, graph_node_4, graph_node_2]
  norm_num [sCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_s_3 (env : ℕ → ℝ) :
    Annotated.value graph env 657 = sCoeff 3 (env 2) := by
  simp only [graph_node_657, graph_node_656, graph_node_655, graph_node_654, graph_node_649, graph_node_648, graph_node_519, graph_node_518, graph_node_515, graph_node_513, graph_node_276, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [sCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_s_4 (env : ℕ → ℝ) :
    Annotated.value graph env 719 = sCoeff 4 (env 2) := by
  simp only [graph_node_719, graph_node_718, graph_node_717, graph_node_716, graph_node_715, graph_node_714, graph_node_707, graph_node_527, graph_node_526, graph_node_525, graph_node_519, graph_node_518, graph_node_515, graph_node_513, graph_node_276, graph_node_275, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [sCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_s_5 (env : ℕ → ℝ) :
    Annotated.value graph env 793 = sCoeff 5 (env 2) := by
  simp only [graph_node_793, graph_node_792, graph_node_791, graph_node_790, graph_node_789, graph_node_788, graph_node_787, graph_node_786, graph_node_777, graph_node_776, graph_node_775, graph_node_536, graph_node_535, graph_node_534, graph_node_527, graph_node_526, graph_node_525, graph_node_519, graph_node_518, graph_node_515, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [sCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_s_6 (env : ℕ → ℝ) :
    Annotated.value graph env 875 = sCoeff 6 (env 2) := by
  simp only [graph_node_875, graph_node_874, graph_node_873, graph_node_872, graph_node_871, graph_node_870, graph_node_869, graph_node_868, graph_node_867, graph_node_866, graph_node_855, graph_node_854, graph_node_775, graph_node_591, graph_node_545, graph_node_544, graph_node_543, graph_node_536, graph_node_535, graph_node_534, graph_node_527, graph_node_526, graph_node_525, graph_node_519, graph_node_518, graph_node_515, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [sCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_s_7 (env : ℕ → ℝ) :
    Annotated.value graph env 969 = sCoeff 7 (env 2) := by
  simp only [graph_node_969, graph_node_968, graph_node_967, graph_node_966, graph_node_965, graph_node_964, graph_node_963, graph_node_962, graph_node_961, graph_node_960, graph_node_959, graph_node_958, graph_node_945, graph_node_944, graph_node_943, graph_node_775, graph_node_591, graph_node_554, graph_node_553, graph_node_552, graph_node_545, graph_node_544, graph_node_543, graph_node_536, graph_node_535, graph_node_534, graph_node_527, graph_node_526, graph_node_525, graph_node_519, graph_node_518, graph_node_515, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [sCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_s_8 (env : ℕ → ℝ) :
    Annotated.value graph env 1073 = sCoeff 8 (env 2) := by
  simp only [graph_node_1073, graph_node_1072, graph_node_1071, graph_node_1070, graph_node_1069, graph_node_1068, graph_node_1067, graph_node_1066, graph_node_1065, graph_node_1064, graph_node_1063, graph_node_1062, graph_node_1061, graph_node_1060, graph_node_1045, graph_node_1044, graph_node_943, graph_node_775, graph_node_757, graph_node_591, graph_node_563, graph_node_562, graph_node_561, graph_node_554, graph_node_553, graph_node_552, graph_node_545, graph_node_544, graph_node_543, graph_node_536, graph_node_535, graph_node_534, graph_node_527, graph_node_526, graph_node_525, graph_node_519, graph_node_518, graph_node_515, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_5, graph_node_4, graph_node_2]
  norm_num [sCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_k_2 (env : ℕ → ℝ) :
    Annotated.value graph env 640 = kCoeff 2 (env 2) := by
  simp only [graph_node_640, graph_node_513, graph_node_12, graph_node_4, graph_node_2]
  norm_num [kCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_k_3 (env : ℕ → ℝ) :
    Annotated.value graph env 696 = kCoeff 3 (env 2) := by
  simp only [graph_node_696, graph_node_695, graph_node_694, graph_node_693, graph_node_692, graph_node_591, graph_node_521, graph_node_520, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_2]
  norm_num [kCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_k_4 (env : ℕ → ℝ) :
    Annotated.value graph env 764 = kCoeff 4 (env 2) := by
  simp only [graph_node_764, graph_node_763, graph_node_762, graph_node_761, graph_node_760, graph_node_759, graph_node_758, graph_node_757, graph_node_756, graph_node_755, graph_node_754, graph_node_694, graph_node_692, graph_node_631, graph_node_591, graph_node_530, graph_node_529, graph_node_528, graph_node_521, graph_node_520, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_2]
  norm_num [kCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_k_5 (env : ℕ → ℝ) :
    Annotated.value graph env 843 = kCoeff 5 (env 2) := by
  simp only [graph_node_843, graph_node_842, graph_node_841, graph_node_840, graph_node_839, graph_node_838, graph_node_837, graph_node_836, graph_node_835, graph_node_834, graph_node_833, graph_node_832, graph_node_831, graph_node_830, graph_node_829, graph_node_828, graph_node_775, graph_node_760, graph_node_758, graph_node_757, graph_node_755, graph_node_754, graph_node_694, graph_node_692, graph_node_631, graph_node_591, graph_node_539, graph_node_538, graph_node_537, graph_node_530, graph_node_529, graph_node_528, graph_node_521, graph_node_520, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_2]
  norm_num [kCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_k_6 (env : ℕ → ℝ) :
    Annotated.value graph env 932 = kCoeff 6 (env 2) := by
  simp only [graph_node_932, graph_node_931, graph_node_930, graph_node_929, graph_node_928, graph_node_927, graph_node_926, graph_node_925, graph_node_924, graph_node_923, graph_node_922, graph_node_921, graph_node_920, graph_node_919, graph_node_918, graph_node_917, graph_node_916, graph_node_915, graph_node_914, graph_node_913, graph_node_912, graph_node_911, graph_node_910, graph_node_836, graph_node_834, graph_node_832, graph_node_831, graph_node_829, graph_node_828, graph_node_775, graph_node_760, graph_node_758, graph_node_757, graph_node_755, graph_node_754, graph_node_745, graph_node_694, graph_node_692, graph_node_631, graph_node_591, graph_node_548, graph_node_547, graph_node_546, graph_node_539, graph_node_538, graph_node_537, graph_node_530, graph_node_529, graph_node_528, graph_node_521, graph_node_520, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_2]
  norm_num [kCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_k_7 (env : ℕ → ℝ) :
    Annotated.value graph env 1033 = kCoeff 7 (env 2) := by
  simp only [graph_node_1033, graph_node_1032, graph_node_1031, graph_node_1030, graph_node_1029, graph_node_1028, graph_node_1027, graph_node_1026, graph_node_1025, graph_node_1024, graph_node_1023, graph_node_1022, graph_node_1021, graph_node_1020, graph_node_1019, graph_node_1018, graph_node_1017, graph_node_1016, graph_node_1015, graph_node_1014, graph_node_1013, graph_node_1012, graph_node_1011, graph_node_1010, graph_node_1009, graph_node_1008, graph_node_1007, graph_node_1006, graph_node_1005, graph_node_1004, graph_node_1003, graph_node_943, graph_node_921, graph_node_919, graph_node_917, graph_node_915, graph_node_914, graph_node_912, graph_node_911, graph_node_910, graph_node_836, graph_node_834, graph_node_832, graph_node_831, graph_node_829, graph_node_828, graph_node_775, graph_node_760, graph_node_758, graph_node_757, graph_node_755, graph_node_754, graph_node_745, graph_node_694, graph_node_692, graph_node_683, graph_node_631, graph_node_591, graph_node_557, graph_node_556, graph_node_555, graph_node_548, graph_node_547, graph_node_546, graph_node_539, graph_node_538, graph_node_537, graph_node_530, graph_node_529, graph_node_528, graph_node_521, graph_node_520, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_2]
  norm_num [kCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

theorem graph_k_8 (env : ℕ → ℝ) :
    Annotated.value graph env 1147 = kCoeff 8 (env 2) := by
  simp only [graph_node_1147, graph_node_1146, graph_node_1145, graph_node_1144, graph_node_1143, graph_node_1142, graph_node_1141, graph_node_1140, graph_node_1139, graph_node_1138, graph_node_1137, graph_node_1136, graph_node_1135, graph_node_1134, graph_node_1133, graph_node_1132, graph_node_1131, graph_node_1130, graph_node_1129, graph_node_1128, graph_node_1127, graph_node_1126, graph_node_1125, graph_node_1124, graph_node_1123, graph_node_1122, graph_node_1121, graph_node_1120, graph_node_1119, graph_node_1118, graph_node_1117, graph_node_1116, graph_node_1115, graph_node_1114, graph_node_1113, graph_node_1112, graph_node_1111, graph_node_1110, graph_node_1109, graph_node_1108, graph_node_1017, graph_node_1015, graph_node_1013, graph_node_1012, graph_node_1010, graph_node_1009, graph_node_1007, graph_node_1005, graph_node_1004, graph_node_1003, graph_node_943, graph_node_921, graph_node_919, graph_node_917, graph_node_915, graph_node_914, graph_node_912, graph_node_911, graph_node_910, graph_node_836, graph_node_834, graph_node_832, graph_node_831, graph_node_829, graph_node_828, graph_node_775, graph_node_760, graph_node_758, graph_node_757, graph_node_755, graph_node_754, graph_node_745, graph_node_694, graph_node_692, graph_node_683, graph_node_631, graph_node_591, graph_node_566, graph_node_565, graph_node_564, graph_node_557, graph_node_556, graph_node_555, graph_node_548, graph_node_547, graph_node_546, graph_node_539, graph_node_538, graph_node_537, graph_node_530, graph_node_529, graph_node_528, graph_node_521, graph_node_520, graph_node_513, graph_node_276, graph_node_274, graph_node_12, graph_node_7, graph_node_4, graph_node_2]
  norm_num [kCoeff, frequencyCos, frequencySin, chebyshev, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose] <;> ring_nf <;> simp

end Erdos513.Certificates.Spectral
