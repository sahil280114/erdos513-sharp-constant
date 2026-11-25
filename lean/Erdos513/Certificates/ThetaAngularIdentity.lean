import Erdos513.Certificates.ThetaAngularNodes
import Erdos513.ThetaAngularJets

/-! Section 4 angular-sign certificate. These proposed integer enclosures and
graph equations are checked by Lean's kernel; the generator is untrusted.
Original formulas: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaAngular
open Erdos513.Certificates.IntervalKernel


open Erdos513.ThetaAngularJets

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable def inputCurvature (env : ℕ → ℝ) : ℂ := (env 0:ℂ)*Erdos513.Theta.arc (env 1)

theorem graph_curvature_re (env : ℕ → ℝ) :
    Annotated.value graph env 17 = (inputCurvature env).re := by
  simp only [graph_node_17, graph_node_16, graph_node_15, graph_node_14, graph_node_13, graph_node_12, graph_node_11, graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_4, graph_node_3, graph_node_1, graph_node_0]
  simp [inputCurvature,Erdos513.Theta.arc,Complex.mul_re,Complex.mul_im]
  ring

theorem graph_curvature_im (env : ℕ → ℝ) :
    Annotated.value graph env 20 = (inputCurvature env).im := by
  simp only [graph_node_20, graph_node_19, graph_node_18, graph_node_13, graph_node_12, graph_node_11, graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_4, graph_node_3, graph_node_1, graph_node_0]
  simp [inputCurvature,Erdos513.Theta.arc,Complex.mul_re,Complex.mul_im]
  ring

theorem graph_power_0_re (env : ℕ → ℝ) :
    Annotated.value graph env 3 = ((inputCurvature env)^0).re := by
  simp [graph_node_3]

theorem graph_power_0_im (env : ℕ → ℝ) :
    Annotated.value graph env 4 = ((inputCurvature env)^0).im := by
  simp [graph_node_4]

theorem graph_power_1_re (env : ℕ → ℝ) :
    Annotated.value graph env 24 = ((inputCurvature env)^1).re := by
  calc
    _ = ((inputCurvature env)^0*inputCurvature env).re := by
      simp only [graph_node_24, graph_node_23, graph_node_22, graph_node_21, graph_power_0_re, graph_power_0_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_1_im (env : ℕ → ℝ) :
    Annotated.value graph env 27 = ((inputCurvature env)^1).im := by
  calc
    _ = ((inputCurvature env)^0*inputCurvature env).im := by
      simp only [graph_node_27, graph_node_26, graph_node_25, graph_power_0_re, graph_power_0_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_2_re (env : ℕ → ℝ) :
    Annotated.value graph env 31 = ((inputCurvature env)^2).re := by
  calc
    _ = ((inputCurvature env)^1*inputCurvature env).re := by
      simp only [graph_node_31, graph_node_30, graph_node_29, graph_node_28, graph_curvature_re, graph_curvature_im, graph_power_1_re, graph_power_1_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_2_im (env : ℕ → ℝ) :
    Annotated.value graph env 34 = ((inputCurvature env)^2).im := by
  calc
    _ = ((inputCurvature env)^1*inputCurvature env).im := by
      simp only [graph_node_34, graph_node_33, graph_node_32, graph_curvature_re, graph_curvature_im, graph_power_1_re, graph_power_1_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_3_re (env : ℕ → ℝ) :
    Annotated.value graph env 38 = ((inputCurvature env)^3).re := by
  calc
    _ = ((inputCurvature env)^2*inputCurvature env).re := by
      simp only [graph_node_38, graph_node_37, graph_node_36, graph_node_35, graph_curvature_re, graph_curvature_im, graph_power_2_re, graph_power_2_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_3_im (env : ℕ → ℝ) :
    Annotated.value graph env 41 = ((inputCurvature env)^3).im := by
  calc
    _ = ((inputCurvature env)^2*inputCurvature env).im := by
      simp only [graph_node_41, graph_node_40, graph_node_39, graph_curvature_re, graph_curvature_im, graph_power_2_re, graph_power_2_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_4_re (env : ℕ → ℝ) :
    Annotated.value graph env 45 = ((inputCurvature env)^4).re := by
  calc
    _ = ((inputCurvature env)^3*inputCurvature env).re := by
      simp only [graph_node_45, graph_node_44, graph_node_43, graph_node_42, graph_curvature_re, graph_curvature_im, graph_power_3_re, graph_power_3_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_4_im (env : ℕ → ℝ) :
    Annotated.value graph env 48 = ((inputCurvature env)^4).im := by
  calc
    _ = ((inputCurvature env)^3*inputCurvature env).im := by
      simp only [graph_node_48, graph_node_47, graph_node_46, graph_curvature_re, graph_curvature_im, graph_power_3_re, graph_power_3_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_5_re (env : ℕ → ℝ) :
    Annotated.value graph env 52 = ((inputCurvature env)^5).re := by
  calc
    _ = ((inputCurvature env)^4*inputCurvature env).re := by
      simp only [graph_node_52, graph_node_51, graph_node_50, graph_node_49, graph_curvature_re, graph_curvature_im, graph_power_4_re, graph_power_4_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_5_im (env : ℕ → ℝ) :
    Annotated.value graph env 55 = ((inputCurvature env)^5).im := by
  calc
    _ = ((inputCurvature env)^4*inputCurvature env).im := by
      simp only [graph_node_55, graph_node_54, graph_node_53, graph_curvature_re, graph_curvature_im, graph_power_4_re, graph_power_4_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_6_re (env : ℕ → ℝ) :
    Annotated.value graph env 59 = ((inputCurvature env)^6).re := by
  calc
    _ = ((inputCurvature env)^5*inputCurvature env).re := by
      simp only [graph_node_59, graph_node_58, graph_node_57, graph_node_56, graph_curvature_re, graph_curvature_im, graph_power_5_re, graph_power_5_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_6_im (env : ℕ → ℝ) :
    Annotated.value graph env 62 = ((inputCurvature env)^6).im := by
  calc
    _ = ((inputCurvature env)^5*inputCurvature env).im := by
      simp only [graph_node_62, graph_node_61, graph_node_60, graph_curvature_re, graph_curvature_im, graph_power_5_re, graph_power_5_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_7_re (env : ℕ → ℝ) :
    Annotated.value graph env 66 = ((inputCurvature env)^7).re := by
  calc
    _ = ((inputCurvature env)^6*inputCurvature env).re := by
      simp only [graph_node_66, graph_node_65, graph_node_64, graph_node_63, graph_curvature_re, graph_curvature_im, graph_power_6_re, graph_power_6_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_7_im (env : ℕ → ℝ) :
    Annotated.value graph env 69 = ((inputCurvature env)^7).im := by
  calc
    _ = ((inputCurvature env)^6*inputCurvature env).im := by
      simp only [graph_node_69, graph_node_68, graph_node_67, graph_curvature_re, graph_curvature_im, graph_power_6_re, graph_power_6_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_8_re (env : ℕ → ℝ) :
    Annotated.value graph env 73 = ((inputCurvature env)^8).re := by
  calc
    _ = ((inputCurvature env)^7*inputCurvature env).re := by
      simp only [graph_node_73, graph_node_72, graph_node_71, graph_node_70, graph_curvature_re, graph_curvature_im, graph_power_7_re, graph_power_7_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_8_im (env : ℕ → ℝ) :
    Annotated.value graph env 76 = ((inputCurvature env)^8).im := by
  calc
    _ = ((inputCurvature env)^7*inputCurvature env).im := by
      simp only [graph_node_76, graph_node_75, graph_node_74, graph_curvature_re, graph_curvature_im, graph_power_7_re, graph_power_7_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_9_re (env : ℕ → ℝ) :
    Annotated.value graph env 80 = ((inputCurvature env)^9).re := by
  calc
    _ = ((inputCurvature env)^8*inputCurvature env).re := by
      simp only [graph_node_80, graph_node_79, graph_node_78, graph_node_77, graph_curvature_re, graph_curvature_im, graph_power_8_re, graph_power_8_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_9_im (env : ℕ → ℝ) :
    Annotated.value graph env 83 = ((inputCurvature env)^9).im := by
  calc
    _ = ((inputCurvature env)^8*inputCurvature env).im := by
      simp only [graph_node_83, graph_node_82, graph_node_81, graph_curvature_re, graph_curvature_im, graph_power_8_re, graph_power_8_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_10_re (env : ℕ → ℝ) :
    Annotated.value graph env 87 = ((inputCurvature env)^10).re := by
  calc
    _ = ((inputCurvature env)^9*inputCurvature env).re := by
      simp only [graph_node_87, graph_node_86, graph_node_85, graph_node_84, graph_curvature_re, graph_curvature_im, graph_power_9_re, graph_power_9_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_10_im (env : ℕ → ℝ) :
    Annotated.value graph env 90 = ((inputCurvature env)^10).im := by
  calc
    _ = ((inputCurvature env)^9*inputCurvature env).im := by
      simp only [graph_node_90, graph_node_89, graph_node_88, graph_curvature_re, graph_curvature_im, graph_power_9_re, graph_power_9_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_11_re (env : ℕ → ℝ) :
    Annotated.value graph env 94 = ((inputCurvature env)^11).re := by
  calc
    _ = ((inputCurvature env)^10*inputCurvature env).re := by
      simp only [graph_node_94, graph_node_93, graph_node_92, graph_node_91, graph_curvature_re, graph_curvature_im, graph_power_10_re, graph_power_10_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_11_im (env : ℕ → ℝ) :
    Annotated.value graph env 97 = ((inputCurvature env)^11).im := by
  calc
    _ = ((inputCurvature env)^10*inputCurvature env).im := by
      simp only [graph_node_97, graph_node_96, graph_node_95, graph_curvature_re, graph_curvature_im, graph_power_10_re, graph_power_10_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_12_re (env : ℕ → ℝ) :
    Annotated.value graph env 101 = ((inputCurvature env)^12).re := by
  calc
    _ = ((inputCurvature env)^11*inputCurvature env).re := by
      simp only [graph_node_101, graph_node_100, graph_node_99, graph_node_98, graph_curvature_re, graph_curvature_im, graph_power_11_re, graph_power_11_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_12_im (env : ℕ → ℝ) :
    Annotated.value graph env 104 = ((inputCurvature env)^12).im := by
  calc
    _ = ((inputCurvature env)^11*inputCurvature env).im := by
      simp only [graph_node_104, graph_node_103, graph_node_102, graph_curvature_re, graph_curvature_im, graph_power_11_re, graph_power_11_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_13_re (env : ℕ → ℝ) :
    Annotated.value graph env 108 = ((inputCurvature env)^13).re := by
  calc
    _ = ((inputCurvature env)^12*inputCurvature env).re := by
      simp only [graph_node_108, graph_node_107, graph_node_106, graph_node_105, graph_curvature_re, graph_curvature_im, graph_power_12_re, graph_power_12_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_13_im (env : ℕ → ℝ) :
    Annotated.value graph env 111 = ((inputCurvature env)^13).im := by
  calc
    _ = ((inputCurvature env)^12*inputCurvature env).im := by
      simp only [graph_node_111, graph_node_110, graph_node_109, graph_curvature_re, graph_curvature_im, graph_power_12_re, graph_power_12_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_14_re (env : ℕ → ℝ) :
    Annotated.value graph env 115 = ((inputCurvature env)^14).re := by
  calc
    _ = ((inputCurvature env)^13*inputCurvature env).re := by
      simp only [graph_node_115, graph_node_114, graph_node_113, graph_node_112, graph_curvature_re, graph_curvature_im, graph_power_13_re, graph_power_13_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_14_im (env : ℕ → ℝ) :
    Annotated.value graph env 118 = ((inputCurvature env)^14).im := by
  calc
    _ = ((inputCurvature env)^13*inputCurvature env).im := by
      simp only [graph_node_118, graph_node_117, graph_node_116, graph_curvature_re, graph_curvature_im, graph_power_13_re, graph_power_13_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_15_re (env : ℕ → ℝ) :
    Annotated.value graph env 122 = ((inputCurvature env)^15).re := by
  calc
    _ = ((inputCurvature env)^14*inputCurvature env).re := by
      simp only [graph_node_122, graph_node_121, graph_node_120, graph_node_119, graph_curvature_re, graph_curvature_im, graph_power_14_re, graph_power_14_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_15_im (env : ℕ → ℝ) :
    Annotated.value graph env 125 = ((inputCurvature env)^15).im := by
  calc
    _ = ((inputCurvature env)^14*inputCurvature env).im := by
      simp only [graph_node_125, graph_node_124, graph_node_123, graph_curvature_re, graph_curvature_im, graph_power_14_re, graph_power_14_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_16_re (env : ℕ → ℝ) :
    Annotated.value graph env 129 = ((inputCurvature env)^16).re := by
  calc
    _ = ((inputCurvature env)^15*inputCurvature env).re := by
      simp only [graph_node_129, graph_node_128, graph_node_127, graph_node_126, graph_curvature_re, graph_curvature_im, graph_power_15_re, graph_power_15_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_16_im (env : ℕ → ℝ) :
    Annotated.value graph env 132 = ((inputCurvature env)^16).im := by
  calc
    _ = ((inputCurvature env)^15*inputCurvature env).im := by
      simp only [graph_node_132, graph_node_131, graph_node_130, graph_curvature_re, graph_curvature_im, graph_power_15_re, graph_power_15_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_17_re (env : ℕ → ℝ) :
    Annotated.value graph env 136 = ((inputCurvature env)^17).re := by
  calc
    _ = ((inputCurvature env)^16*inputCurvature env).re := by
      simp only [graph_node_136, graph_node_135, graph_node_134, graph_node_133, graph_curvature_re, graph_curvature_im, graph_power_16_re, graph_power_16_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_17_im (env : ℕ → ℝ) :
    Annotated.value graph env 139 = ((inputCurvature env)^17).im := by
  calc
    _ = ((inputCurvature env)^16*inputCurvature env).im := by
      simp only [graph_node_139, graph_node_138, graph_node_137, graph_curvature_re, graph_curvature_im, graph_power_16_re, graph_power_16_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_18_re (env : ℕ → ℝ) :
    Annotated.value graph env 143 = ((inputCurvature env)^18).re := by
  calc
    _ = ((inputCurvature env)^17*inputCurvature env).re := by
      simp only [graph_node_143, graph_node_142, graph_node_141, graph_node_140, graph_curvature_re, graph_curvature_im, graph_power_17_re, graph_power_17_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_18_im (env : ℕ → ℝ) :
    Annotated.value graph env 146 = ((inputCurvature env)^18).im := by
  calc
    _ = ((inputCurvature env)^17*inputCurvature env).im := by
      simp only [graph_node_146, graph_node_145, graph_node_144, graph_curvature_re, graph_curvature_im, graph_power_17_re, graph_power_17_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_19_re (env : ℕ → ℝ) :
    Annotated.value graph env 150 = ((inputCurvature env)^19).re := by
  calc
    _ = ((inputCurvature env)^18*inputCurvature env).re := by
      simp only [graph_node_150, graph_node_149, graph_node_148, graph_node_147, graph_curvature_re, graph_curvature_im, graph_power_18_re, graph_power_18_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_19_im (env : ℕ → ℝ) :
    Annotated.value graph env 153 = ((inputCurvature env)^19).im := by
  calc
    _ = ((inputCurvature env)^18*inputCurvature env).im := by
      simp only [graph_node_153, graph_node_152, graph_node_151, graph_curvature_re, graph_curvature_im, graph_power_18_re, graph_power_18_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_20_re (env : ℕ → ℝ) :
    Annotated.value graph env 157 = ((inputCurvature env)^20).re := by
  calc
    _ = ((inputCurvature env)^19*inputCurvature env).re := by
      simp only [graph_node_157, graph_node_156, graph_node_155, graph_node_154, graph_curvature_re, graph_curvature_im, graph_power_19_re, graph_power_19_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_20_im (env : ℕ → ℝ) :
    Annotated.value graph env 160 = ((inputCurvature env)^20).im := by
  calc
    _ = ((inputCurvature env)^19*inputCurvature env).im := by
      simp only [graph_node_160, graph_node_159, graph_node_158, graph_curvature_re, graph_curvature_im, graph_power_19_re, graph_power_19_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_21_re (env : ℕ → ℝ) :
    Annotated.value graph env 164 = ((inputCurvature env)^21).re := by
  calc
    _ = ((inputCurvature env)^20*inputCurvature env).re := by
      simp only [graph_node_164, graph_node_163, graph_node_162, graph_node_161, graph_curvature_re, graph_curvature_im, graph_power_20_re, graph_power_20_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_21_im (env : ℕ → ℝ) :
    Annotated.value graph env 167 = ((inputCurvature env)^21).im := by
  calc
    _ = ((inputCurvature env)^20*inputCurvature env).im := by
      simp only [graph_node_167, graph_node_166, graph_node_165, graph_curvature_re, graph_curvature_im, graph_power_20_re, graph_power_20_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_22_re (env : ℕ → ℝ) :
    Annotated.value graph env 171 = ((inputCurvature env)^22).re := by
  calc
    _ = ((inputCurvature env)^21*inputCurvature env).re := by
      simp only [graph_node_171, graph_node_170, graph_node_169, graph_node_168, graph_curvature_re, graph_curvature_im, graph_power_21_re, graph_power_21_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_22_im (env : ℕ → ℝ) :
    Annotated.value graph env 174 = ((inputCurvature env)^22).im := by
  calc
    _ = ((inputCurvature env)^21*inputCurvature env).im := by
      simp only [graph_node_174, graph_node_173, graph_node_172, graph_curvature_re, graph_curvature_im, graph_power_21_re, graph_power_21_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_23_re (env : ℕ → ℝ) :
    Annotated.value graph env 178 = ((inputCurvature env)^23).re := by
  calc
    _ = ((inputCurvature env)^22*inputCurvature env).re := by
      simp only [graph_node_178, graph_node_177, graph_node_176, graph_node_175, graph_curvature_re, graph_curvature_im, graph_power_22_re, graph_power_22_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_23_im (env : ℕ → ℝ) :
    Annotated.value graph env 181 = ((inputCurvature env)^23).im := by
  calc
    _ = ((inputCurvature env)^22*inputCurvature env).im := by
      simp only [graph_node_181, graph_node_180, graph_node_179, graph_curvature_re, graph_curvature_im, graph_power_22_re, graph_power_22_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_24_re (env : ℕ → ℝ) :
    Annotated.value graph env 185 = ((inputCurvature env)^24).re := by
  calc
    _ = ((inputCurvature env)^23*inputCurvature env).re := by
      simp only [graph_node_185, graph_node_184, graph_node_183, graph_node_182, graph_curvature_re, graph_curvature_im, graph_power_23_re, graph_power_23_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_24_im (env : ℕ → ℝ) :
    Annotated.value graph env 188 = ((inputCurvature env)^24).im := by
  calc
    _ = ((inputCurvature env)^23*inputCurvature env).im := by
      simp only [graph_node_188, graph_node_187, graph_node_186, graph_curvature_re, graph_curvature_im, graph_power_23_re, graph_power_23_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_25_re (env : ℕ → ℝ) :
    Annotated.value graph env 192 = ((inputCurvature env)^25).re := by
  calc
    _ = ((inputCurvature env)^24*inputCurvature env).re := by
      simp only [graph_node_192, graph_node_191, graph_node_190, graph_node_189, graph_curvature_re, graph_curvature_im, graph_power_24_re, graph_power_24_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_25_im (env : ℕ → ℝ) :
    Annotated.value graph env 195 = ((inputCurvature env)^25).im := by
  calc
    _ = ((inputCurvature env)^24*inputCurvature env).im := by
      simp only [graph_node_195, graph_node_194, graph_node_193, graph_curvature_re, graph_curvature_im, graph_power_24_re, graph_power_24_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_26_re (env : ℕ → ℝ) :
    Annotated.value graph env 199 = ((inputCurvature env)^26).re := by
  calc
    _ = ((inputCurvature env)^25*inputCurvature env).re := by
      simp only [graph_node_199, graph_node_198, graph_node_197, graph_node_196, graph_curvature_re, graph_curvature_im, graph_power_25_re, graph_power_25_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_26_im (env : ℕ → ℝ) :
    Annotated.value graph env 202 = ((inputCurvature env)^26).im := by
  calc
    _ = ((inputCurvature env)^25*inputCurvature env).im := by
      simp only [graph_node_202, graph_node_201, graph_node_200, graph_curvature_re, graph_curvature_im, graph_power_25_re, graph_power_25_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_27_re (env : ℕ → ℝ) :
    Annotated.value graph env 206 = ((inputCurvature env)^27).re := by
  calc
    _ = ((inputCurvature env)^26*inputCurvature env).re := by
      simp only [graph_node_206, graph_node_205, graph_node_204, graph_node_203, graph_curvature_re, graph_curvature_im, graph_power_26_re, graph_power_26_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_27_im (env : ℕ → ℝ) :
    Annotated.value graph env 209 = ((inputCurvature env)^27).im := by
  calc
    _ = ((inputCurvature env)^26*inputCurvature env).im := by
      simp only [graph_node_209, graph_node_208, graph_node_207, graph_curvature_re, graph_curvature_im, graph_power_26_re, graph_power_26_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_28_re (env : ℕ → ℝ) :
    Annotated.value graph env 213 = ((inputCurvature env)^28).re := by
  calc
    _ = ((inputCurvature env)^27*inputCurvature env).re := by
      simp only [graph_node_213, graph_node_212, graph_node_211, graph_node_210, graph_curvature_re, graph_curvature_im, graph_power_27_re, graph_power_27_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_28_im (env : ℕ → ℝ) :
    Annotated.value graph env 216 = ((inputCurvature env)^28).im := by
  calc
    _ = ((inputCurvature env)^27*inputCurvature env).im := by
      simp only [graph_node_216, graph_node_215, graph_node_214, graph_curvature_re, graph_curvature_im, graph_power_27_re, graph_power_27_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_29_re (env : ℕ → ℝ) :
    Annotated.value graph env 220 = ((inputCurvature env)^29).re := by
  calc
    _ = ((inputCurvature env)^28*inputCurvature env).re := by
      simp only [graph_node_220, graph_node_219, graph_node_218, graph_node_217, graph_curvature_re, graph_curvature_im, graph_power_28_re, graph_power_28_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_29_im (env : ℕ → ℝ) :
    Annotated.value graph env 223 = ((inputCurvature env)^29).im := by
  calc
    _ = ((inputCurvature env)^28*inputCurvature env).im := by
      simp only [graph_node_223, graph_node_222, graph_node_221, graph_curvature_re, graph_curvature_im, graph_power_28_re, graph_power_28_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_30_re (env : ℕ → ℝ) :
    Annotated.value graph env 227 = ((inputCurvature env)^30).re := by
  calc
    _ = ((inputCurvature env)^29*inputCurvature env).re := by
      simp only [graph_node_227, graph_node_226, graph_node_225, graph_node_224, graph_curvature_re, graph_curvature_im, graph_power_29_re, graph_power_29_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_30_im (env : ℕ → ℝ) :
    Annotated.value graph env 230 = ((inputCurvature env)^30).im := by
  calc
    _ = ((inputCurvature env)^29*inputCurvature env).im := by
      simp only [graph_node_230, graph_node_229, graph_node_228, graph_curvature_re, graph_curvature_im, graph_power_29_re, graph_power_29_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_31_re (env : ℕ → ℝ) :
    Annotated.value graph env 234 = ((inputCurvature env)^31).re := by
  calc
    _ = ((inputCurvature env)^30*inputCurvature env).re := by
      simp only [graph_node_234, graph_node_233, graph_node_232, graph_node_231, graph_curvature_re, graph_curvature_im, graph_power_30_re, graph_power_30_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_31_im (env : ℕ → ℝ) :
    Annotated.value graph env 237 = ((inputCurvature env)^31).im := by
  calc
    _ = ((inputCurvature env)^30*inputCurvature env).im := by
      simp only [graph_node_237, graph_node_236, graph_node_235, graph_curvature_re, graph_curvature_im, graph_power_30_re, graph_power_30_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_32_re (env : ℕ → ℝ) :
    Annotated.value graph env 241 = ((inputCurvature env)^32).re := by
  calc
    _ = ((inputCurvature env)^31*inputCurvature env).re := by
      simp only [graph_node_241, graph_node_240, graph_node_239, graph_node_238, graph_curvature_re, graph_curvature_im, graph_power_31_re, graph_power_31_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_32_im (env : ℕ → ℝ) :
    Annotated.value graph env 244 = ((inputCurvature env)^32).im := by
  calc
    _ = ((inputCurvature env)^31*inputCurvature env).im := by
      simp only [graph_node_244, graph_node_243, graph_node_242, graph_curvature_re, graph_curvature_im, graph_power_31_re, graph_power_31_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_33_re (env : ℕ → ℝ) :
    Annotated.value graph env 248 = ((inputCurvature env)^33).re := by
  calc
    _ = ((inputCurvature env)^32*inputCurvature env).re := by
      simp only [graph_node_248, graph_node_247, graph_node_246, graph_node_245, graph_curvature_re, graph_curvature_im, graph_power_32_re, graph_power_32_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_33_im (env : ℕ → ℝ) :
    Annotated.value graph env 251 = ((inputCurvature env)^33).im := by
  calc
    _ = ((inputCurvature env)^32*inputCurvature env).im := by
      simp only [graph_node_251, graph_node_250, graph_node_249, graph_curvature_re, graph_curvature_im, graph_power_32_re, graph_power_32_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_34_re (env : ℕ → ℝ) :
    Annotated.value graph env 255 = ((inputCurvature env)^34).re := by
  calc
    _ = ((inputCurvature env)^33*inputCurvature env).re := by
      simp only [graph_node_255, graph_node_254, graph_node_253, graph_node_252, graph_curvature_re, graph_curvature_im, graph_power_33_re, graph_power_33_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_34_im (env : ℕ → ℝ) :
    Annotated.value graph env 258 = ((inputCurvature env)^34).im := by
  calc
    _ = ((inputCurvature env)^33*inputCurvature env).im := by
      simp only [graph_node_258, graph_node_257, graph_node_256, graph_curvature_re, graph_curvature_im, graph_power_33_re, graph_power_33_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_35_re (env : ℕ → ℝ) :
    Annotated.value graph env 262 = ((inputCurvature env)^35).re := by
  calc
    _ = ((inputCurvature env)^34*inputCurvature env).re := by
      simp only [graph_node_262, graph_node_261, graph_node_260, graph_node_259, graph_curvature_re, graph_curvature_im, graph_power_34_re, graph_power_34_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_35_im (env : ℕ → ℝ) :
    Annotated.value graph env 265 = ((inputCurvature env)^35).im := by
  calc
    _ = ((inputCurvature env)^34*inputCurvature env).im := by
      simp only [graph_node_265, graph_node_264, graph_node_263, graph_curvature_re, graph_curvature_im, graph_power_34_re, graph_power_34_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_36_re (env : ℕ → ℝ) :
    Annotated.value graph env 269 = ((inputCurvature env)^36).re := by
  calc
    _ = ((inputCurvature env)^35*inputCurvature env).re := by
      simp only [graph_node_269, graph_node_268, graph_node_267, graph_node_266, graph_curvature_re, graph_curvature_im, graph_power_35_re, graph_power_35_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_36_im (env : ℕ → ℝ) :
    Annotated.value graph env 272 = ((inputCurvature env)^36).im := by
  calc
    _ = ((inputCurvature env)^35*inputCurvature env).im := by
      simp only [graph_node_272, graph_node_271, graph_node_270, graph_curvature_re, graph_curvature_im, graph_power_35_re, graph_power_35_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_poly_0_0 (env : ℕ → ℝ) :
    Annotated.value graph env 3 = Erdos513.Theta.oddCosine 0 (env 2) := by
  simp only [graph_node_3]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_0_1 (env : ℕ → ℝ) :
    Annotated.value graph env 277 = Erdos513.Theta.oddCosine 1 (env 2) := by
  simp only [graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_0_2 (env : ℕ → ℝ) :
    Annotated.value graph env 281 = Erdos513.Theta.oddCosine 2 (env 2) := by
  simp only [graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_0_3 (env : ℕ → ℝ) :
    Annotated.value graph env 294 = Erdos513.Theta.oddCosine 3 (env 2) := by
  simp only [graph_node_294, graph_node_293, graph_node_292, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_0_4 (env : ℕ → ℝ) :
    Annotated.value graph env 306 = Erdos513.Theta.oddCosine 4 (env 2) := by
  simp only [graph_node_306, graph_node_305, graph_node_304, graph_node_294, graph_node_293, graph_node_292, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_0_5 (env : ℕ → ℝ) :
    Annotated.value graph env 319 = Erdos513.Theta.oddCosine 5 (env 2) := by
  simp only [graph_node_319, graph_node_318, graph_node_317, graph_node_306, graph_node_305, graph_node_304, graph_node_294, graph_node_293, graph_node_292, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_0_6 (env : ℕ → ℝ) :
    Annotated.value graph env 332 = Erdos513.Theta.oddCosine 6 (env 2) := by
  simp only [graph_node_332, graph_node_331, graph_node_330, graph_node_319, graph_node_318, graph_node_317, graph_node_306, graph_node_305, graph_node_304, graph_node_294, graph_node_293, graph_node_292, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_0_7 (env : ℕ → ℝ) :
    Annotated.value graph env 345 = Erdos513.Theta.oddCosine 7 (env 2) := by
  simp only [graph_node_345, graph_node_344, graph_node_343, graph_node_332, graph_node_331, graph_node_330, graph_node_319, graph_node_318, graph_node_317, graph_node_306, graph_node_305, graph_node_304, graph_node_294, graph_node_293, graph_node_292, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_0_8 (env : ℕ → ℝ) :
    Annotated.value graph env 358 = Erdos513.Theta.oddCosine 8 (env 2) := by
  simp only [graph_node_358, graph_node_357, graph_node_356, graph_node_345, graph_node_344, graph_node_343, graph_node_332, graph_node_331, graph_node_330, graph_node_319, graph_node_318, graph_node_317, graph_node_306, graph_node_305, graph_node_304, graph_node_294, graph_node_293, graph_node_292, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_1_0 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = first 0 (env 2) := by
  simp only [graph_node_4]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_1_1 (env : ℕ → ℝ) :
    Annotated.value graph env 273 = first 1 (env 2) := by
  simp only [graph_node_273]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_1_2 (env : ℕ → ℝ) :
    Annotated.value graph env 286 = first 2 (env 2) := by
  simp only [graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_4, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_1_3 (env : ℕ → ℝ) :
    Annotated.value graph env 299 = first 3 (env 2) := by
  simp only [graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_1_4 (env : ℕ → ℝ) :
    Annotated.value graph env 311 = first 4 (env 2) := by
  simp only [graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_node_307, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_node_293, graph_node_292, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_1_5 (env : ℕ → ℝ) :
    Annotated.value graph env 324 = first 5 (env 2) := by
  simp only [graph_node_324, graph_node_323, graph_node_322, graph_node_321, graph_node_320, graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_node_307, graph_node_306, graph_node_305, graph_node_304, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_node_293, graph_node_292, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_1_6 (env : ℕ → ℝ) :
    Annotated.value graph env 337 = first 6 (env 2) := by
  simp only [graph_node_337, graph_node_336, graph_node_335, graph_node_334, graph_node_333, graph_node_324, graph_node_323, graph_node_322, graph_node_321, graph_node_320, graph_node_319, graph_node_318, graph_node_317, graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_node_307, graph_node_306, graph_node_305, graph_node_304, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_node_293, graph_node_292, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_1_7 (env : ℕ → ℝ) :
    Annotated.value graph env 350 = first 7 (env 2) := by
  simp only [graph_node_350, graph_node_349, graph_node_348, graph_node_347, graph_node_346, graph_node_337, graph_node_336, graph_node_335, graph_node_334, graph_node_333, graph_node_332, graph_node_331, graph_node_330, graph_node_324, graph_node_323, graph_node_322, graph_node_321, graph_node_320, graph_node_319, graph_node_318, graph_node_317, graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_node_307, graph_node_306, graph_node_305, graph_node_304, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_node_293, graph_node_292, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_1_8 (env : ℕ → ℝ) :
    Annotated.value graph env 363 = first 8 (env 2) := by
  simp only [graph_node_363, graph_node_362, graph_node_361, graph_node_360, graph_node_359, graph_node_350, graph_node_349, graph_node_348, graph_node_347, graph_node_346, graph_node_345, graph_node_344, graph_node_343, graph_node_337, graph_node_336, graph_node_335, graph_node_334, graph_node_333, graph_node_332, graph_node_331, graph_node_330, graph_node_324, graph_node_323, graph_node_322, graph_node_321, graph_node_320, graph_node_319, graph_node_318, graph_node_317, graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_node_307, graph_node_306, graph_node_305, graph_node_304, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_node_293, graph_node_292, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_2_0 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = second 0 (env 2) := by
  simp only [graph_node_4]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_2_1 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = second 1 (env 2) := by
  simp only [graph_node_4]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_2_2 (env : ℕ → ℝ) :
    Annotated.value graph env 291 = second 2 (env 2) := by
  simp only [graph_node_291, graph_node_290, graph_node_289, graph_node_288, graph_node_287, graph_node_285, graph_node_279, graph_node_278, graph_node_274, graph_node_273, graph_node_11, graph_node_4, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_2_3 (env : ℕ → ℝ) :
    Annotated.value graph env 303 = second 3 (env 2) := by
  simp only [graph_node_303, graph_node_302, graph_node_301, graph_node_300, graph_node_291, graph_node_290, graph_node_289, graph_node_288, graph_node_287, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_4, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_2_4 (env : ℕ → ℝ) :
    Annotated.value graph env 316 = second 4 (env 2) := by
  simp only [graph_node_316, graph_node_315, graph_node_314, graph_node_313, graph_node_312, graph_node_303, graph_node_302, graph_node_301, graph_node_300, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_291, graph_node_290, graph_node_289, graph_node_288, graph_node_287, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_2_5 (env : ℕ → ℝ) :
    Annotated.value graph env 329 = second 5 (env 2) := by
  simp only [graph_node_329, graph_node_328, graph_node_327, graph_node_326, graph_node_325, graph_node_316, graph_node_315, graph_node_314, graph_node_313, graph_node_312, graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_node_307, graph_node_303, graph_node_302, graph_node_301, graph_node_300, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_node_293, graph_node_292, graph_node_291, graph_node_290, graph_node_289, graph_node_288, graph_node_287, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_2_6 (env : ℕ → ℝ) :
    Annotated.value graph env 342 = second 6 (env 2) := by
  simp only [graph_node_342, graph_node_341, graph_node_340, graph_node_339, graph_node_338, graph_node_329, graph_node_328, graph_node_327, graph_node_326, graph_node_325, graph_node_324, graph_node_323, graph_node_322, graph_node_321, graph_node_320, graph_node_316, graph_node_315, graph_node_314, graph_node_313, graph_node_312, graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_node_307, graph_node_306, graph_node_305, graph_node_304, graph_node_303, graph_node_302, graph_node_301, graph_node_300, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_node_293, graph_node_292, graph_node_291, graph_node_290, graph_node_289, graph_node_288, graph_node_287, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_2_7 (env : ℕ → ℝ) :
    Annotated.value graph env 355 = second 7 (env 2) := by
  simp only [graph_node_355, graph_node_354, graph_node_353, graph_node_352, graph_node_351, graph_node_342, graph_node_341, graph_node_340, graph_node_339, graph_node_338, graph_node_337, graph_node_336, graph_node_335, graph_node_334, graph_node_333, graph_node_329, graph_node_328, graph_node_327, graph_node_326, graph_node_325, graph_node_324, graph_node_323, graph_node_322, graph_node_321, graph_node_320, graph_node_319, graph_node_318, graph_node_317, graph_node_316, graph_node_315, graph_node_314, graph_node_313, graph_node_312, graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_node_307, graph_node_306, graph_node_305, graph_node_304, graph_node_303, graph_node_302, graph_node_301, graph_node_300, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_node_293, graph_node_292, graph_node_291, graph_node_290, graph_node_289, graph_node_288, graph_node_287, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

theorem graph_poly_2_8 (env : ℕ → ℝ) :
    Annotated.value graph env 368 = second 8 (env 2) := by
  simp only [graph_node_368, graph_node_367, graph_node_366, graph_node_365, graph_node_364, graph_node_355, graph_node_354, graph_node_353, graph_node_352, graph_node_351, graph_node_350, graph_node_349, graph_node_348, graph_node_347, graph_node_346, graph_node_342, graph_node_341, graph_node_340, graph_node_339, graph_node_338, graph_node_337, graph_node_336, graph_node_335, graph_node_334, graph_node_333, graph_node_332, graph_node_331, graph_node_330, graph_node_329, graph_node_328, graph_node_327, graph_node_326, graph_node_325, graph_node_324, graph_node_323, graph_node_322, graph_node_321, graph_node_320, graph_node_319, graph_node_318, graph_node_317, graph_node_316, graph_node_315, graph_node_314, graph_node_313, graph_node_312, graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_node_307, graph_node_306, graph_node_305, graph_node_304, graph_node_303, graph_node_302, graph_node_301, graph_node_300, graph_node_299, graph_node_298, graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_node_293, graph_node_292, graph_node_291, graph_node_290, graph_node_289, graph_node_288, graph_node_287, graph_node_286, graph_node_285, graph_node_284, graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_node_279, graph_node_278, graph_node_277, graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_node_11, graph_node_6, graph_node_4, graph_node_3, graph_node_2]
  simp only [Erdos513.Theta.oddCosine,first,second]
  <;> ring

@[simp] theorem oddCosine_zero (y : ℝ) : Erdos513.Theta.oddCosine 0 y = 1 := rfl
@[simp] theorem first_zero (y : ℝ) : first 0 y = 0 := rfl
@[simp] theorem second_zero (y : ℝ) : second 0 y = 0 := rfl
@[simp] theorem second_one (y : ℝ) : second 1 y = 0 := rfl

theorem graph_finite_0_re (env : ℕ → ℝ) :
    Annotated.value graph env 448 = (finitePart 0 (inputCurvature env) (env 2)).re := by
  simp only [graph_node_448, graph_node_444, graph_node_443, graph_node_442, graph_node_441, graph_node_439, graph_node_435, graph_node_434, graph_node_433, graph_node_432, graph_node_430, graph_node_426, graph_node_425, graph_node_424, graph_node_423, graph_node_421, graph_node_417, graph_node_416, graph_node_415, graph_node_414, graph_node_412, graph_node_408, graph_node_407, graph_node_406, graph_node_405, graph_node_403, graph_node_399, graph_node_398, graph_node_397, graph_node_396, graph_node_394, graph_node_390, graph_node_389, graph_node_388, graph_node_387, graph_node_385, graph_node_381, graph_node_380, graph_node_379, graph_node_378, graph_node_376, graph_node_372, graph_node_371, graph_node_370, graph_node_369, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_poly_0_1, graph_poly_0_2, graph_poly_0_3, graph_poly_0_4, graph_poly_0_5, graph_poly_0_6, graph_poly_0_7, graph_poly_0_8]
  norm_num [finitePart,term,polynomial,Finset.sum_range_succ,Erdos513.Theta.triangular,
    Nat.choose,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_im (env : ℕ → ℝ) :
    Annotated.value graph env 449 = (finitePart 0 (inputCurvature env) (env 2)).im := by
  simp only [graph_node_449, graph_node_447, graph_node_446, graph_node_445, graph_node_440, graph_node_438, graph_node_437, graph_node_436, graph_node_431, graph_node_429, graph_node_428, graph_node_427, graph_node_422, graph_node_420, graph_node_419, graph_node_418, graph_node_413, graph_node_411, graph_node_410, graph_node_409, graph_node_404, graph_node_402, graph_node_401, graph_node_400, graph_node_395, graph_node_393, graph_node_392, graph_node_391, graph_node_386, graph_node_384, graph_node_383, graph_node_382, graph_node_377, graph_node_375, graph_node_374, graph_node_373, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_poly_0_1, graph_poly_0_2, graph_poly_0_3, graph_poly_0_4, graph_poly_0_5, graph_poly_0_6, graph_poly_0_7, graph_poly_0_8]
  norm_num [finitePart,term,polynomial,Finset.sum_range_succ,Erdos513.Theta.triangular,
    Nat.choose,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_re (env : ℕ → ℝ) :
    Annotated.value graph env 504 = (finitePart 1 (inputCurvature env) (env 2)).re := by
  simp only [graph_node_504, graph_node_501, graph_node_500, graph_node_498, graph_node_495, graph_node_494, graph_node_492, graph_node_489, graph_node_488, graph_node_486, graph_node_483, graph_node_482, graph_node_480, graph_node_477, graph_node_476, graph_node_474, graph_node_471, graph_node_470, graph_node_468, graph_node_465, graph_node_464, graph_node_462, graph_node_459, graph_node_458, graph_node_456, graph_node_454, graph_node_443, graph_node_442, graph_node_434, graph_node_433, graph_node_425, graph_node_424, graph_node_416, graph_node_415, graph_node_407, graph_node_406, graph_node_398, graph_node_397, graph_node_389, graph_node_388, graph_node_380, graph_node_379, graph_node_373, graph_node_371, graph_node_370, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_poly_1_1, graph_poly_1_2, graph_poly_1_3, graph_poly_1_4, graph_poly_1_5, graph_poly_1_6, graph_poly_1_7, graph_poly_1_8]
  norm_num [finitePart,term,polynomial,Finset.sum_range_succ,Erdos513.Theta.triangular,
    Nat.choose,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_im (env : ℕ → ℝ) :
    Annotated.value graph env 505 = (finitePart 1 (inputCurvature env) (env 2)).im := by
  simp only [graph_node_505, graph_node_503, graph_node_502, graph_node_499, graph_node_497, graph_node_496, graph_node_493, graph_node_491, graph_node_490, graph_node_487, graph_node_485, graph_node_484, graph_node_481, graph_node_479, graph_node_478, graph_node_475, graph_node_473, graph_node_472, graph_node_469, graph_node_467, graph_node_466, graph_node_463, graph_node_461, graph_node_460, graph_node_457, graph_node_455, graph_node_445, graph_node_436, graph_node_427, graph_node_418, graph_node_409, graph_node_400, graph_node_391, graph_node_382, graph_node_373, graph_node_370, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_poly_1_1, graph_poly_1_2, graph_poly_1_3, graph_poly_1_4, graph_poly_1_5, graph_poly_1_6, graph_poly_1_7, graph_poly_1_8]
  norm_num [finitePart,term,polynomial,Finset.sum_range_succ,Erdos513.Theta.triangular,
    Nat.choose,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_2_re (env : ℕ → ℝ) :
    Annotated.value graph env 554 = (finitePart 2 (inputCurvature env) (env 2)).re := by
  simp only [graph_node_554, graph_node_551, graph_node_550, graph_node_548, graph_node_545, graph_node_544, graph_node_542, graph_node_539, graph_node_538, graph_node_536, graph_node_533, graph_node_532, graph_node_530, graph_node_527, graph_node_526, graph_node_524, graph_node_521, graph_node_520, graph_node_518, graph_node_515, graph_node_514, graph_node_512, graph_node_510, graph_node_456, graph_node_454, graph_node_443, graph_node_442, graph_node_434, graph_node_433, graph_node_425, graph_node_424, graph_node_416, graph_node_415, graph_node_407, graph_node_406, graph_node_398, graph_node_397, graph_node_389, graph_node_388, graph_node_382, graph_node_380, graph_node_379, graph_node_373, graph_node_371, graph_node_370, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_poly_2_2, graph_poly_2_3, graph_poly_2_4, graph_poly_2_5, graph_poly_2_6, graph_poly_2_7, graph_poly_2_8]
  norm_num [finitePart,term,polynomial,Finset.sum_range_succ,Erdos513.Theta.triangular,
    Nat.choose,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_2_im (env : ℕ → ℝ) :
    Annotated.value graph env 555 = (finitePart 2 (inputCurvature env) (env 2)).im := by
  simp only [graph_node_555, graph_node_553, graph_node_552, graph_node_549, graph_node_547, graph_node_546, graph_node_543, graph_node_541, graph_node_540, graph_node_537, graph_node_535, graph_node_534, graph_node_531, graph_node_529, graph_node_528, graph_node_525, graph_node_523, graph_node_522, graph_node_519, graph_node_517, graph_node_516, graph_node_513, graph_node_511, graph_node_457, graph_node_455, graph_node_445, graph_node_436, graph_node_427, graph_node_418, graph_node_409, graph_node_400, graph_node_391, graph_node_382, graph_node_379, graph_node_373, graph_node_370, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_poly_2_2, graph_poly_2_3, graph_poly_2_4, graph_poly_2_5, graph_poly_2_6, graph_poly_2_7, graph_poly_2_8]
  norm_num [finitePart,term,polynomial,Finset.sum_range_succ,Erdos513.Theta.triangular,
    Nat.choose,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

noncomputable def finiteInputRaw (order : Fin 3) (env : ℕ → ℝ) : ℂ :=
  finitePart order (inputCurvature env) (env 2) + ⟨env (3+2*order.val),env (4+2*order.val)⟩

theorem graph_raw_0_re (env : ℕ → ℝ) :
    Annotated.value graph env 451 = (finiteInputRaw 0 env).re := by
  simp only [graph_node_451, graph_node_450, graph_finite_0_re]
  rfl

theorem graph_raw_0_im (env : ℕ → ℝ) :
    Annotated.value graph env 453 = (finiteInputRaw 0 env).im := by
  simp only [graph_node_453, graph_node_452, graph_finite_0_im]
  rfl

theorem graph_raw_1_re (env : ℕ → ℝ) :
    Annotated.value graph env 507 = (finiteInputRaw 1 env).re := by
  simp only [graph_node_507, graph_node_506, graph_finite_1_re]
  rfl

theorem graph_raw_1_im (env : ℕ → ℝ) :
    Annotated.value graph env 509 = (finiteInputRaw 1 env).im := by
  simp only [graph_node_509, graph_node_508, graph_finite_1_im]
  rfl

theorem graph_raw_2_re (env : ℕ → ℝ) :
    Annotated.value graph env 557 = (finiteInputRaw 2 env).re := by
  simp only [graph_node_557, graph_node_556, graph_finite_2_re]
  rfl

theorem graph_raw_2_im (env : ℕ → ℝ) :
    Annotated.value graph env 559 = (finiteInputRaw 2 env).im := by
  simp only [graph_node_559, graph_node_558, graph_finite_2_im]
  rfl

noncomputable def finiteFirst (env : ℕ → ℝ) : ℝ :=
  4*Complex.normSq (finiteInputRaw 0 env)+
    8*env 2*(finiteInputRaw 1 env*star (finiteInputRaw 0 env)).re

noncomputable def finiteSecond (env : ℕ → ℝ) : ℝ :=
  16*(finiteInputRaw 1 env*star (finiteInputRaw 0 env)).re+
    8*env 2*((finiteInputRaw 2 env*star (finiteInputRaw 0 env)).re+
      Complex.normSq (finiteInputRaw 1 env))

theorem graph_test_identity (env : ℕ → ℝ) :
    Annotated.value graph env 594 = env 9*finiteFirst env+env 10*finiteSecond env := by
  simp only [graph_node_594, graph_node_593, graph_node_592, graph_node_591, graph_node_590, graph_node_589, graph_node_588, graph_node_587, graph_node_586, graph_node_585, graph_node_584, graph_node_580, graph_node_579, graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_573, graph_node_569, graph_node_568, graph_node_567, graph_node_566, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_287, graph_node_273, graph_node_2, graph_raw_0_re, graph_raw_0_im, graph_raw_1_re, graph_raw_1_im, graph_raw_2_re, graph_raw_2_im]
  simp only [finiteFirst,finiteSecond,Complex.normSq_apply,Complex.mul_re,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

end Erdos513.Certificates.ThetaAngular
