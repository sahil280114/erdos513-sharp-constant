import Erdos513.Certificates.ThetaNewtonNodes
import Erdos513.ThetaNewtonFormulas

/-! Generated exact Newton certificate data. The generator is untrusted;
each proposed integer enclosure is checked by Lean's kernel. These arithmetic
claims are connected to the actual infinite jets in ThetaNewtonInfinite. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaNewton
open Erdos513.Certificates.IntervalKernel


open Erdos513.ThetaNewtonFormulas Erdos513.ThetaJointJets

open scoped Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def inputCurvature (env : ℕ → ℝ) : ℂ := (env 0:ℂ)*Erdos513.Theta.arc (env 1)

theorem graph_arc_re (env : ℕ → ℝ) :
    Annotated.value graph env 10 = (Erdos513.Theta.arc (env 1)).re := by
  simp only [graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_3, graph_node_1]
  simp [inputCurvature,Erdos513.Theta.arc,arcFirst,arcSecond,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_arc_im (env : ℕ → ℝ) :
    Annotated.value graph env 13 = (Erdos513.Theta.arc (env 1)).im := by
  simp only [graph_node_13, graph_node_12, graph_node_11, graph_node_9, graph_node_6, graph_node_5, graph_node_3, graph_node_1]
  simp [inputCurvature,Erdos513.Theta.arc,arcFirst,arcSecond,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_arcFirst_re (env : ℕ → ℝ) :
    Annotated.value graph env 18 = (arcFirst (env 1)).re := by
  simp only [graph_node_18, graph_node_17, graph_node_16, graph_node_15, graph_node_14, graph_node_6, graph_node_5, graph_node_3, graph_node_1]
  simp [inputCurvature,Erdos513.Theta.arc,arcFirst,arcSecond,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_arcFirst_im (env : ℕ → ℝ) :
    Annotated.value graph env 22 = (arcFirst (env 1)).im := by
  simp only [graph_node_22, graph_node_21, graph_node_20, graph_node_19, graph_node_17, graph_node_16, graph_node_11, graph_node_6, graph_node_5, graph_node_3, graph_node_1]
  simp [inputCurvature,Erdos513.Theta.arc,arcFirst,arcSecond,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_arcSecond_re (env : ℕ → ℝ) :
    Annotated.value graph env 30 = (arcSecond (env 1)).re := by
  simp only [graph_node_30, graph_node_29, graph_node_28, graph_node_27, graph_node_26, graph_node_25, graph_node_24, graph_node_23, graph_node_14, graph_node_6, graph_node_5, graph_node_3, graph_node_1]
  simp [inputCurvature,Erdos513.Theta.arc,arcFirst,arcSecond,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_arcSecond_im (env : ℕ → ℝ) :
    Annotated.value graph env 34 = (arcSecond (env 1)).im := by
  simp only [graph_node_34, graph_node_33, graph_node_32, graph_node_31, graph_node_29, graph_node_28, graph_node_23, graph_node_15, graph_node_14, graph_node_6, graph_node_5, graph_node_3, graph_node_1]
  simp [inputCurvature,Erdos513.Theta.arc,arcFirst,arcSecond,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_curvature_re (env : ℕ → ℝ) :
    Annotated.value graph env 38 = (inputCurvature env).re := by
  simp only [graph_node_38, graph_node_37, graph_node_36, graph_node_35, graph_node_13, graph_node_12, graph_node_11, graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_4, graph_node_3, graph_node_1, graph_node_0]
  simp [inputCurvature,Erdos513.Theta.arc,arcFirst,arcSecond,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_curvature_im (env : ℕ → ℝ) :
    Annotated.value graph env 41 = (inputCurvature env).im := by
  simp only [graph_node_41, graph_node_40, graph_node_39, graph_node_13, graph_node_12, graph_node_11, graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_4, graph_node_3, graph_node_1, graph_node_0]
  simp [inputCurvature,Erdos513.Theta.arc,arcFirst,arcSecond,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_power_0_re (env : ℕ → ℝ) :
    Annotated.value graph env 3 = ((inputCurvature env)^0).re := by
  simp [graph_node_3]

theorem graph_power_0_im (env : ℕ → ℝ) :
    Annotated.value graph env 4 = ((inputCurvature env)^0).im := by
  simp [graph_node_4]

theorem graph_power_1_re (env : ℕ → ℝ) :
    Annotated.value graph env 45 = ((inputCurvature env)^1).re := by
  calc
    _ = ((inputCurvature env)^0*inputCurvature env).re := by
      simp only [graph_node_45, graph_node_44, graph_node_43, graph_node_42, graph_power_0_re, graph_power_0_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_1_im (env : ℕ → ℝ) :
    Annotated.value graph env 48 = ((inputCurvature env)^1).im := by
  calc
    _ = ((inputCurvature env)^0*inputCurvature env).im := by
      simp only [graph_node_48, graph_node_47, graph_node_46, graph_power_0_re, graph_power_0_im, graph_curvature_re, graph_curvature_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_2_re (env : ℕ → ℝ) :
    Annotated.value graph env 52 = ((inputCurvature env)^2).re := by
  calc
    _ = ((inputCurvature env)^1*inputCurvature env).re := by
      simp only [graph_node_52, graph_node_51, graph_node_50, graph_node_49, graph_curvature_re, graph_curvature_im, graph_power_1_re, graph_power_1_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_2_im (env : ℕ → ℝ) :
    Annotated.value graph env 55 = ((inputCurvature env)^2).im := by
  calc
    _ = ((inputCurvature env)^1*inputCurvature env).im := by
      simp only [graph_node_55, graph_node_54, graph_node_53, graph_curvature_re, graph_curvature_im, graph_power_1_re, graph_power_1_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_3_re (env : ℕ → ℝ) :
    Annotated.value graph env 59 = ((inputCurvature env)^3).re := by
  calc
    _ = ((inputCurvature env)^2*inputCurvature env).re := by
      simp only [graph_node_59, graph_node_58, graph_node_57, graph_node_56, graph_curvature_re, graph_curvature_im, graph_power_2_re, graph_power_2_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_3_im (env : ℕ → ℝ) :
    Annotated.value graph env 62 = ((inputCurvature env)^3).im := by
  calc
    _ = ((inputCurvature env)^2*inputCurvature env).im := by
      simp only [graph_node_62, graph_node_61, graph_node_60, graph_curvature_re, graph_curvature_im, graph_power_2_re, graph_power_2_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_4_re (env : ℕ → ℝ) :
    Annotated.value graph env 66 = ((inputCurvature env)^4).re := by
  calc
    _ = ((inputCurvature env)^3*inputCurvature env).re := by
      simp only [graph_node_66, graph_node_65, graph_node_64, graph_node_63, graph_curvature_re, graph_curvature_im, graph_power_3_re, graph_power_3_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_4_im (env : ℕ → ℝ) :
    Annotated.value graph env 69 = ((inputCurvature env)^4).im := by
  calc
    _ = ((inputCurvature env)^3*inputCurvature env).im := by
      simp only [graph_node_69, graph_node_68, graph_node_67, graph_curvature_re, graph_curvature_im, graph_power_3_re, graph_power_3_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_5_re (env : ℕ → ℝ) :
    Annotated.value graph env 73 = ((inputCurvature env)^5).re := by
  calc
    _ = ((inputCurvature env)^4*inputCurvature env).re := by
      simp only [graph_node_73, graph_node_72, graph_node_71, graph_node_70, graph_curvature_re, graph_curvature_im, graph_power_4_re, graph_power_4_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_5_im (env : ℕ → ℝ) :
    Annotated.value graph env 76 = ((inputCurvature env)^5).im := by
  calc
    _ = ((inputCurvature env)^4*inputCurvature env).im := by
      simp only [graph_node_76, graph_node_75, graph_node_74, graph_curvature_re, graph_curvature_im, graph_power_4_re, graph_power_4_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_6_re (env : ℕ → ℝ) :
    Annotated.value graph env 80 = ((inputCurvature env)^6).re := by
  calc
    _ = ((inputCurvature env)^5*inputCurvature env).re := by
      simp only [graph_node_80, graph_node_79, graph_node_78, graph_node_77, graph_curvature_re, graph_curvature_im, graph_power_5_re, graph_power_5_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_6_im (env : ℕ → ℝ) :
    Annotated.value graph env 83 = ((inputCurvature env)^6).im := by
  calc
    _ = ((inputCurvature env)^5*inputCurvature env).im := by
      simp only [graph_node_83, graph_node_82, graph_node_81, graph_curvature_re, graph_curvature_im, graph_power_5_re, graph_power_5_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_7_re (env : ℕ → ℝ) :
    Annotated.value graph env 87 = ((inputCurvature env)^7).re := by
  calc
    _ = ((inputCurvature env)^6*inputCurvature env).re := by
      simp only [graph_node_87, graph_node_86, graph_node_85, graph_node_84, graph_curvature_re, graph_curvature_im, graph_power_6_re, graph_power_6_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_7_im (env : ℕ → ℝ) :
    Annotated.value graph env 90 = ((inputCurvature env)^7).im := by
  calc
    _ = ((inputCurvature env)^6*inputCurvature env).im := by
      simp only [graph_node_90, graph_node_89, graph_node_88, graph_curvature_re, graph_curvature_im, graph_power_6_re, graph_power_6_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_8_re (env : ℕ → ℝ) :
    Annotated.value graph env 94 = ((inputCurvature env)^8).re := by
  calc
    _ = ((inputCurvature env)^7*inputCurvature env).re := by
      simp only [graph_node_94, graph_node_93, graph_node_92, graph_node_91, graph_curvature_re, graph_curvature_im, graph_power_7_re, graph_power_7_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_8_im (env : ℕ → ℝ) :
    Annotated.value graph env 97 = ((inputCurvature env)^8).im := by
  calc
    _ = ((inputCurvature env)^7*inputCurvature env).im := by
      simp only [graph_node_97, graph_node_96, graph_node_95, graph_curvature_re, graph_curvature_im, graph_power_7_re, graph_power_7_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_9_re (env : ℕ → ℝ) :
    Annotated.value graph env 101 = ((inputCurvature env)^9).re := by
  calc
    _ = ((inputCurvature env)^8*inputCurvature env).re := by
      simp only [graph_node_101, graph_node_100, graph_node_99, graph_node_98, graph_curvature_re, graph_curvature_im, graph_power_8_re, graph_power_8_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_9_im (env : ℕ → ℝ) :
    Annotated.value graph env 104 = ((inputCurvature env)^9).im := by
  calc
    _ = ((inputCurvature env)^8*inputCurvature env).im := by
      simp only [graph_node_104, graph_node_103, graph_node_102, graph_curvature_re, graph_curvature_im, graph_power_8_re, graph_power_8_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_10_re (env : ℕ → ℝ) :
    Annotated.value graph env 108 = ((inputCurvature env)^10).re := by
  calc
    _ = ((inputCurvature env)^9*inputCurvature env).re := by
      simp only [graph_node_108, graph_node_107, graph_node_106, graph_node_105, graph_curvature_re, graph_curvature_im, graph_power_9_re, graph_power_9_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_10_im (env : ℕ → ℝ) :
    Annotated.value graph env 111 = ((inputCurvature env)^10).im := by
  calc
    _ = ((inputCurvature env)^9*inputCurvature env).im := by
      simp only [graph_node_111, graph_node_110, graph_node_109, graph_curvature_re, graph_curvature_im, graph_power_9_re, graph_power_9_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_11_re (env : ℕ → ℝ) :
    Annotated.value graph env 115 = ((inputCurvature env)^11).re := by
  calc
    _ = ((inputCurvature env)^10*inputCurvature env).re := by
      simp only [graph_node_115, graph_node_114, graph_node_113, graph_node_112, graph_curvature_re, graph_curvature_im, graph_power_10_re, graph_power_10_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_11_im (env : ℕ → ℝ) :
    Annotated.value graph env 118 = ((inputCurvature env)^11).im := by
  calc
    _ = ((inputCurvature env)^10*inputCurvature env).im := by
      simp only [graph_node_118, graph_node_117, graph_node_116, graph_curvature_re, graph_curvature_im, graph_power_10_re, graph_power_10_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_12_re (env : ℕ → ℝ) :
    Annotated.value graph env 122 = ((inputCurvature env)^12).re := by
  calc
    _ = ((inputCurvature env)^11*inputCurvature env).re := by
      simp only [graph_node_122, graph_node_121, graph_node_120, graph_node_119, graph_curvature_re, graph_curvature_im, graph_power_11_re, graph_power_11_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_12_im (env : ℕ → ℝ) :
    Annotated.value graph env 125 = ((inputCurvature env)^12).im := by
  calc
    _ = ((inputCurvature env)^11*inputCurvature env).im := by
      simp only [graph_node_125, graph_node_124, graph_node_123, graph_curvature_re, graph_curvature_im, graph_power_11_re, graph_power_11_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_13_re (env : ℕ → ℝ) :
    Annotated.value graph env 129 = ((inputCurvature env)^13).re := by
  calc
    _ = ((inputCurvature env)^12*inputCurvature env).re := by
      simp only [graph_node_129, graph_node_128, graph_node_127, graph_node_126, graph_curvature_re, graph_curvature_im, graph_power_12_re, graph_power_12_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_13_im (env : ℕ → ℝ) :
    Annotated.value graph env 132 = ((inputCurvature env)^13).im := by
  calc
    _ = ((inputCurvature env)^12*inputCurvature env).im := by
      simp only [graph_node_132, graph_node_131, graph_node_130, graph_curvature_re, graph_curvature_im, graph_power_12_re, graph_power_12_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_14_re (env : ℕ → ℝ) :
    Annotated.value graph env 136 = ((inputCurvature env)^14).re := by
  calc
    _ = ((inputCurvature env)^13*inputCurvature env).re := by
      simp only [graph_node_136, graph_node_135, graph_node_134, graph_node_133, graph_curvature_re, graph_curvature_im, graph_power_13_re, graph_power_13_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_14_im (env : ℕ → ℝ) :
    Annotated.value graph env 139 = ((inputCurvature env)^14).im := by
  calc
    _ = ((inputCurvature env)^13*inputCurvature env).im := by
      simp only [graph_node_139, graph_node_138, graph_node_137, graph_curvature_re, graph_curvature_im, graph_power_13_re, graph_power_13_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_15_re (env : ℕ → ℝ) :
    Annotated.value graph env 143 = ((inputCurvature env)^15).re := by
  calc
    _ = ((inputCurvature env)^14*inputCurvature env).re := by
      simp only [graph_node_143, graph_node_142, graph_node_141, graph_node_140, graph_curvature_re, graph_curvature_im, graph_power_14_re, graph_power_14_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_15_im (env : ℕ → ℝ) :
    Annotated.value graph env 146 = ((inputCurvature env)^15).im := by
  calc
    _ = ((inputCurvature env)^14*inputCurvature env).im := by
      simp only [graph_node_146, graph_node_145, graph_node_144, graph_curvature_re, graph_curvature_im, graph_power_14_re, graph_power_14_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_16_re (env : ℕ → ℝ) :
    Annotated.value graph env 150 = ((inputCurvature env)^16).re := by
  calc
    _ = ((inputCurvature env)^15*inputCurvature env).re := by
      simp only [graph_node_150, graph_node_149, graph_node_148, graph_node_147, graph_curvature_re, graph_curvature_im, graph_power_15_re, graph_power_15_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_16_im (env : ℕ → ℝ) :
    Annotated.value graph env 153 = ((inputCurvature env)^16).im := by
  calc
    _ = ((inputCurvature env)^15*inputCurvature env).im := by
      simp only [graph_node_153, graph_node_152, graph_node_151, graph_curvature_re, graph_curvature_im, graph_power_15_re, graph_power_15_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_17_re (env : ℕ → ℝ) :
    Annotated.value graph env 157 = ((inputCurvature env)^17).re := by
  calc
    _ = ((inputCurvature env)^16*inputCurvature env).re := by
      simp only [graph_node_157, graph_node_156, graph_node_155, graph_node_154, graph_curvature_re, graph_curvature_im, graph_power_16_re, graph_power_16_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_17_im (env : ℕ → ℝ) :
    Annotated.value graph env 160 = ((inputCurvature env)^17).im := by
  calc
    _ = ((inputCurvature env)^16*inputCurvature env).im := by
      simp only [graph_node_160, graph_node_159, graph_node_158, graph_curvature_re, graph_curvature_im, graph_power_16_re, graph_power_16_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_18_re (env : ℕ → ℝ) :
    Annotated.value graph env 164 = ((inputCurvature env)^18).re := by
  calc
    _ = ((inputCurvature env)^17*inputCurvature env).re := by
      simp only [graph_node_164, graph_node_163, graph_node_162, graph_node_161, graph_curvature_re, graph_curvature_im, graph_power_17_re, graph_power_17_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_18_im (env : ℕ → ℝ) :
    Annotated.value graph env 167 = ((inputCurvature env)^18).im := by
  calc
    _ = ((inputCurvature env)^17*inputCurvature env).im := by
      simp only [graph_node_167, graph_node_166, graph_node_165, graph_curvature_re, graph_curvature_im, graph_power_17_re, graph_power_17_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_19_re (env : ℕ → ℝ) :
    Annotated.value graph env 171 = ((inputCurvature env)^19).re := by
  calc
    _ = ((inputCurvature env)^18*inputCurvature env).re := by
      simp only [graph_node_171, graph_node_170, graph_node_169, graph_node_168, graph_curvature_re, graph_curvature_im, graph_power_18_re, graph_power_18_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_19_im (env : ℕ → ℝ) :
    Annotated.value graph env 174 = ((inputCurvature env)^19).im := by
  calc
    _ = ((inputCurvature env)^18*inputCurvature env).im := by
      simp only [graph_node_174, graph_node_173, graph_node_172, graph_curvature_re, graph_curvature_im, graph_power_18_re, graph_power_18_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_20_re (env : ℕ → ℝ) :
    Annotated.value graph env 178 = ((inputCurvature env)^20).re := by
  calc
    _ = ((inputCurvature env)^19*inputCurvature env).re := by
      simp only [graph_node_178, graph_node_177, graph_node_176, graph_node_175, graph_curvature_re, graph_curvature_im, graph_power_19_re, graph_power_19_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_20_im (env : ℕ → ℝ) :
    Annotated.value graph env 181 = ((inputCurvature env)^20).im := by
  calc
    _ = ((inputCurvature env)^19*inputCurvature env).im := by
      simp only [graph_node_181, graph_node_180, graph_node_179, graph_curvature_re, graph_curvature_im, graph_power_19_re, graph_power_19_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_21_re (env : ℕ → ℝ) :
    Annotated.value graph env 185 = ((inputCurvature env)^21).re := by
  calc
    _ = ((inputCurvature env)^20*inputCurvature env).re := by
      simp only [graph_node_185, graph_node_184, graph_node_183, graph_node_182, graph_curvature_re, graph_curvature_im, graph_power_20_re, graph_power_20_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_21_im (env : ℕ → ℝ) :
    Annotated.value graph env 188 = ((inputCurvature env)^21).im := by
  calc
    _ = ((inputCurvature env)^20*inputCurvature env).im := by
      simp only [graph_node_188, graph_node_187, graph_node_186, graph_curvature_re, graph_curvature_im, graph_power_20_re, graph_power_20_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_22_re (env : ℕ → ℝ) :
    Annotated.value graph env 192 = ((inputCurvature env)^22).re := by
  calc
    _ = ((inputCurvature env)^21*inputCurvature env).re := by
      simp only [graph_node_192, graph_node_191, graph_node_190, graph_node_189, graph_curvature_re, graph_curvature_im, graph_power_21_re, graph_power_21_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_22_im (env : ℕ → ℝ) :
    Annotated.value graph env 195 = ((inputCurvature env)^22).im := by
  calc
    _ = ((inputCurvature env)^21*inputCurvature env).im := by
      simp only [graph_node_195, graph_node_194, graph_node_193, graph_curvature_re, graph_curvature_im, graph_power_21_re, graph_power_21_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_23_re (env : ℕ → ℝ) :
    Annotated.value graph env 199 = ((inputCurvature env)^23).re := by
  calc
    _ = ((inputCurvature env)^22*inputCurvature env).re := by
      simp only [graph_node_199, graph_node_198, graph_node_197, graph_node_196, graph_curvature_re, graph_curvature_im, graph_power_22_re, graph_power_22_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_23_im (env : ℕ → ℝ) :
    Annotated.value graph env 202 = ((inputCurvature env)^23).im := by
  calc
    _ = ((inputCurvature env)^22*inputCurvature env).im := by
      simp only [graph_node_202, graph_node_201, graph_node_200, graph_curvature_re, graph_curvature_im, graph_power_22_re, graph_power_22_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_24_re (env : ℕ → ℝ) :
    Annotated.value graph env 206 = ((inputCurvature env)^24).re := by
  calc
    _ = ((inputCurvature env)^23*inputCurvature env).re := by
      simp only [graph_node_206, graph_node_205, graph_node_204, graph_node_203, graph_curvature_re, graph_curvature_im, graph_power_23_re, graph_power_23_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_24_im (env : ℕ → ℝ) :
    Annotated.value graph env 209 = ((inputCurvature env)^24).im := by
  calc
    _ = ((inputCurvature env)^23*inputCurvature env).im := by
      simp only [graph_node_209, graph_node_208, graph_node_207, graph_curvature_re, graph_curvature_im, graph_power_23_re, graph_power_23_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_25_re (env : ℕ → ℝ) :
    Annotated.value graph env 213 = ((inputCurvature env)^25).re := by
  calc
    _ = ((inputCurvature env)^24*inputCurvature env).re := by
      simp only [graph_node_213, graph_node_212, graph_node_211, graph_node_210, graph_curvature_re, graph_curvature_im, graph_power_24_re, graph_power_24_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_25_im (env : ℕ → ℝ) :
    Annotated.value graph env 216 = ((inputCurvature env)^25).im := by
  calc
    _ = ((inputCurvature env)^24*inputCurvature env).im := by
      simp only [graph_node_216, graph_node_215, graph_node_214, graph_curvature_re, graph_curvature_im, graph_power_24_re, graph_power_24_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_26_re (env : ℕ → ℝ) :
    Annotated.value graph env 220 = ((inputCurvature env)^26).re := by
  calc
    _ = ((inputCurvature env)^25*inputCurvature env).re := by
      simp only [graph_node_220, graph_node_219, graph_node_218, graph_node_217, graph_curvature_re, graph_curvature_im, graph_power_25_re, graph_power_25_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_26_im (env : ℕ → ℝ) :
    Annotated.value graph env 223 = ((inputCurvature env)^26).im := by
  calc
    _ = ((inputCurvature env)^25*inputCurvature env).im := by
      simp only [graph_node_223, graph_node_222, graph_node_221, graph_curvature_re, graph_curvature_im, graph_power_25_re, graph_power_25_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_27_re (env : ℕ → ℝ) :
    Annotated.value graph env 227 = ((inputCurvature env)^27).re := by
  calc
    _ = ((inputCurvature env)^26*inputCurvature env).re := by
      simp only [graph_node_227, graph_node_226, graph_node_225, graph_node_224, graph_curvature_re, graph_curvature_im, graph_power_26_re, graph_power_26_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_27_im (env : ℕ → ℝ) :
    Annotated.value graph env 230 = ((inputCurvature env)^27).im := by
  calc
    _ = ((inputCurvature env)^26*inputCurvature env).im := by
      simp only [graph_node_230, graph_node_229, graph_node_228, graph_curvature_re, graph_curvature_im, graph_power_26_re, graph_power_26_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_28_re (env : ℕ → ℝ) :
    Annotated.value graph env 234 = ((inputCurvature env)^28).re := by
  calc
    _ = ((inputCurvature env)^27*inputCurvature env).re := by
      simp only [graph_node_234, graph_node_233, graph_node_232, graph_node_231, graph_curvature_re, graph_curvature_im, graph_power_27_re, graph_power_27_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_28_im (env : ℕ → ℝ) :
    Annotated.value graph env 237 = ((inputCurvature env)^28).im := by
  calc
    _ = ((inputCurvature env)^27*inputCurvature env).im := by
      simp only [graph_node_237, graph_node_236, graph_node_235, graph_curvature_re, graph_curvature_im, graph_power_27_re, graph_power_27_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_29_re (env : ℕ → ℝ) :
    Annotated.value graph env 241 = ((inputCurvature env)^29).re := by
  calc
    _ = ((inputCurvature env)^28*inputCurvature env).re := by
      simp only [graph_node_241, graph_node_240, graph_node_239, graph_node_238, graph_curvature_re, graph_curvature_im, graph_power_28_re, graph_power_28_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_29_im (env : ℕ → ℝ) :
    Annotated.value graph env 244 = ((inputCurvature env)^29).im := by
  calc
    _ = ((inputCurvature env)^28*inputCurvature env).im := by
      simp only [graph_node_244, graph_node_243, graph_node_242, graph_curvature_re, graph_curvature_im, graph_power_28_re, graph_power_28_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_30_re (env : ℕ → ℝ) :
    Annotated.value graph env 248 = ((inputCurvature env)^30).re := by
  calc
    _ = ((inputCurvature env)^29*inputCurvature env).re := by
      simp only [graph_node_248, graph_node_247, graph_node_246, graph_node_245, graph_curvature_re, graph_curvature_im, graph_power_29_re, graph_power_29_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_30_im (env : ℕ → ℝ) :
    Annotated.value graph env 251 = ((inputCurvature env)^30).im := by
  calc
    _ = ((inputCurvature env)^29*inputCurvature env).im := by
      simp only [graph_node_251, graph_node_250, graph_node_249, graph_curvature_re, graph_curvature_im, graph_power_29_re, graph_power_29_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_31_re (env : ℕ → ℝ) :
    Annotated.value graph env 255 = ((inputCurvature env)^31).re := by
  calc
    _ = ((inputCurvature env)^30*inputCurvature env).re := by
      simp only [graph_node_255, graph_node_254, graph_node_253, graph_node_252, graph_curvature_re, graph_curvature_im, graph_power_30_re, graph_power_30_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_31_im (env : ℕ → ℝ) :
    Annotated.value graph env 258 = ((inputCurvature env)^31).im := by
  calc
    _ = ((inputCurvature env)^30*inputCurvature env).im := by
      simp only [graph_node_258, graph_node_257, graph_node_256, graph_curvature_re, graph_curvature_im, graph_power_30_re, graph_power_30_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_32_re (env : ℕ → ℝ) :
    Annotated.value graph env 262 = ((inputCurvature env)^32).re := by
  calc
    _ = ((inputCurvature env)^31*inputCurvature env).re := by
      simp only [graph_node_262, graph_node_261, graph_node_260, graph_node_259, graph_curvature_re, graph_curvature_im, graph_power_31_re, graph_power_31_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_32_im (env : ℕ → ℝ) :
    Annotated.value graph env 265 = ((inputCurvature env)^32).im := by
  calc
    _ = ((inputCurvature env)^31*inputCurvature env).im := by
      simp only [graph_node_265, graph_node_264, graph_node_263, graph_curvature_re, graph_curvature_im, graph_power_31_re, graph_power_31_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_33_re (env : ℕ → ℝ) :
    Annotated.value graph env 269 = ((inputCurvature env)^33).re := by
  calc
    _ = ((inputCurvature env)^32*inputCurvature env).re := by
      simp only [graph_node_269, graph_node_268, graph_node_267, graph_node_266, graph_curvature_re, graph_curvature_im, graph_power_32_re, graph_power_32_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_33_im (env : ℕ → ℝ) :
    Annotated.value graph env 272 = ((inputCurvature env)^33).im := by
  calc
    _ = ((inputCurvature env)^32*inputCurvature env).im := by
      simp only [graph_node_272, graph_node_271, graph_node_270, graph_curvature_re, graph_curvature_im, graph_power_32_re, graph_power_32_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_34_re (env : ℕ → ℝ) :
    Annotated.value graph env 276 = ((inputCurvature env)^34).re := by
  calc
    _ = ((inputCurvature env)^33*inputCurvature env).re := by
      simp only [graph_node_276, graph_node_275, graph_node_274, graph_node_273, graph_curvature_re, graph_curvature_im, graph_power_33_re, graph_power_33_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_34_im (env : ℕ → ℝ) :
    Annotated.value graph env 279 = ((inputCurvature env)^34).im := by
  calc
    _ = ((inputCurvature env)^33*inputCurvature env).im := by
      simp only [graph_node_279, graph_node_278, graph_node_277, graph_curvature_re, graph_curvature_im, graph_power_33_re, graph_power_33_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_35_re (env : ℕ → ℝ) :
    Annotated.value graph env 283 = ((inputCurvature env)^35).re := by
  calc
    _ = ((inputCurvature env)^34*inputCurvature env).re := by
      simp only [graph_node_283, graph_node_282, graph_node_281, graph_node_280, graph_curvature_re, graph_curvature_im, graph_power_34_re, graph_power_34_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_35_im (env : ℕ → ℝ) :
    Annotated.value graph env 286 = ((inputCurvature env)^35).im := by
  calc
    _ = ((inputCurvature env)^34*inputCurvature env).im := by
      simp only [graph_node_286, graph_node_285, graph_node_284, graph_curvature_re, graph_curvature_im, graph_power_34_re, graph_power_34_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_36_re (env : ℕ → ℝ) :
    Annotated.value graph env 290 = ((inputCurvature env)^36).re := by
  calc
    _ = ((inputCurvature env)^35*inputCurvature env).re := by
      simp only [graph_node_290, graph_node_289, graph_node_288, graph_node_287, graph_curvature_re, graph_curvature_im, graph_power_35_re, graph_power_35_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_36_im (env : ℕ → ℝ) :
    Annotated.value graph env 293 = ((inputCurvature env)^36).im := by
  calc
    _ = ((inputCurvature env)^35*inputCurvature env).im := by
      simp only [graph_node_293, graph_node_292, graph_node_291, graph_curvature_re, graph_curvature_im, graph_power_35_re, graph_power_35_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_37_re (env : ℕ → ℝ) :
    Annotated.value graph env 297 = ((inputCurvature env)^37).re := by
  calc
    _ = ((inputCurvature env)^36*inputCurvature env).re := by
      simp only [graph_node_297, graph_node_296, graph_node_295, graph_node_294, graph_curvature_re, graph_curvature_im, graph_power_36_re, graph_power_36_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_37_im (env : ℕ → ℝ) :
    Annotated.value graph env 300 = ((inputCurvature env)^37).im := by
  calc
    _ = ((inputCurvature env)^36*inputCurvature env).im := by
      simp only [graph_node_300, graph_node_299, graph_node_298, graph_curvature_re, graph_curvature_im, graph_power_36_re, graph_power_36_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_38_re (env : ℕ → ℝ) :
    Annotated.value graph env 304 = ((inputCurvature env)^38).re := by
  calc
    _ = ((inputCurvature env)^37*inputCurvature env).re := by
      simp only [graph_node_304, graph_node_303, graph_node_302, graph_node_301, graph_curvature_re, graph_curvature_im, graph_power_37_re, graph_power_37_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_38_im (env : ℕ → ℝ) :
    Annotated.value graph env 307 = ((inputCurvature env)^38).im := by
  calc
    _ = ((inputCurvature env)^37*inputCurvature env).im := by
      simp only [graph_node_307, graph_node_306, graph_node_305, graph_curvature_re, graph_curvature_im, graph_power_37_re, graph_power_37_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_39_re (env : ℕ → ℝ) :
    Annotated.value graph env 311 = ((inputCurvature env)^39).re := by
  calc
    _ = ((inputCurvature env)^38*inputCurvature env).re := by
      simp only [graph_node_311, graph_node_310, graph_node_309, graph_node_308, graph_curvature_re, graph_curvature_im, graph_power_38_re, graph_power_38_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_39_im (env : ℕ → ℝ) :
    Annotated.value graph env 314 = ((inputCurvature env)^39).im := by
  calc
    _ = ((inputCurvature env)^38*inputCurvature env).im := by
      simp only [graph_node_314, graph_node_313, graph_node_312, graph_curvature_re, graph_curvature_im, graph_power_38_re, graph_power_38_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_40_re (env : ℕ → ℝ) :
    Annotated.value graph env 318 = ((inputCurvature env)^40).re := by
  calc
    _ = ((inputCurvature env)^39*inputCurvature env).re := by
      simp only [graph_node_318, graph_node_317, graph_node_316, graph_node_315, graph_curvature_re, graph_curvature_im, graph_power_39_re, graph_power_39_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_40_im (env : ℕ → ℝ) :
    Annotated.value graph env 321 = ((inputCurvature env)^40).im := by
  calc
    _ = ((inputCurvature env)^39*inputCurvature env).im := by
      simp only [graph_node_321, graph_node_320, graph_node_319, graph_curvature_re, graph_curvature_im, graph_power_39_re, graph_power_39_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_41_re (env : ℕ → ℝ) :
    Annotated.value graph env 325 = ((inputCurvature env)^41).re := by
  calc
    _ = ((inputCurvature env)^40*inputCurvature env).re := by
      simp only [graph_node_325, graph_node_324, graph_node_323, graph_node_322, graph_curvature_re, graph_curvature_im, graph_power_40_re, graph_power_40_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_41_im (env : ℕ → ℝ) :
    Annotated.value graph env 328 = ((inputCurvature env)^41).im := by
  calc
    _ = ((inputCurvature env)^40*inputCurvature env).im := by
      simp only [graph_node_328, graph_node_327, graph_node_326, graph_curvature_re, graph_curvature_im, graph_power_40_re, graph_power_40_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_42_re (env : ℕ → ℝ) :
    Annotated.value graph env 332 = ((inputCurvature env)^42).re := by
  calc
    _ = ((inputCurvature env)^41*inputCurvature env).re := by
      simp only [graph_node_332, graph_node_331, graph_node_330, graph_node_329, graph_curvature_re, graph_curvature_im, graph_power_41_re, graph_power_41_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_42_im (env : ℕ → ℝ) :
    Annotated.value graph env 335 = ((inputCurvature env)^42).im := by
  calc
    _ = ((inputCurvature env)^41*inputCurvature env).im := by
      simp only [graph_node_335, graph_node_334, graph_node_333, graph_curvature_re, graph_curvature_im, graph_power_41_re, graph_power_41_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_43_re (env : ℕ → ℝ) :
    Annotated.value graph env 339 = ((inputCurvature env)^43).re := by
  calc
    _ = ((inputCurvature env)^42*inputCurvature env).re := by
      simp only [graph_node_339, graph_node_338, graph_node_337, graph_node_336, graph_curvature_re, graph_curvature_im, graph_power_42_re, graph_power_42_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_43_im (env : ℕ → ℝ) :
    Annotated.value graph env 342 = ((inputCurvature env)^43).im := by
  calc
    _ = ((inputCurvature env)^42*inputCurvature env).im := by
      simp only [graph_node_342, graph_node_341, graph_node_340, graph_curvature_re, graph_curvature_im, graph_power_42_re, graph_power_42_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_44_re (env : ℕ → ℝ) :
    Annotated.value graph env 346 = ((inputCurvature env)^44).re := by
  calc
    _ = ((inputCurvature env)^43*inputCurvature env).re := by
      simp only [graph_node_346, graph_node_345, graph_node_344, graph_node_343, graph_curvature_re, graph_curvature_im, graph_power_43_re, graph_power_43_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_44_im (env : ℕ → ℝ) :
    Annotated.value graph env 349 = ((inputCurvature env)^44).im := by
  calc
    _ = ((inputCurvature env)^43*inputCurvature env).im := by
      simp only [graph_node_349, graph_node_348, graph_node_347, graph_curvature_re, graph_curvature_im, graph_power_43_re, graph_power_43_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_45_re (env : ℕ → ℝ) :
    Annotated.value graph env 353 = ((inputCurvature env)^45).re := by
  calc
    _ = ((inputCurvature env)^44*inputCurvature env).re := by
      simp only [graph_node_353, graph_node_352, graph_node_351, graph_node_350, graph_curvature_re, graph_curvature_im, graph_power_44_re, graph_power_44_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_45_im (env : ℕ → ℝ) :
    Annotated.value graph env 356 = ((inputCurvature env)^45).im := by
  calc
    _ = ((inputCurvature env)^44*inputCurvature env).im := by
      simp only [graph_node_356, graph_node_355, graph_node_354, graph_curvature_re, graph_curvature_im, graph_power_44_re, graph_power_44_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_46_re (env : ℕ → ℝ) :
    Annotated.value graph env 360 = ((inputCurvature env)^46).re := by
  calc
    _ = ((inputCurvature env)^45*inputCurvature env).re := by
      simp only [graph_node_360, graph_node_359, graph_node_358, graph_node_357, graph_curvature_re, graph_curvature_im, graph_power_45_re, graph_power_45_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_46_im (env : ℕ → ℝ) :
    Annotated.value graph env 363 = ((inputCurvature env)^46).im := by
  calc
    _ = ((inputCurvature env)^45*inputCurvature env).im := by
      simp only [graph_node_363, graph_node_362, graph_node_361, graph_curvature_re, graph_curvature_im, graph_power_45_re, graph_power_45_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_47_re (env : ℕ → ℝ) :
    Annotated.value graph env 367 = ((inputCurvature env)^47).re := by
  calc
    _ = ((inputCurvature env)^46*inputCurvature env).re := by
      simp only [graph_node_367, graph_node_366, graph_node_365, graph_node_364, graph_curvature_re, graph_curvature_im, graph_power_46_re, graph_power_46_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_47_im (env : ℕ → ℝ) :
    Annotated.value graph env 370 = ((inputCurvature env)^47).im := by
  calc
    _ = ((inputCurvature env)^46*inputCurvature env).im := by
      simp only [graph_node_370, graph_node_369, graph_node_368, graph_curvature_re, graph_curvature_im, graph_power_46_re, graph_power_46_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_48_re (env : ℕ → ℝ) :
    Annotated.value graph env 374 = ((inputCurvature env)^48).re := by
  calc
    _ = ((inputCurvature env)^47*inputCurvature env).re := by
      simp only [graph_node_374, graph_node_373, graph_node_372, graph_node_371, graph_curvature_re, graph_curvature_im, graph_power_47_re, graph_power_47_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_48_im (env : ℕ → ℝ) :
    Annotated.value graph env 377 = ((inputCurvature env)^48).im := by
  calc
    _ = ((inputCurvature env)^47*inputCurvature env).im := by
      simp only [graph_node_377, graph_node_376, graph_node_375, graph_curvature_re, graph_curvature_im, graph_power_47_re, graph_power_47_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_49_re (env : ℕ → ℝ) :
    Annotated.value graph env 381 = ((inputCurvature env)^49).re := by
  calc
    _ = ((inputCurvature env)^48*inputCurvature env).re := by
      simp only [graph_node_381, graph_node_380, graph_node_379, graph_node_378, graph_curvature_re, graph_curvature_im, graph_power_48_re, graph_power_48_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_49_im (env : ℕ → ℝ) :
    Annotated.value graph env 384 = ((inputCurvature env)^49).im := by
  calc
    _ = ((inputCurvature env)^48*inputCurvature env).im := by
      simp only [graph_node_384, graph_node_383, graph_node_382, graph_curvature_re, graph_curvature_im, graph_power_48_re, graph_power_48_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_50_re (env : ℕ → ℝ) :
    Annotated.value graph env 388 = ((inputCurvature env)^50).re := by
  calc
    _ = ((inputCurvature env)^49*inputCurvature env).re := by
      simp only [graph_node_388, graph_node_387, graph_node_386, graph_node_385, graph_curvature_re, graph_curvature_im, graph_power_49_re, graph_power_49_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_50_im (env : ℕ → ℝ) :
    Annotated.value graph env 391 = ((inputCurvature env)^50).im := by
  calc
    _ = ((inputCurvature env)^49*inputCurvature env).im := by
      simp only [graph_node_391, graph_node_390, graph_node_389, graph_curvature_re, graph_curvature_im, graph_power_49_re, graph_power_49_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_51_re (env : ℕ → ℝ) :
    Annotated.value graph env 395 = ((inputCurvature env)^51).re := by
  calc
    _ = ((inputCurvature env)^50*inputCurvature env).re := by
      simp only [graph_node_395, graph_node_394, graph_node_393, graph_node_392, graph_curvature_re, graph_curvature_im, graph_power_50_re, graph_power_50_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_51_im (env : ℕ → ℝ) :
    Annotated.value graph env 398 = ((inputCurvature env)^51).im := by
  calc
    _ = ((inputCurvature env)^50*inputCurvature env).im := by
      simp only [graph_node_398, graph_node_397, graph_node_396, graph_curvature_re, graph_curvature_im, graph_power_50_re, graph_power_50_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_52_re (env : ℕ → ℝ) :
    Annotated.value graph env 402 = ((inputCurvature env)^52).re := by
  calc
    _ = ((inputCurvature env)^51*inputCurvature env).re := by
      simp only [graph_node_402, graph_node_401, graph_node_400, graph_node_399, graph_curvature_re, graph_curvature_im, graph_power_51_re, graph_power_51_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_52_im (env : ℕ → ℝ) :
    Annotated.value graph env 405 = ((inputCurvature env)^52).im := by
  calc
    _ = ((inputCurvature env)^51*inputCurvature env).im := by
      simp only [graph_node_405, graph_node_404, graph_node_403, graph_curvature_re, graph_curvature_im, graph_power_51_re, graph_power_51_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_53_re (env : ℕ → ℝ) :
    Annotated.value graph env 409 = ((inputCurvature env)^53).re := by
  calc
    _ = ((inputCurvature env)^52*inputCurvature env).re := by
      simp only [graph_node_409, graph_node_408, graph_node_407, graph_node_406, graph_curvature_re, graph_curvature_im, graph_power_52_re, graph_power_52_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_53_im (env : ℕ → ℝ) :
    Annotated.value graph env 412 = ((inputCurvature env)^53).im := by
  calc
    _ = ((inputCurvature env)^52*inputCurvature env).im := by
      simp only [graph_node_412, graph_node_411, graph_node_410, graph_curvature_re, graph_curvature_im, graph_power_52_re, graph_power_52_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_54_re (env : ℕ → ℝ) :
    Annotated.value graph env 416 = ((inputCurvature env)^54).re := by
  calc
    _ = ((inputCurvature env)^53*inputCurvature env).re := by
      simp only [graph_node_416, graph_node_415, graph_node_414, graph_node_413, graph_curvature_re, graph_curvature_im, graph_power_53_re, graph_power_53_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_54_im (env : ℕ → ℝ) :
    Annotated.value graph env 419 = ((inputCurvature env)^54).im := by
  calc
    _ = ((inputCurvature env)^53*inputCurvature env).im := by
      simp only [graph_node_419, graph_node_418, graph_node_417, graph_curvature_re, graph_curvature_im, graph_power_53_re, graph_power_53_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_55_re (env : ℕ → ℝ) :
    Annotated.value graph env 423 = ((inputCurvature env)^55).re := by
  calc
    _ = ((inputCurvature env)^54*inputCurvature env).re := by
      simp only [graph_node_423, graph_node_422, graph_node_421, graph_node_420, graph_curvature_re, graph_curvature_im, graph_power_54_re, graph_power_54_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_55_im (env : ℕ → ℝ) :
    Annotated.value graph env 426 = ((inputCurvature env)^55).im := by
  calc
    _ = ((inputCurvature env)^54*inputCurvature env).im := by
      simp only [graph_node_426, graph_node_425, graph_node_424, graph_curvature_re, graph_curvature_im, graph_power_54_re, graph_power_54_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_56_re (env : ℕ → ℝ) :
    Annotated.value graph env 430 = ((inputCurvature env)^56).re := by
  calc
    _ = ((inputCurvature env)^55*inputCurvature env).re := by
      simp only [graph_node_430, graph_node_429, graph_node_428, graph_node_427, graph_curvature_re, graph_curvature_im, graph_power_55_re, graph_power_55_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_56_im (env : ℕ → ℝ) :
    Annotated.value graph env 433 = ((inputCurvature env)^56).im := by
  calc
    _ = ((inputCurvature env)^55*inputCurvature env).im := by
      simp only [graph_node_433, graph_node_432, graph_node_431, graph_curvature_re, graph_curvature_im, graph_power_55_re, graph_power_55_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_57_re (env : ℕ → ℝ) :
    Annotated.value graph env 437 = ((inputCurvature env)^57).re := by
  calc
    _ = ((inputCurvature env)^56*inputCurvature env).re := by
      simp only [graph_node_437, graph_node_436, graph_node_435, graph_node_434, graph_curvature_re, graph_curvature_im, graph_power_56_re, graph_power_56_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_57_im (env : ℕ → ℝ) :
    Annotated.value graph env 440 = ((inputCurvature env)^57).im := by
  calc
    _ = ((inputCurvature env)^56*inputCurvature env).im := by
      simp only [graph_node_440, graph_node_439, graph_node_438, graph_curvature_re, graph_curvature_im, graph_power_56_re, graph_power_56_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_58_re (env : ℕ → ℝ) :
    Annotated.value graph env 444 = ((inputCurvature env)^58).re := by
  calc
    _ = ((inputCurvature env)^57*inputCurvature env).re := by
      simp only [graph_node_444, graph_node_443, graph_node_442, graph_node_441, graph_curvature_re, graph_curvature_im, graph_power_57_re, graph_power_57_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_58_im (env : ℕ → ℝ) :
    Annotated.value graph env 447 = ((inputCurvature env)^58).im := by
  calc
    _ = ((inputCurvature env)^57*inputCurvature env).im := by
      simp only [graph_node_447, graph_node_446, graph_node_445, graph_curvature_re, graph_curvature_im, graph_power_57_re, graph_power_57_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_59_re (env : ℕ → ℝ) :
    Annotated.value graph env 451 = ((inputCurvature env)^59).re := by
  calc
    _ = ((inputCurvature env)^58*inputCurvature env).re := by
      simp only [graph_node_451, graph_node_450, graph_node_449, graph_node_448, graph_curvature_re, graph_curvature_im, graph_power_58_re, graph_power_58_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_59_im (env : ℕ → ℝ) :
    Annotated.value graph env 454 = ((inputCurvature env)^59).im := by
  calc
    _ = ((inputCurvature env)^58*inputCurvature env).im := by
      simp only [graph_node_454, graph_node_453, graph_node_452, graph_curvature_re, graph_curvature_im, graph_power_58_re, graph_power_58_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_60_re (env : ℕ → ℝ) :
    Annotated.value graph env 458 = ((inputCurvature env)^60).re := by
  calc
    _ = ((inputCurvature env)^59*inputCurvature env).re := by
      simp only [graph_node_458, graph_node_457, graph_node_456, graph_node_455, graph_curvature_re, graph_curvature_im, graph_power_59_re, graph_power_59_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_60_im (env : ℕ → ℝ) :
    Annotated.value graph env 461 = ((inputCurvature env)^60).im := by
  calc
    _ = ((inputCurvature env)^59*inputCurvature env).im := by
      simp only [graph_node_461, graph_node_460, graph_node_459, graph_curvature_re, graph_curvature_im, graph_power_59_re, graph_power_59_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_61_re (env : ℕ → ℝ) :
    Annotated.value graph env 465 = ((inputCurvature env)^61).re := by
  calc
    _ = ((inputCurvature env)^60*inputCurvature env).re := by
      simp only [graph_node_465, graph_node_464, graph_node_463, graph_node_462, graph_curvature_re, graph_curvature_im, graph_power_60_re, graph_power_60_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_61_im (env : ℕ → ℝ) :
    Annotated.value graph env 468 = ((inputCurvature env)^61).im := by
  calc
    _ = ((inputCurvature env)^60*inputCurvature env).im := by
      simp only [graph_node_468, graph_node_467, graph_node_466, graph_curvature_re, graph_curvature_im, graph_power_60_re, graph_power_60_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_62_re (env : ℕ → ℝ) :
    Annotated.value graph env 472 = ((inputCurvature env)^62).re := by
  calc
    _ = ((inputCurvature env)^61*inputCurvature env).re := by
      simp only [graph_node_472, graph_node_471, graph_node_470, graph_node_469, graph_curvature_re, graph_curvature_im, graph_power_61_re, graph_power_61_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_62_im (env : ℕ → ℝ) :
    Annotated.value graph env 475 = ((inputCurvature env)^62).im := by
  calc
    _ = ((inputCurvature env)^61*inputCurvature env).im := by
      simp only [graph_node_475, graph_node_474, graph_node_473, graph_curvature_re, graph_curvature_im, graph_power_61_re, graph_power_61_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_63_re (env : ℕ → ℝ) :
    Annotated.value graph env 479 = ((inputCurvature env)^63).re := by
  calc
    _ = ((inputCurvature env)^62*inputCurvature env).re := by
      simp only [graph_node_479, graph_node_478, graph_node_477, graph_node_476, graph_curvature_re, graph_curvature_im, graph_power_62_re, graph_power_62_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_63_im (env : ℕ → ℝ) :
    Annotated.value graph env 482 = ((inputCurvature env)^63).im := by
  calc
    _ = ((inputCurvature env)^62*inputCurvature env).im := by
      simp only [graph_node_482, graph_node_481, graph_node_480, graph_curvature_re, graph_curvature_im, graph_power_62_re, graph_power_62_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_64_re (env : ℕ → ℝ) :
    Annotated.value graph env 486 = ((inputCurvature env)^64).re := by
  calc
    _ = ((inputCurvature env)^63*inputCurvature env).re := by
      simp only [graph_node_486, graph_node_485, graph_node_484, graph_node_483, graph_curvature_re, graph_curvature_im, graph_power_63_re, graph_power_63_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_64_im (env : ℕ → ℝ) :
    Annotated.value graph env 489 = ((inputCurvature env)^64).im := by
  calc
    _ = ((inputCurvature env)^63*inputCurvature env).im := by
      simp only [graph_node_489, graph_node_488, graph_node_487, graph_curvature_re, graph_curvature_im, graph_power_63_re, graph_power_63_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_65_re (env : ℕ → ℝ) :
    Annotated.value graph env 493 = ((inputCurvature env)^65).re := by
  calc
    _ = ((inputCurvature env)^64*inputCurvature env).re := by
      simp only [graph_node_493, graph_node_492, graph_node_491, graph_node_490, graph_curvature_re, graph_curvature_im, graph_power_64_re, graph_power_64_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_65_im (env : ℕ → ℝ) :
    Annotated.value graph env 496 = ((inputCurvature env)^65).im := by
  calc
    _ = ((inputCurvature env)^64*inputCurvature env).im := by
      simp only [graph_node_496, graph_node_495, graph_node_494, graph_curvature_re, graph_curvature_im, graph_power_64_re, graph_power_64_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_66_re (env : ℕ → ℝ) :
    Annotated.value graph env 500 = ((inputCurvature env)^66).re := by
  calc
    _ = ((inputCurvature env)^65*inputCurvature env).re := by
      simp only [graph_node_500, graph_node_499, graph_node_498, graph_node_497, graph_curvature_re, graph_curvature_im, graph_power_65_re, graph_power_65_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_power_66_im (env : ℕ → ℝ) :
    Annotated.value graph env 503 = ((inputCurvature env)^66).im := by
  calc
    _ = ((inputCurvature env)^65*inputCurvature env).im := by
      simp only [graph_node_503, graph_node_502, graph_node_501, graph_curvature_re, graph_curvature_im, graph_power_65_re, graph_power_65_im, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    _ = _ := by rw [← pow_succ]

theorem graph_poly_0_0_0 (env : ℕ → ℝ) :
    Annotated.value graph env 3 = Erdos513.Theta.oddCosine 0 (1) := by
  simp only [graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_1 (env : ℕ → ℝ) :
    Annotated.value graph env 505 = Erdos513.Theta.oddCosine 1 (1) := by
  simp only [graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_2 (env : ℕ → ℝ) :
    Annotated.value graph env 509 = Erdos513.Theta.oddCosine 2 (1) := by
  simp only [graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_3 (env : ℕ → ℝ) :
    Annotated.value graph env 522 = Erdos513.Theta.oddCosine 3 (1) := by
  simp only [graph_node_522, graph_node_521, graph_node_520, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_4 (env : ℕ → ℝ) :
    Annotated.value graph env 534 = Erdos513.Theta.oddCosine 4 (1) := by
  simp only [graph_node_534, graph_node_533, graph_node_532, graph_node_522, graph_node_521, graph_node_520, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_5 (env : ℕ → ℝ) :
    Annotated.value graph env 547 = Erdos513.Theta.oddCosine 5 (1) := by
  simp only [graph_node_547, graph_node_546, graph_node_545, graph_node_534, graph_node_533, graph_node_532, graph_node_522, graph_node_521, graph_node_520, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_6 (env : ℕ → ℝ) :
    Annotated.value graph env 560 = Erdos513.Theta.oddCosine 6 (1) := by
  simp only [graph_node_560, graph_node_559, graph_node_558, graph_node_547, graph_node_546, graph_node_545, graph_node_534, graph_node_533, graph_node_532, graph_node_522, graph_node_521, graph_node_520, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_7 (env : ℕ → ℝ) :
    Annotated.value graph env 573 = Erdos513.Theta.oddCosine 7 (1) := by
  simp only [graph_node_573, graph_node_572, graph_node_571, graph_node_560, graph_node_559, graph_node_558, graph_node_547, graph_node_546, graph_node_545, graph_node_534, graph_node_533, graph_node_532, graph_node_522, graph_node_521, graph_node_520, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_8 (env : ℕ → ℝ) :
    Annotated.value graph env 586 = Erdos513.Theta.oddCosine 8 (1) := by
  simp only [graph_node_586, graph_node_585, graph_node_584, graph_node_573, graph_node_572, graph_node_571, graph_node_560, graph_node_559, graph_node_558, graph_node_547, graph_node_546, graph_node_545, graph_node_534, graph_node_533, graph_node_532, graph_node_522, graph_node_521, graph_node_520, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_9 (env : ℕ → ℝ) :
    Annotated.value graph env 599 = Erdos513.Theta.oddCosine 9 (1) := by
  simp only [graph_node_599, graph_node_598, graph_node_597, graph_node_586, graph_node_585, graph_node_584, graph_node_573, graph_node_572, graph_node_571, graph_node_560, graph_node_559, graph_node_558, graph_node_547, graph_node_546, graph_node_545, graph_node_534, graph_node_533, graph_node_532, graph_node_522, graph_node_521, graph_node_520, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_10 (env : ℕ → ℝ) :
    Annotated.value graph env 612 = Erdos513.Theta.oddCosine 10 (1) := by
  simp only [graph_node_612, graph_node_611, graph_node_610, graph_node_599, graph_node_598, graph_node_597, graph_node_586, graph_node_585, graph_node_584, graph_node_573, graph_node_572, graph_node_571, graph_node_560, graph_node_559, graph_node_558, graph_node_547, graph_node_546, graph_node_545, graph_node_534, graph_node_533, graph_node_532, graph_node_522, graph_node_521, graph_node_520, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_0_11 (env : ℕ → ℝ) :
    Annotated.value graph env 625 = Erdos513.Theta.oddCosine 11 (1) := by
  simp only [graph_node_625, graph_node_624, graph_node_623, graph_node_612, graph_node_611, graph_node_610, graph_node_599, graph_node_598, graph_node_597, graph_node_586, graph_node_585, graph_node_584, graph_node_573, graph_node_572, graph_node_571, graph_node_560, graph_node_559, graph_node_558, graph_node_547, graph_node_546, graph_node_545, graph_node_534, graph_node_533, graph_node_532, graph_node_522, graph_node_521, graph_node_520, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_0 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = ThetaAngularJets.first 0 (1) := by
  simp only [graph_node_4]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_1 (env : ℕ → ℝ) :
    Annotated.value graph env 14 = ThetaAngularJets.first 1 (1) := by
  simp only [graph_node_14]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_2 (env : ℕ → ℝ) :
    Annotated.value graph env 514 = ThetaAngularJets.first 2 (1) := by
  simp only [graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_3 (env : ℕ → ℝ) :
    Annotated.value graph env 527 = ThetaAngularJets.first 3 (1) := by
  simp only [graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_4 (env : ℕ → ℝ) :
    Annotated.value graph env 539 = ThetaAngularJets.first 4 (1) := by
  simp only [graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_5 (env : ℕ → ℝ) :
    Annotated.value graph env 552 = ThetaAngularJets.first 5 (1) := by
  simp only [graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_6 (env : ℕ → ℝ) :
    Annotated.value graph env 565 = ThetaAngularJets.first 6 (1) := by
  simp only [graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_7 (env : ℕ → ℝ) :
    Annotated.value graph env 578 = ThetaAngularJets.first 7 (1) := by
  simp only [graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_559, graph_node_558, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_8 (env : ℕ → ℝ) :
    Annotated.value graph env 591 = ThetaAngularJets.first 8 (1) := by
  simp only [graph_node_591, graph_node_590, graph_node_589, graph_node_588, graph_node_587, graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_573, graph_node_572, graph_node_571, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_559, graph_node_558, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_9 (env : ℕ → ℝ) :
    Annotated.value graph env 604 = ThetaAngularJets.first 9 (1) := by
  simp only [graph_node_604, graph_node_603, graph_node_602, graph_node_601, graph_node_600, graph_node_591, graph_node_590, graph_node_589, graph_node_588, graph_node_587, graph_node_586, graph_node_585, graph_node_584, graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_573, graph_node_572, graph_node_571, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_559, graph_node_558, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_10 (env : ℕ → ℝ) :
    Annotated.value graph env 617 = ThetaAngularJets.first 10 (1) := by
  simp only [graph_node_617, graph_node_616, graph_node_615, graph_node_614, graph_node_613, graph_node_604, graph_node_603, graph_node_602, graph_node_601, graph_node_600, graph_node_599, graph_node_598, graph_node_597, graph_node_591, graph_node_590, graph_node_589, graph_node_588, graph_node_587, graph_node_586, graph_node_585, graph_node_584, graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_573, graph_node_572, graph_node_571, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_559, graph_node_558, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_1_11 (env : ℕ → ℝ) :
    Annotated.value graph env 630 = ThetaAngularJets.first 11 (1) := by
  simp only [graph_node_630, graph_node_629, graph_node_628, graph_node_627, graph_node_626, graph_node_617, graph_node_616, graph_node_615, graph_node_614, graph_node_613, graph_node_612, graph_node_611, graph_node_610, graph_node_604, graph_node_603, graph_node_602, graph_node_601, graph_node_600, graph_node_599, graph_node_598, graph_node_597, graph_node_591, graph_node_590, graph_node_589, graph_node_588, graph_node_587, graph_node_586, graph_node_585, graph_node_584, graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_573, graph_node_572, graph_node_571, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_559, graph_node_558, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_0 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = ThetaAngularJets.second 0 (1) := by
  simp only [graph_node_4]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_1 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = ThetaAngularJets.second 1 (1) := by
  simp only [graph_node_4]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_2 (env : ℕ → ℝ) :
    Annotated.value graph env 519 = ThetaAngularJets.second 2 (1) := by
  simp only [graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_513, graph_node_507, graph_node_506, graph_node_504, graph_node_14, graph_node_11, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_3 (env : ℕ → ℝ) :
    Annotated.value graph env 531 = ThetaAngularJets.second 3 (1) := by
  simp only [graph_node_531, graph_node_530, graph_node_529, graph_node_528, graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_4 (env : ℕ → ℝ) :
    Annotated.value graph env 544 = ThetaAngularJets.second 4 (1) := by
  simp only [graph_node_544, graph_node_543, graph_node_542, graph_node_541, graph_node_540, graph_node_531, graph_node_530, graph_node_529, graph_node_528, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_5 (env : ℕ → ℝ) :
    Annotated.value graph env 557 = ThetaAngularJets.second 5 (1) := by
  simp only [graph_node_557, graph_node_556, graph_node_555, graph_node_554, graph_node_553, graph_node_544, graph_node_543, graph_node_542, graph_node_541, graph_node_540, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_531, graph_node_530, graph_node_529, graph_node_528, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_6 (env : ℕ → ℝ) :
    Annotated.value graph env 570 = ThetaAngularJets.second 6 (1) := by
  simp only [graph_node_570, graph_node_569, graph_node_568, graph_node_567, graph_node_566, graph_node_557, graph_node_556, graph_node_555, graph_node_554, graph_node_553, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_544, graph_node_543, graph_node_542, graph_node_541, graph_node_540, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_531, graph_node_530, graph_node_529, graph_node_528, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_7 (env : ℕ → ℝ) :
    Annotated.value graph env 583 = ThetaAngularJets.second 7 (1) := by
  simp only [graph_node_583, graph_node_582, graph_node_581, graph_node_580, graph_node_579, graph_node_570, graph_node_569, graph_node_568, graph_node_567, graph_node_566, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_557, graph_node_556, graph_node_555, graph_node_554, graph_node_553, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_544, graph_node_543, graph_node_542, graph_node_541, graph_node_540, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_531, graph_node_530, graph_node_529, graph_node_528, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_8 (env : ℕ → ℝ) :
    Annotated.value graph env 596 = ThetaAngularJets.second 8 (1) := by
  simp only [graph_node_596, graph_node_595, graph_node_594, graph_node_593, graph_node_592, graph_node_583, graph_node_582, graph_node_581, graph_node_580, graph_node_579, graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_570, graph_node_569, graph_node_568, graph_node_567, graph_node_566, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_559, graph_node_558, graph_node_557, graph_node_556, graph_node_555, graph_node_554, graph_node_553, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_544, graph_node_543, graph_node_542, graph_node_541, graph_node_540, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_531, graph_node_530, graph_node_529, graph_node_528, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_9 (env : ℕ → ℝ) :
    Annotated.value graph env 609 = ThetaAngularJets.second 9 (1) := by
  simp only [graph_node_609, graph_node_608, graph_node_607, graph_node_606, graph_node_605, graph_node_596, graph_node_595, graph_node_594, graph_node_593, graph_node_592, graph_node_591, graph_node_590, graph_node_589, graph_node_588, graph_node_587, graph_node_583, graph_node_582, graph_node_581, graph_node_580, graph_node_579, graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_573, graph_node_572, graph_node_571, graph_node_570, graph_node_569, graph_node_568, graph_node_567, graph_node_566, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_559, graph_node_558, graph_node_557, graph_node_556, graph_node_555, graph_node_554, graph_node_553, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_544, graph_node_543, graph_node_542, graph_node_541, graph_node_540, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_531, graph_node_530, graph_node_529, graph_node_528, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_10 (env : ℕ → ℝ) :
    Annotated.value graph env 622 = ThetaAngularJets.second 10 (1) := by
  simp only [graph_node_622, graph_node_621, graph_node_620, graph_node_619, graph_node_618, graph_node_609, graph_node_608, graph_node_607, graph_node_606, graph_node_605, graph_node_604, graph_node_603, graph_node_602, graph_node_601, graph_node_600, graph_node_596, graph_node_595, graph_node_594, graph_node_593, graph_node_592, graph_node_591, graph_node_590, graph_node_589, graph_node_588, graph_node_587, graph_node_586, graph_node_585, graph_node_584, graph_node_583, graph_node_582, graph_node_581, graph_node_580, graph_node_579, graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_573, graph_node_572, graph_node_571, graph_node_570, graph_node_569, graph_node_568, graph_node_567, graph_node_566, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_559, graph_node_558, graph_node_557, graph_node_556, graph_node_555, graph_node_554, graph_node_553, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_544, graph_node_543, graph_node_542, graph_node_541, graph_node_540, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_531, graph_node_530, graph_node_529, graph_node_528, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_0_2_11 (env : ℕ → ℝ) :
    Annotated.value graph env 635 = ThetaAngularJets.second 11 (1) := by
  simp only [graph_node_635, graph_node_634, graph_node_633, graph_node_632, graph_node_631, graph_node_622, graph_node_621, graph_node_620, graph_node_619, graph_node_618, graph_node_617, graph_node_616, graph_node_615, graph_node_614, graph_node_613, graph_node_609, graph_node_608, graph_node_607, graph_node_606, graph_node_605, graph_node_604, graph_node_603, graph_node_602, graph_node_601, graph_node_600, graph_node_599, graph_node_598, graph_node_597, graph_node_596, graph_node_595, graph_node_594, graph_node_593, graph_node_592, graph_node_591, graph_node_590, graph_node_589, graph_node_588, graph_node_587, graph_node_586, graph_node_585, graph_node_584, graph_node_583, graph_node_582, graph_node_581, graph_node_580, graph_node_579, graph_node_578, graph_node_577, graph_node_576, graph_node_575, graph_node_574, graph_node_573, graph_node_572, graph_node_571, graph_node_570, graph_node_569, graph_node_568, graph_node_567, graph_node_566, graph_node_565, graph_node_564, graph_node_563, graph_node_562, graph_node_561, graph_node_560, graph_node_559, graph_node_558, graph_node_557, graph_node_556, graph_node_555, graph_node_554, graph_node_553, graph_node_552, graph_node_551, graph_node_550, graph_node_549, graph_node_548, graph_node_547, graph_node_546, graph_node_545, graph_node_544, graph_node_543, graph_node_542, graph_node_541, graph_node_540, graph_node_539, graph_node_538, graph_node_537, graph_node_536, graph_node_535, graph_node_534, graph_node_533, graph_node_532, graph_node_531, graph_node_530, graph_node_529, graph_node_528, graph_node_527, graph_node_526, graph_node_525, graph_node_524, graph_node_523, graph_node_522, graph_node_521, graph_node_520, graph_node_519, graph_node_518, graph_node_517, graph_node_516, graph_node_515, graph_node_514, graph_node_513, graph_node_512, graph_node_511, graph_node_510, graph_node_509, graph_node_508, graph_node_507, graph_node_506, graph_node_505, graph_node_504, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_0 (env : ℕ → ℝ) :
    Annotated.value graph env 3 = Erdos513.Theta.oddCosine 0 (env 2) := by
  simp only [graph_node_3]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_1 (env : ℕ → ℝ) :
    Annotated.value graph env 1495 = Erdos513.Theta.oddCosine 1 (env 2) := by
  simp only [graph_node_1495, graph_node_1494, graph_node_31, graph_node_23, graph_node_14, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_2 (env : ℕ → ℝ) :
    Annotated.value graph env 1498 = Erdos513.Theta.oddCosine 2 (env 2) := by
  simp only [graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_3 (env : ℕ → ℝ) :
    Annotated.value graph env 1508 = Erdos513.Theta.oddCosine 3 (env 2) := by
  simp only [graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_4 (env : ℕ → ℝ) :
    Annotated.value graph env 1519 = Erdos513.Theta.oddCosine 4 (env 2) := by
  simp only [graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_5 (env : ℕ → ℝ) :
    Annotated.value graph env 1532 = Erdos513.Theta.oddCosine 5 (env 2) := by
  simp only [graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_6 (env : ℕ → ℝ) :
    Annotated.value graph env 1545 = Erdos513.Theta.oddCosine 6 (env 2) := by
  simp only [graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_7 (env : ℕ → ℝ) :
    Annotated.value graph env 1558 = Erdos513.Theta.oddCosine 7 (env 2) := by
  simp only [graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_8 (env : ℕ → ℝ) :
    Annotated.value graph env 1571 = Erdos513.Theta.oddCosine 8 (env 2) := by
  simp only [graph_node_1571, graph_node_1570, graph_node_1569, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_9 (env : ℕ → ℝ) :
    Annotated.value graph env 1584 = Erdos513.Theta.oddCosine 9 (env 2) := by
  simp only [graph_node_1584, graph_node_1583, graph_node_1582, graph_node_1571, graph_node_1570, graph_node_1569, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_10 (env : ℕ → ℝ) :
    Annotated.value graph env 1597 = Erdos513.Theta.oddCosine 10 (env 2) := by
  simp only [graph_node_1597, graph_node_1596, graph_node_1595, graph_node_1584, graph_node_1583, graph_node_1582, graph_node_1571, graph_node_1570, graph_node_1569, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_0_11 (env : ℕ → ℝ) :
    Annotated.value graph env 1610 = Erdos513.Theta.oddCosine 11 (env 2) := by
  simp only [graph_node_1610, graph_node_1609, graph_node_1608, graph_node_1597, graph_node_1596, graph_node_1595, graph_node_1584, graph_node_1583, graph_node_1582, graph_node_1571, graph_node_1570, graph_node_1569, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_0 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = ThetaAngularJets.first 0 (env 2) := by
  simp only [graph_node_4]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_1 (env : ℕ → ℝ) :
    Annotated.value graph env 14 = ThetaAngularJets.first 1 (env 2) := by
  simp only [graph_node_14]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_2 (env : ℕ → ℝ) :
    Annotated.value graph env 1502 = ThetaAngularJets.first 2 (env 2) := by
  simp only [graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_4, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_3 (env : ℕ → ℝ) :
    Annotated.value graph env 1512 = ThetaAngularJets.first 3 (env 2) := by
  simp only [graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_4 (env : ℕ → ℝ) :
    Annotated.value graph env 1524 = ThetaAngularJets.first 4 (env 2) := by
  simp only [graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_5 (env : ℕ → ℝ) :
    Annotated.value graph env 1537 = ThetaAngularJets.first 5 (env 2) := by
  simp only [graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_6 (env : ℕ → ℝ) :
    Annotated.value graph env 1550 = ThetaAngularJets.first 6 (env 2) := by
  simp only [graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_7 (env : ℕ → ℝ) :
    Annotated.value graph env 1563 = ThetaAngularJets.first 7 (env 2) := by
  simp only [graph_node_1563, graph_node_1562, graph_node_1561, graph_node_1560, graph_node_1559, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_8 (env : ℕ → ℝ) :
    Annotated.value graph env 1576 = ThetaAngularJets.first 8 (env 2) := by
  simp only [graph_node_1576, graph_node_1575, graph_node_1574, graph_node_1573, graph_node_1572, graph_node_1563, graph_node_1562, graph_node_1561, graph_node_1560, graph_node_1559, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_9 (env : ℕ → ℝ) :
    Annotated.value graph env 1589 = ThetaAngularJets.first 9 (env 2) := by
  simp only [graph_node_1589, graph_node_1588, graph_node_1587, graph_node_1586, graph_node_1585, graph_node_1576, graph_node_1575, graph_node_1574, graph_node_1573, graph_node_1572, graph_node_1571, graph_node_1570, graph_node_1569, graph_node_1563, graph_node_1562, graph_node_1561, graph_node_1560, graph_node_1559, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_10 (env : ℕ → ℝ) :
    Annotated.value graph env 1602 = ThetaAngularJets.first 10 (env 2) := by
  simp only [graph_node_1602, graph_node_1601, graph_node_1600, graph_node_1599, graph_node_1598, graph_node_1589, graph_node_1588, graph_node_1587, graph_node_1586, graph_node_1585, graph_node_1584, graph_node_1583, graph_node_1582, graph_node_1576, graph_node_1575, graph_node_1574, graph_node_1573, graph_node_1572, graph_node_1571, graph_node_1570, graph_node_1569, graph_node_1563, graph_node_1562, graph_node_1561, graph_node_1560, graph_node_1559, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_1_11 (env : ℕ → ℝ) :
    Annotated.value graph env 1615 = ThetaAngularJets.first 11 (env 2) := by
  simp only [graph_node_1615, graph_node_1614, graph_node_1613, graph_node_1612, graph_node_1611, graph_node_1602, graph_node_1601, graph_node_1600, graph_node_1599, graph_node_1598, graph_node_1597, graph_node_1596, graph_node_1595, graph_node_1589, graph_node_1588, graph_node_1587, graph_node_1586, graph_node_1585, graph_node_1584, graph_node_1583, graph_node_1582, graph_node_1576, graph_node_1575, graph_node_1574, graph_node_1573, graph_node_1572, graph_node_1571, graph_node_1570, graph_node_1569, graph_node_1563, graph_node_1562, graph_node_1561, graph_node_1560, graph_node_1559, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_0 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = ThetaAngularJets.second 0 (env 2) := by
  simp only [graph_node_4]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_1 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = ThetaAngularJets.second 1 (env 2) := by
  simp only [graph_node_4]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_2 (env : ℕ → ℝ) :
    Annotated.value graph env 1505 = ThetaAngularJets.second 2 (env 2) := by
  simp only [graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1496, graph_node_1494, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_14, graph_node_11, graph_node_4, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_3 (env : ℕ → ℝ) :
    Annotated.value graph env 1516 = ThetaAngularJets.second 3 (env 2) := by
  simp only [graph_node_1516, graph_node_1515, graph_node_1514, graph_node_1513, graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_4, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_4 (env : ℕ → ℝ) :
    Annotated.value graph env 1529 = ThetaAngularJets.second 4 (env 2) := by
  simp only [graph_node_1529, graph_node_1528, graph_node_1527, graph_node_1526, graph_node_1525, graph_node_1516, graph_node_1515, graph_node_1514, graph_node_1513, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_5 (env : ℕ → ℝ) :
    Annotated.value graph env 1542 = ThetaAngularJets.second 5 (env 2) := by
  simp only [graph_node_1542, graph_node_1541, graph_node_1540, graph_node_1539, graph_node_1538, graph_node_1529, graph_node_1528, graph_node_1527, graph_node_1526, graph_node_1525, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1516, graph_node_1515, graph_node_1514, graph_node_1513, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_6 (env : ℕ → ℝ) :
    Annotated.value graph env 1555 = ThetaAngularJets.second 6 (env 2) := by
  simp only [graph_node_1555, graph_node_1554, graph_node_1553, graph_node_1552, graph_node_1551, graph_node_1542, graph_node_1541, graph_node_1540, graph_node_1539, graph_node_1538, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1529, graph_node_1528, graph_node_1527, graph_node_1526, graph_node_1525, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1516, graph_node_1515, graph_node_1514, graph_node_1513, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_7 (env : ℕ → ℝ) :
    Annotated.value graph env 1568 = ThetaAngularJets.second 7 (env 2) := by
  simp only [graph_node_1568, graph_node_1567, graph_node_1566, graph_node_1565, graph_node_1564, graph_node_1555, graph_node_1554, graph_node_1553, graph_node_1552, graph_node_1551, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1542, graph_node_1541, graph_node_1540, graph_node_1539, graph_node_1538, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1529, graph_node_1528, graph_node_1527, graph_node_1526, graph_node_1525, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1516, graph_node_1515, graph_node_1514, graph_node_1513, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_8 (env : ℕ → ℝ) :
    Annotated.value graph env 1581 = ThetaAngularJets.second 8 (env 2) := by
  simp only [graph_node_1581, graph_node_1580, graph_node_1579, graph_node_1578, graph_node_1577, graph_node_1568, graph_node_1567, graph_node_1566, graph_node_1565, graph_node_1564, graph_node_1563, graph_node_1562, graph_node_1561, graph_node_1560, graph_node_1559, graph_node_1555, graph_node_1554, graph_node_1553, graph_node_1552, graph_node_1551, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1542, graph_node_1541, graph_node_1540, graph_node_1539, graph_node_1538, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1529, graph_node_1528, graph_node_1527, graph_node_1526, graph_node_1525, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1516, graph_node_1515, graph_node_1514, graph_node_1513, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_9 (env : ℕ → ℝ) :
    Annotated.value graph env 1594 = ThetaAngularJets.second 9 (env 2) := by
  simp only [graph_node_1594, graph_node_1593, graph_node_1592, graph_node_1591, graph_node_1590, graph_node_1581, graph_node_1580, graph_node_1579, graph_node_1578, graph_node_1577, graph_node_1576, graph_node_1575, graph_node_1574, graph_node_1573, graph_node_1572, graph_node_1568, graph_node_1567, graph_node_1566, graph_node_1565, graph_node_1564, graph_node_1563, graph_node_1562, graph_node_1561, graph_node_1560, graph_node_1559, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1555, graph_node_1554, graph_node_1553, graph_node_1552, graph_node_1551, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1542, graph_node_1541, graph_node_1540, graph_node_1539, graph_node_1538, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1529, graph_node_1528, graph_node_1527, graph_node_1526, graph_node_1525, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1516, graph_node_1515, graph_node_1514, graph_node_1513, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_10 (env : ℕ → ℝ) :
    Annotated.value graph env 1607 = ThetaAngularJets.second 10 (env 2) := by
  simp only [graph_node_1607, graph_node_1606, graph_node_1605, graph_node_1604, graph_node_1603, graph_node_1594, graph_node_1593, graph_node_1592, graph_node_1591, graph_node_1590, graph_node_1589, graph_node_1588, graph_node_1587, graph_node_1586, graph_node_1585, graph_node_1581, graph_node_1580, graph_node_1579, graph_node_1578, graph_node_1577, graph_node_1576, graph_node_1575, graph_node_1574, graph_node_1573, graph_node_1572, graph_node_1571, graph_node_1570, graph_node_1569, graph_node_1568, graph_node_1567, graph_node_1566, graph_node_1565, graph_node_1564, graph_node_1563, graph_node_1562, graph_node_1561, graph_node_1560, graph_node_1559, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1555, graph_node_1554, graph_node_1553, graph_node_1552, graph_node_1551, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1542, graph_node_1541, graph_node_1540, graph_node_1539, graph_node_1538, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1529, graph_node_1528, graph_node_1527, graph_node_1526, graph_node_1525, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1516, graph_node_1515, graph_node_1514, graph_node_1513, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

theorem graph_poly_1_2_11 (env : ℕ → ℝ) :
    Annotated.value graph env 1620 = ThetaAngularJets.second 11 (env 2) := by
  simp only [graph_node_1620, graph_node_1619, graph_node_1618, graph_node_1617, graph_node_1616, graph_node_1607, graph_node_1606, graph_node_1605, graph_node_1604, graph_node_1603, graph_node_1602, graph_node_1601, graph_node_1600, graph_node_1599, graph_node_1598, graph_node_1594, graph_node_1593, graph_node_1592, graph_node_1591, graph_node_1590, graph_node_1589, graph_node_1588, graph_node_1587, graph_node_1586, graph_node_1585, graph_node_1584, graph_node_1583, graph_node_1582, graph_node_1581, graph_node_1580, graph_node_1579, graph_node_1578, graph_node_1577, graph_node_1576, graph_node_1575, graph_node_1574, graph_node_1573, graph_node_1572, graph_node_1571, graph_node_1570, graph_node_1569, graph_node_1568, graph_node_1567, graph_node_1566, graph_node_1565, graph_node_1564, graph_node_1563, graph_node_1562, graph_node_1561, graph_node_1560, graph_node_1559, graph_node_1558, graph_node_1557, graph_node_1556, graph_node_1555, graph_node_1554, graph_node_1553, graph_node_1552, graph_node_1551, graph_node_1550, graph_node_1549, graph_node_1548, graph_node_1547, graph_node_1546, graph_node_1545, graph_node_1544, graph_node_1543, graph_node_1542, graph_node_1541, graph_node_1540, graph_node_1539, graph_node_1538, graph_node_1537, graph_node_1536, graph_node_1535, graph_node_1534, graph_node_1533, graph_node_1532, graph_node_1531, graph_node_1530, graph_node_1529, graph_node_1528, graph_node_1527, graph_node_1526, graph_node_1525, graph_node_1524, graph_node_1523, graph_node_1522, graph_node_1521, graph_node_1520, graph_node_1519, graph_node_1518, graph_node_1517, graph_node_1516, graph_node_1515, graph_node_1514, graph_node_1513, graph_node_1512, graph_node_1511, graph_node_1510, graph_node_1509, graph_node_1508, graph_node_1507, graph_node_1506, graph_node_1505, graph_node_1504, graph_node_1503, graph_node_1502, graph_node_1501, graph_node_1500, graph_node_1499, graph_node_1498, graph_node_1497, graph_node_1496, graph_node_1495, graph_node_1494, graph_node_526, graph_node_516, graph_node_515, graph_node_513, graph_node_506, graph_node_31, graph_node_23, graph_node_14, graph_node_11, graph_node_7, graph_node_4, graph_node_3, graph_node_2]
  norm_num [Erdos513.Theta.oddCosine,ThetaAngularJets.first,ThetaAngularJets.second]
  <;> ring

@[simp] theorem oddCosine_zero (y : ℝ) : Erdos513.Theta.oddCosine 0 y = 1 := rfl
@[simp] theorem first_zero (y : ℝ) : ThetaAngularJets.first 0 y = 0 := rfl
@[simp] theorem first_one (y : ℝ) : ThetaAngularJets.first 1 y = 4 := rfl
@[simp] theorem second_zero (y : ℝ) : ThetaAngularJets.second 0 y = 0 := rfl
@[simp] theorem second_one (y : ℝ) : ThetaAngularJets.second 1 y = 0 := rfl

theorem graph_finite_0_S_re (env : ℕ → ℝ) :
    Annotated.value graph env 754 = (finitePart .S (inputCurvature env) (1)).re := by
  simp only [graph_node_754, graph_node_750, graph_node_749, graph_node_748, graph_node_747, graph_node_746, graph_node_744, graph_node_740, graph_node_739, graph_node_738, graph_node_737, graph_node_736, graph_node_734, graph_node_730, graph_node_729, graph_node_728, graph_node_727, graph_node_726, graph_node_724, graph_node_720, graph_node_719, graph_node_718, graph_node_717, graph_node_716, graph_node_714, graph_node_710, graph_node_709, graph_node_708, graph_node_707, graph_node_706, graph_node_704, graph_node_700, graph_node_699, graph_node_698, graph_node_697, graph_node_696, graph_node_694, graph_node_690, graph_node_689, graph_node_688, graph_node_687, graph_node_686, graph_node_684, graph_node_680, graph_node_679, graph_node_678, graph_node_677, graph_node_676, graph_node_674, graph_node_670, graph_node_669, graph_node_668, graph_node_667, graph_node_666, graph_node_664, graph_node_660, graph_node_659, graph_node_658, graph_node_657, graph_node_656, graph_node_654, graph_node_650, graph_node_649, graph_node_648, graph_node_647, graph_node_646, graph_node_644, graph_node_640, graph_node_639, graph_node_638, graph_node_637, graph_node_636, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_0_0_1, graph_poly_0_0_2, graph_poly_0_0_3, graph_poly_0_0_4, graph_poly_0_0_5, graph_poly_0_0_6, graph_poly_0_0_7, graph_poly_0_0_8, graph_poly_0_0_9, graph_poly_0_0_10, graph_poly_0_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_S_im (env : ℕ → ℝ) :
    Annotated.value graph env 755 = (finitePart .S (inputCurvature env) (1)).im := by
  simp only [graph_node_755, graph_node_753, graph_node_752, graph_node_751, graph_node_746, graph_node_745, graph_node_743, graph_node_742, graph_node_741, graph_node_736, graph_node_735, graph_node_733, graph_node_732, graph_node_731, graph_node_726, graph_node_725, graph_node_723, graph_node_722, graph_node_721, graph_node_716, graph_node_715, graph_node_713, graph_node_712, graph_node_711, graph_node_706, graph_node_705, graph_node_703, graph_node_702, graph_node_701, graph_node_696, graph_node_695, graph_node_693, graph_node_692, graph_node_691, graph_node_686, graph_node_685, graph_node_683, graph_node_682, graph_node_681, graph_node_676, graph_node_675, graph_node_673, graph_node_672, graph_node_671, graph_node_666, graph_node_665, graph_node_663, graph_node_662, graph_node_661, graph_node_656, graph_node_655, graph_node_653, graph_node_652, graph_node_651, graph_node_646, graph_node_645, graph_node_643, graph_node_642, graph_node_641, graph_node_636, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_0_0_1, graph_poly_0_0_2, graph_poly_0_0_3, graph_poly_0_0_4, graph_poly_0_0_5, graph_poly_0_0_6, graph_poly_0_0_7, graph_poly_0_0_8, graph_poly_0_0_9, graph_poly_0_0_10, graph_poly_0_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Sw_re (env : ℕ → ℝ) :
    Annotated.value graph env 879 = (finitePart .Sw (inputCurvature env) (1)).re := by
  simp only [graph_node_879, graph_node_875, graph_node_874, graph_node_873, graph_node_872, graph_node_871, graph_node_870, graph_node_868, graph_node_864, graph_node_863, graph_node_862, graph_node_861, graph_node_860, graph_node_859, graph_node_857, graph_node_853, graph_node_852, graph_node_851, graph_node_850, graph_node_849, graph_node_848, graph_node_846, graph_node_842, graph_node_841, graph_node_840, graph_node_839, graph_node_838, graph_node_837, graph_node_835, graph_node_831, graph_node_830, graph_node_829, graph_node_828, graph_node_827, graph_node_826, graph_node_824, graph_node_820, graph_node_819, graph_node_818, graph_node_817, graph_node_816, graph_node_815, graph_node_813, graph_node_809, graph_node_808, graph_node_807, graph_node_806, graph_node_805, graph_node_804, graph_node_802, graph_node_798, graph_node_797, graph_node_796, graph_node_795, graph_node_794, graph_node_793, graph_node_791, graph_node_787, graph_node_786, graph_node_785, graph_node_784, graph_node_783, graph_node_782, graph_node_780, graph_node_776, graph_node_775, graph_node_774, graph_node_773, graph_node_772, graph_node_770, graph_node_767, graph_node_766, graph_node_764, graph_node_761, graph_node_760, graph_node_646, graph_node_641, graph_node_639, graph_node_638, graph_node_23, graph_power_0_re, graph_power_0_im, graph_power_2_re, graph_power_2_im, graph_power_5_re, graph_power_5_im, graph_power_9_re, graph_power_9_im, graph_power_14_re, graph_power_14_im, graph_power_20_re, graph_power_20_im, graph_power_27_re, graph_power_27_im, graph_power_35_re, graph_power_35_im, graph_power_44_re, graph_power_44_im, graph_power_54_re, graph_power_54_im, graph_power_65_re, graph_power_65_im, graph_poly_0_0_1, graph_poly_0_0_2, graph_poly_0_0_3, graph_poly_0_0_4, graph_poly_0_0_5, graph_poly_0_0_6, graph_poly_0_0_7, graph_poly_0_0_8, graph_poly_0_0_9, graph_poly_0_0_10, graph_poly_0_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Sw_im (env : ℕ → ℝ) :
    Annotated.value graph env 880 = (finitePart .Sw (inputCurvature env) (1)).im := by
  simp only [graph_node_880, graph_node_878, graph_node_877, graph_node_876, graph_node_871, graph_node_870, graph_node_869, graph_node_867, graph_node_866, graph_node_865, graph_node_860, graph_node_859, graph_node_858, graph_node_856, graph_node_855, graph_node_854, graph_node_849, graph_node_848, graph_node_847, graph_node_845, graph_node_844, graph_node_843, graph_node_838, graph_node_837, graph_node_836, graph_node_834, graph_node_833, graph_node_832, graph_node_827, graph_node_826, graph_node_825, graph_node_823, graph_node_822, graph_node_821, graph_node_816, graph_node_815, graph_node_814, graph_node_812, graph_node_811, graph_node_810, graph_node_805, graph_node_804, graph_node_803, graph_node_801, graph_node_800, graph_node_799, graph_node_794, graph_node_793, graph_node_792, graph_node_790, graph_node_789, graph_node_788, graph_node_783, graph_node_782, graph_node_781, graph_node_779, graph_node_778, graph_node_777, graph_node_772, graph_node_771, graph_node_769, graph_node_768, graph_node_765, graph_node_763, graph_node_762, graph_node_646, graph_node_641, graph_node_23, graph_power_0_re, graph_power_0_im, graph_power_2_re, graph_power_2_im, graph_power_5_re, graph_power_5_im, graph_power_9_re, graph_power_9_im, graph_power_14_re, graph_power_14_im, graph_power_20_re, graph_power_20_im, graph_power_27_re, graph_power_27_im, graph_power_35_re, graph_power_35_im, graph_power_44_re, graph_power_44_im, graph_power_54_re, graph_power_54_im, graph_power_65_re, graph_power_65_im, graph_poly_0_0_1, graph_poly_0_0_2, graph_poly_0_0_3, graph_poly_0_0_4, graph_poly_0_0_5, graph_poly_0_0_6, graph_poly_0_0_7, graph_poly_0_0_8, graph_poly_0_0_9, graph_poly_0_0_10, graph_poly_0_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Sy_re (env : ℕ → ℝ) :
    Annotated.value graph env 967 = (finitePart .Sy (inputCurvature env) (1)).re := by
  simp only [graph_node_967, graph_node_964, graph_node_963, graph_node_962, graph_node_960, graph_node_957, graph_node_956, graph_node_955, graph_node_953, graph_node_950, graph_node_949, graph_node_948, graph_node_946, graph_node_943, graph_node_942, graph_node_941, graph_node_939, graph_node_936, graph_node_935, graph_node_934, graph_node_932, graph_node_929, graph_node_928, graph_node_927, graph_node_925, graph_node_922, graph_node_921, graph_node_920, graph_node_918, graph_node_915, graph_node_914, graph_node_913, graph_node_911, graph_node_908, graph_node_907, graph_node_906, graph_node_904, graph_node_901, graph_node_900, graph_node_899, graph_node_897, graph_node_894, graph_node_893, graph_node_892, graph_node_890, graph_node_887, graph_node_886, graph_node_885, graph_node_749, graph_node_748, graph_node_739, graph_node_738, graph_node_729, graph_node_728, graph_node_719, graph_node_718, graph_node_709, graph_node_708, graph_node_699, graph_node_698, graph_node_689, graph_node_688, graph_node_679, graph_node_678, graph_node_669, graph_node_668, graph_node_659, graph_node_658, graph_node_649, graph_node_648, graph_node_639, graph_node_638, graph_node_14, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_0_1_2, graph_poly_0_1_3, graph_poly_0_1_4, graph_poly_0_1_5, graph_poly_0_1_6, graph_poly_0_1_7, graph_poly_0_1_8, graph_poly_0_1_9, graph_poly_0_1_10, graph_poly_0_1_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Sy_im (env : ℕ → ℝ) :
    Annotated.value graph env 968 = (finitePart .Sy (inputCurvature env) (1)).im := by
  simp only [graph_node_968, graph_node_966, graph_node_965, graph_node_962, graph_node_961, graph_node_959, graph_node_958, graph_node_955, graph_node_954, graph_node_952, graph_node_951, graph_node_948, graph_node_947, graph_node_945, graph_node_944, graph_node_941, graph_node_940, graph_node_938, graph_node_937, graph_node_934, graph_node_933, graph_node_931, graph_node_930, graph_node_927, graph_node_926, graph_node_924, graph_node_923, graph_node_920, graph_node_919, graph_node_917, graph_node_916, graph_node_913, graph_node_912, graph_node_910, graph_node_909, graph_node_906, graph_node_905, graph_node_903, graph_node_902, graph_node_899, graph_node_898, graph_node_896, graph_node_895, graph_node_892, graph_node_891, graph_node_889, graph_node_888, graph_node_885, graph_node_751, graph_node_741, graph_node_731, graph_node_721, graph_node_711, graph_node_701, graph_node_691, graph_node_681, graph_node_671, graph_node_661, graph_node_651, graph_node_641, graph_node_14, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_0_1_2, graph_poly_0_1_3, graph_poly_0_1_4, graph_poly_0_1_5, graph_poly_0_1_6, graph_poly_0_1_7, graph_poly_0_1_8, graph_poly_0_1_9, graph_poly_0_1_10, graph_poly_0_1_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Sww_re (env : ℕ → ℝ) :
    Annotated.value graph env 1084 = (finitePart .Sww (inputCurvature env) (1)).re := by
  simp only [graph_node_1084, graph_node_1080, graph_node_1079, graph_node_1078, graph_node_1077, graph_node_1076, graph_node_1075, graph_node_1073, graph_node_1069, graph_node_1068, graph_node_1067, graph_node_1066, graph_node_1065, graph_node_1064, graph_node_1062, graph_node_1058, graph_node_1057, graph_node_1056, graph_node_1055, graph_node_1054, graph_node_1053, graph_node_1051, graph_node_1047, graph_node_1046, graph_node_1045, graph_node_1044, graph_node_1043, graph_node_1042, graph_node_1040, graph_node_1036, graph_node_1035, graph_node_1034, graph_node_1033, graph_node_1032, graph_node_1031, graph_node_1029, graph_node_1025, graph_node_1024, graph_node_1023, graph_node_1022, graph_node_1021, graph_node_1020, graph_node_1018, graph_node_1014, graph_node_1013, graph_node_1012, graph_node_1011, graph_node_1010, graph_node_1009, graph_node_1007, graph_node_1003, graph_node_1002, graph_node_1001, graph_node_1000, graph_node_999, graph_node_998, graph_node_996, graph_node_992, graph_node_991, graph_node_990, graph_node_989, graph_node_988, graph_node_987, graph_node_985, graph_node_982, graph_node_981, graph_node_980, graph_node_978, graph_node_975, graph_node_974, graph_node_973, graph_node_782, graph_node_764, graph_node_761, graph_node_760, graph_node_649, graph_node_648, graph_node_641, graph_node_639, graph_node_638, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_4_re, graph_power_4_im, graph_power_8_re, graph_power_8_im, graph_power_13_re, graph_power_13_im, graph_power_19_re, graph_power_19_im, graph_power_26_re, graph_power_26_im, graph_power_34_re, graph_power_34_im, graph_power_43_re, graph_power_43_im, graph_power_53_re, graph_power_53_im, graph_power_64_re, graph_power_64_im, graph_poly_0_0_1, graph_poly_0_0_2, graph_poly_0_0_3, graph_poly_0_0_4, graph_poly_0_0_5, graph_poly_0_0_6, graph_poly_0_0_7, graph_poly_0_0_8, graph_poly_0_0_9, graph_poly_0_0_10, graph_poly_0_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Sww_im (env : ℕ → ℝ) :
    Annotated.value graph env 1085 = (finitePart .Sww (inputCurvature env) (1)).im := by
  simp only [graph_node_1085, graph_node_1083, graph_node_1082, graph_node_1081, graph_node_1076, graph_node_1075, graph_node_1074, graph_node_1072, graph_node_1071, graph_node_1070, graph_node_1065, graph_node_1064, graph_node_1063, graph_node_1061, graph_node_1060, graph_node_1059, graph_node_1054, graph_node_1053, graph_node_1052, graph_node_1050, graph_node_1049, graph_node_1048, graph_node_1043, graph_node_1042, graph_node_1041, graph_node_1039, graph_node_1038, graph_node_1037, graph_node_1032, graph_node_1031, graph_node_1030, graph_node_1028, graph_node_1027, graph_node_1026, graph_node_1021, graph_node_1020, graph_node_1019, graph_node_1017, graph_node_1016, graph_node_1015, graph_node_1010, graph_node_1009, graph_node_1008, graph_node_1006, graph_node_1005, graph_node_1004, graph_node_999, graph_node_998, graph_node_997, graph_node_995, graph_node_994, graph_node_993, graph_node_988, graph_node_987, graph_node_986, graph_node_984, graph_node_983, graph_node_980, graph_node_979, graph_node_977, graph_node_976, graph_node_973, graph_node_782, graph_node_765, graph_node_763, graph_node_762, graph_node_651, graph_node_641, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_4_re, graph_power_4_im, graph_power_8_re, graph_power_8_im, graph_power_13_re, graph_power_13_im, graph_power_19_re, graph_power_19_im, graph_power_26_re, graph_power_26_im, graph_power_34_re, graph_power_34_im, graph_power_43_re, graph_power_43_im, graph_power_53_re, graph_power_53_im, graph_power_64_re, graph_power_64_im, graph_poly_0_0_1, graph_poly_0_0_2, graph_poly_0_0_3, graph_poly_0_0_4, graph_poly_0_0_5, graph_poly_0_0_6, graph_poly_0_0_7, graph_poly_0_0_8, graph_poly_0_0_9, graph_poly_0_0_10, graph_poly_0_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Swy_re (env : ℕ → ℝ) :
    Annotated.value graph env 1170 = (finitePart .Swy (inputCurvature env) (1)).re := by
  simp only [graph_node_1170, graph_node_1167, graph_node_1166, graph_node_1165, graph_node_1163, graph_node_1160, graph_node_1159, graph_node_1158, graph_node_1156, graph_node_1153, graph_node_1152, graph_node_1151, graph_node_1149, graph_node_1146, graph_node_1145, graph_node_1144, graph_node_1142, graph_node_1139, graph_node_1138, graph_node_1137, graph_node_1135, graph_node_1132, graph_node_1131, graph_node_1130, graph_node_1128, graph_node_1125, graph_node_1124, graph_node_1123, graph_node_1121, graph_node_1118, graph_node_1117, graph_node_1116, graph_node_1114, graph_node_1111, graph_node_1110, graph_node_1109, graph_node_1107, graph_node_1104, graph_node_1103, graph_node_1102, graph_node_1100, graph_node_1097, graph_node_1096, graph_node_1094, graph_node_1091, graph_node_1090, graph_node_892, graph_node_874, graph_node_873, graph_node_870, graph_node_863, graph_node_862, graph_node_859, graph_node_852, graph_node_851, graph_node_848, graph_node_841, graph_node_840, graph_node_837, graph_node_830, graph_node_829, graph_node_826, graph_node_819, graph_node_818, graph_node_815, graph_node_808, graph_node_807, graph_node_804, graph_node_797, graph_node_796, graph_node_793, graph_node_786, graph_node_785, graph_node_782, graph_node_775, graph_node_774, graph_node_639, graph_node_638, graph_node_23, graph_node_14, graph_power_0_re, graph_power_0_im, graph_power_2_re, graph_power_2_im, graph_power_5_re, graph_power_5_im, graph_power_9_re, graph_power_9_im, graph_power_14_re, graph_power_14_im, graph_power_20_re, graph_power_20_im, graph_power_27_re, graph_power_27_im, graph_power_35_re, graph_power_35_im, graph_power_44_re, graph_power_44_im, graph_power_54_re, graph_power_54_im, graph_power_65_re, graph_power_65_im, graph_poly_0_1_2, graph_poly_0_1_3, graph_poly_0_1_4, graph_poly_0_1_5, graph_poly_0_1_6, graph_poly_0_1_7, graph_poly_0_1_8, graph_poly_0_1_9, graph_poly_0_1_10, graph_poly_0_1_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Swy_im (env : ℕ → ℝ) :
    Annotated.value graph env 1171 = (finitePart .Swy (inputCurvature env) (1)).im := by
  simp only [graph_node_1171, graph_node_1169, graph_node_1168, graph_node_1165, graph_node_1164, graph_node_1162, graph_node_1161, graph_node_1158, graph_node_1157, graph_node_1155, graph_node_1154, graph_node_1151, graph_node_1150, graph_node_1148, graph_node_1147, graph_node_1144, graph_node_1143, graph_node_1141, graph_node_1140, graph_node_1137, graph_node_1136, graph_node_1134, graph_node_1133, graph_node_1130, graph_node_1129, graph_node_1127, graph_node_1126, graph_node_1123, graph_node_1122, graph_node_1120, graph_node_1119, graph_node_1116, graph_node_1115, graph_node_1113, graph_node_1112, graph_node_1109, graph_node_1108, graph_node_1106, graph_node_1105, graph_node_1102, graph_node_1101, graph_node_1099, graph_node_1098, graph_node_1095, graph_node_1093, graph_node_1092, graph_node_892, graph_node_876, graph_node_870, graph_node_865, graph_node_859, graph_node_854, graph_node_848, graph_node_843, graph_node_837, graph_node_832, graph_node_826, graph_node_821, graph_node_815, graph_node_810, graph_node_804, graph_node_799, graph_node_793, graph_node_788, graph_node_782, graph_node_777, graph_node_641, graph_node_638, graph_node_23, graph_node_14, graph_power_0_re, graph_power_0_im, graph_power_2_re, graph_power_2_im, graph_power_5_re, graph_power_5_im, graph_power_9_re, graph_power_9_im, graph_power_14_re, graph_power_14_im, graph_power_20_re, graph_power_20_im, graph_power_27_re, graph_power_27_im, graph_power_35_re, graph_power_35_im, graph_power_44_re, graph_power_44_im, graph_power_54_re, graph_power_54_im, graph_power_65_re, graph_power_65_im, graph_poly_0_1_2, graph_poly_0_1_3, graph_poly_0_1_4, graph_poly_0_1_5, graph_poly_0_1_6, graph_poly_0_1_7, graph_poly_0_1_8, graph_poly_0_1_9, graph_poly_0_1_10, graph_poly_0_1_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Syy_re (env : ℕ → ℝ) :
    Annotated.value graph env 1250 = (finitePart .Syy (inputCurvature env) (1)).re := by
  simp only [graph_node_1250, graph_node_1247, graph_node_1246, graph_node_1245, graph_node_1243, graph_node_1240, graph_node_1239, graph_node_1238, graph_node_1236, graph_node_1233, graph_node_1232, graph_node_1231, graph_node_1229, graph_node_1226, graph_node_1225, graph_node_1224, graph_node_1222, graph_node_1219, graph_node_1218, graph_node_1217, graph_node_1215, graph_node_1212, graph_node_1211, graph_node_1210, graph_node_1208, graph_node_1205, graph_node_1204, graph_node_1203, graph_node_1201, graph_node_1198, graph_node_1197, graph_node_1196, graph_node_1194, graph_node_1191, graph_node_1190, graph_node_1189, graph_node_1187, graph_node_1184, graph_node_1183, graph_node_1182, graph_node_1180, graph_node_1177, graph_node_1176, graph_node_890, graph_node_887, graph_node_886, graph_node_885, graph_node_749, graph_node_748, graph_node_739, graph_node_738, graph_node_729, graph_node_728, graph_node_719, graph_node_718, graph_node_709, graph_node_708, graph_node_699, graph_node_698, graph_node_689, graph_node_688, graph_node_679, graph_node_678, graph_node_669, graph_node_668, graph_node_659, graph_node_658, graph_node_649, graph_node_648, graph_node_639, graph_node_638, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_0_2_2, graph_poly_0_2_3, graph_poly_0_2_4, graph_poly_0_2_5, graph_poly_0_2_6, graph_poly_0_2_7, graph_poly_0_2_8, graph_poly_0_2_9, graph_poly_0_2_10, graph_poly_0_2_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_0_Syy_im (env : ℕ → ℝ) :
    Annotated.value graph env 1251 = (finitePart .Syy (inputCurvature env) (1)).im := by
  simp only [graph_node_1251, graph_node_1249, graph_node_1248, graph_node_1245, graph_node_1244, graph_node_1242, graph_node_1241, graph_node_1238, graph_node_1237, graph_node_1235, graph_node_1234, graph_node_1231, graph_node_1230, graph_node_1228, graph_node_1227, graph_node_1224, graph_node_1223, graph_node_1221, graph_node_1220, graph_node_1217, graph_node_1216, graph_node_1214, graph_node_1213, graph_node_1210, graph_node_1209, graph_node_1207, graph_node_1206, graph_node_1203, graph_node_1202, graph_node_1200, graph_node_1199, graph_node_1196, graph_node_1195, graph_node_1193, graph_node_1192, graph_node_1189, graph_node_1188, graph_node_1186, graph_node_1185, graph_node_1182, graph_node_1181, graph_node_1179, graph_node_1178, graph_node_891, graph_node_889, graph_node_888, graph_node_885, graph_node_751, graph_node_741, graph_node_731, graph_node_721, graph_node_711, graph_node_701, graph_node_691, graph_node_681, graph_node_671, graph_node_661, graph_node_651, graph_node_641, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_0_2_2, graph_poly_0_2_3, graph_poly_0_2_4, graph_poly_0_2_5, graph_poly_0_2_6, graph_poly_0_2_7, graph_poly_0_2_8, graph_poly_0_2_9, graph_poly_0_2_10, graph_poly_0_2_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_S_re (env : ℕ → ℝ) :
    Annotated.value graph env 1696 = (finitePart .S (inputCurvature env) (env 2)).re := by
  simp only [graph_node_1696, graph_node_1693, graph_node_1692, graph_node_1691, graph_node_1689, graph_node_1686, graph_node_1685, graph_node_1684, graph_node_1682, graph_node_1679, graph_node_1678, graph_node_1677, graph_node_1675, graph_node_1672, graph_node_1671, graph_node_1670, graph_node_1668, graph_node_1665, graph_node_1664, graph_node_1663, graph_node_1661, graph_node_1658, graph_node_1657, graph_node_1656, graph_node_1654, graph_node_1651, graph_node_1650, graph_node_1649, graph_node_1647, graph_node_1644, graph_node_1643, graph_node_1642, graph_node_1640, graph_node_1637, graph_node_1636, graph_node_1635, graph_node_1633, graph_node_1630, graph_node_1629, graph_node_1628, graph_node_1626, graph_node_1623, graph_node_1622, graph_node_1621, graph_node_749, graph_node_748, graph_node_739, graph_node_738, graph_node_729, graph_node_728, graph_node_719, graph_node_718, graph_node_709, graph_node_708, graph_node_699, graph_node_698, graph_node_689, graph_node_688, graph_node_679, graph_node_678, graph_node_669, graph_node_668, graph_node_659, graph_node_658, graph_node_649, graph_node_648, graph_node_644, graph_node_640, graph_node_639, graph_node_638, graph_node_637, graph_node_636, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_1_0_1, graph_poly_1_0_2, graph_poly_1_0_3, graph_poly_1_0_4, graph_poly_1_0_5, graph_poly_1_0_6, graph_poly_1_0_7, graph_poly_1_0_8, graph_poly_1_0_9, graph_poly_1_0_10, graph_poly_1_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_S_im (env : ℕ → ℝ) :
    Annotated.value graph env 1697 = (finitePart .S (inputCurvature env) (env 2)).im := by
  simp only [graph_node_1697, graph_node_1695, graph_node_1694, graph_node_1691, graph_node_1690, graph_node_1688, graph_node_1687, graph_node_1684, graph_node_1683, graph_node_1681, graph_node_1680, graph_node_1677, graph_node_1676, graph_node_1674, graph_node_1673, graph_node_1670, graph_node_1669, graph_node_1667, graph_node_1666, graph_node_1663, graph_node_1662, graph_node_1660, graph_node_1659, graph_node_1656, graph_node_1655, graph_node_1653, graph_node_1652, graph_node_1649, graph_node_1648, graph_node_1646, graph_node_1645, graph_node_1642, graph_node_1641, graph_node_1639, graph_node_1638, graph_node_1635, graph_node_1634, graph_node_1632, graph_node_1631, graph_node_1628, graph_node_1627, graph_node_1625, graph_node_1624, graph_node_1621, graph_node_751, graph_node_741, graph_node_731, graph_node_721, graph_node_711, graph_node_701, graph_node_691, graph_node_681, graph_node_671, graph_node_661, graph_node_651, graph_node_645, graph_node_643, graph_node_642, graph_node_641, graph_node_636, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_1_0_1, graph_poly_1_0_2, graph_poly_1_0_3, graph_poly_1_0_4, graph_poly_1_0_5, graph_poly_1_0_6, graph_poly_1_0_7, graph_poly_1_0_8, graph_poly_1_0_9, graph_poly_1_0_10, graph_poly_1_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Sw_re (env : ℕ → ℝ) :
    Annotated.value graph env 1776 = (finitePart .Sw (inputCurvature env) (env 2)).re := by
  simp only [graph_node_1776, graph_node_1773, graph_node_1772, graph_node_1771, graph_node_1769, graph_node_1766, graph_node_1765, graph_node_1764, graph_node_1762, graph_node_1759, graph_node_1758, graph_node_1757, graph_node_1755, graph_node_1752, graph_node_1751, graph_node_1750, graph_node_1748, graph_node_1745, graph_node_1744, graph_node_1743, graph_node_1741, graph_node_1738, graph_node_1737, graph_node_1736, graph_node_1734, graph_node_1731, graph_node_1730, graph_node_1729, graph_node_1727, graph_node_1724, graph_node_1723, graph_node_1722, graph_node_1720, graph_node_1717, graph_node_1716, graph_node_1715, graph_node_1713, graph_node_1710, graph_node_1709, graph_node_1708, graph_node_1706, graph_node_1703, graph_node_1702, graph_node_1621, graph_node_874, graph_node_873, graph_node_870, graph_node_863, graph_node_862, graph_node_859, graph_node_852, graph_node_851, graph_node_848, graph_node_841, graph_node_840, graph_node_837, graph_node_830, graph_node_829, graph_node_826, graph_node_819, graph_node_818, graph_node_815, graph_node_808, graph_node_807, graph_node_804, graph_node_797, graph_node_796, graph_node_793, graph_node_786, graph_node_785, graph_node_782, graph_node_775, graph_node_774, graph_node_764, graph_node_761, graph_node_760, graph_node_641, graph_node_639, graph_node_638, graph_node_23, graph_power_0_re, graph_power_0_im, graph_power_2_re, graph_power_2_im, graph_power_5_re, graph_power_5_im, graph_power_9_re, graph_power_9_im, graph_power_14_re, graph_power_14_im, graph_power_20_re, graph_power_20_im, graph_power_27_re, graph_power_27_im, graph_power_35_re, graph_power_35_im, graph_power_44_re, graph_power_44_im, graph_power_54_re, graph_power_54_im, graph_power_65_re, graph_power_65_im, graph_poly_1_0_1, graph_poly_1_0_2, graph_poly_1_0_3, graph_poly_1_0_4, graph_poly_1_0_5, graph_poly_1_0_6, graph_poly_1_0_7, graph_poly_1_0_8, graph_poly_1_0_9, graph_poly_1_0_10, graph_poly_1_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Sw_im (env : ℕ → ℝ) :
    Annotated.value graph env 1777 = (finitePart .Sw (inputCurvature env) (env 2)).im := by
  simp only [graph_node_1777, graph_node_1775, graph_node_1774, graph_node_1771, graph_node_1770, graph_node_1768, graph_node_1767, graph_node_1764, graph_node_1763, graph_node_1761, graph_node_1760, graph_node_1757, graph_node_1756, graph_node_1754, graph_node_1753, graph_node_1750, graph_node_1749, graph_node_1747, graph_node_1746, graph_node_1743, graph_node_1742, graph_node_1740, graph_node_1739, graph_node_1736, graph_node_1735, graph_node_1733, graph_node_1732, graph_node_1729, graph_node_1728, graph_node_1726, graph_node_1725, graph_node_1722, graph_node_1721, graph_node_1719, graph_node_1718, graph_node_1715, graph_node_1714, graph_node_1712, graph_node_1711, graph_node_1708, graph_node_1707, graph_node_1705, graph_node_1704, graph_node_1621, graph_node_876, graph_node_870, graph_node_865, graph_node_859, graph_node_854, graph_node_848, graph_node_843, graph_node_837, graph_node_832, graph_node_826, graph_node_821, graph_node_815, graph_node_810, graph_node_804, graph_node_799, graph_node_793, graph_node_788, graph_node_782, graph_node_777, graph_node_765, graph_node_763, graph_node_762, graph_node_641, graph_node_23, graph_power_0_re, graph_power_0_im, graph_power_2_re, graph_power_2_im, graph_power_5_re, graph_power_5_im, graph_power_9_re, graph_power_9_im, graph_power_14_re, graph_power_14_im, graph_power_20_re, graph_power_20_im, graph_power_27_re, graph_power_27_im, graph_power_35_re, graph_power_35_im, graph_power_44_re, graph_power_44_im, graph_power_54_re, graph_power_54_im, graph_power_65_re, graph_power_65_im, graph_poly_1_0_1, graph_poly_1_0_2, graph_poly_1_0_3, graph_poly_1_0_4, graph_poly_1_0_5, graph_poly_1_0_6, graph_poly_1_0_7, graph_poly_1_0_8, graph_poly_1_0_9, graph_poly_1_0_10, graph_poly_1_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Sy_re (env : ℕ → ℝ) :
    Annotated.value graph env 1850 = (finitePart .Sy (inputCurvature env) (env 2)).re := by
  simp only [graph_node_1850, graph_node_1847, graph_node_1846, graph_node_1845, graph_node_1843, graph_node_1840, graph_node_1839, graph_node_1838, graph_node_1836, graph_node_1833, graph_node_1832, graph_node_1831, graph_node_1829, graph_node_1826, graph_node_1825, graph_node_1824, graph_node_1822, graph_node_1819, graph_node_1818, graph_node_1817, graph_node_1815, graph_node_1812, graph_node_1811, graph_node_1810, graph_node_1808, graph_node_1805, graph_node_1804, graph_node_1803, graph_node_1801, graph_node_1798, graph_node_1797, graph_node_1796, graph_node_1794, graph_node_1791, graph_node_1790, graph_node_1789, graph_node_1787, graph_node_1784, graph_node_1783, graph_node_1782, graph_node_897, graph_node_894, graph_node_893, graph_node_892, graph_node_890, graph_node_887, graph_node_886, graph_node_885, graph_node_749, graph_node_748, graph_node_739, graph_node_738, graph_node_729, graph_node_728, graph_node_719, graph_node_718, graph_node_709, graph_node_708, graph_node_699, graph_node_698, graph_node_689, graph_node_688, graph_node_679, graph_node_678, graph_node_669, graph_node_668, graph_node_659, graph_node_658, graph_node_649, graph_node_648, graph_node_639, graph_node_638, graph_node_14, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_1_1_2, graph_poly_1_1_3, graph_poly_1_1_4, graph_poly_1_1_5, graph_poly_1_1_6, graph_poly_1_1_7, graph_poly_1_1_8, graph_poly_1_1_9, graph_poly_1_1_10, graph_poly_1_1_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Sy_im (env : ℕ → ℝ) :
    Annotated.value graph env 1851 = (finitePart .Sy (inputCurvature env) (env 2)).im := by
  simp only [graph_node_1851, graph_node_1849, graph_node_1848, graph_node_1845, graph_node_1844, graph_node_1842, graph_node_1841, graph_node_1838, graph_node_1837, graph_node_1835, graph_node_1834, graph_node_1831, graph_node_1830, graph_node_1828, graph_node_1827, graph_node_1824, graph_node_1823, graph_node_1821, graph_node_1820, graph_node_1817, graph_node_1816, graph_node_1814, graph_node_1813, graph_node_1810, graph_node_1809, graph_node_1807, graph_node_1806, graph_node_1803, graph_node_1802, graph_node_1800, graph_node_1799, graph_node_1796, graph_node_1795, graph_node_1793, graph_node_1792, graph_node_1789, graph_node_1788, graph_node_1786, graph_node_1785, graph_node_1782, graph_node_898, graph_node_896, graph_node_895, graph_node_892, graph_node_891, graph_node_889, graph_node_888, graph_node_885, graph_node_751, graph_node_741, graph_node_731, graph_node_721, graph_node_711, graph_node_701, graph_node_691, graph_node_681, graph_node_671, graph_node_661, graph_node_651, graph_node_641, graph_node_14, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_1_1_2, graph_poly_1_1_3, graph_poly_1_1_4, graph_poly_1_1_5, graph_poly_1_1_6, graph_poly_1_1_7, graph_poly_1_1_8, graph_poly_1_1_9, graph_poly_1_1_10, graph_poly_1_1_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Sww_re (env : ℕ → ℝ) :
    Annotated.value graph env 1931 = (finitePart .Sww (inputCurvature env) (env 2)).re := by
  simp only [graph_node_1931, graph_node_1928, graph_node_1927, graph_node_1926, graph_node_1924, graph_node_1921, graph_node_1920, graph_node_1919, graph_node_1917, graph_node_1914, graph_node_1913, graph_node_1912, graph_node_1910, graph_node_1907, graph_node_1906, graph_node_1905, graph_node_1903, graph_node_1900, graph_node_1899, graph_node_1898, graph_node_1896, graph_node_1893, graph_node_1892, graph_node_1891, graph_node_1889, graph_node_1886, graph_node_1885, graph_node_1884, graph_node_1882, graph_node_1879, graph_node_1878, graph_node_1877, graph_node_1875, graph_node_1872, graph_node_1871, graph_node_1870, graph_node_1868, graph_node_1865, graph_node_1864, graph_node_1863, graph_node_1861, graph_node_1858, graph_node_1857, graph_node_1856, graph_node_1079, graph_node_1078, graph_node_1075, graph_node_1068, graph_node_1067, graph_node_1064, graph_node_1057, graph_node_1056, graph_node_1053, graph_node_1046, graph_node_1045, graph_node_1042, graph_node_1035, graph_node_1034, graph_node_1031, graph_node_1024, graph_node_1023, graph_node_1020, graph_node_1013, graph_node_1012, graph_node_1009, graph_node_1002, graph_node_1001, graph_node_998, graph_node_991, graph_node_990, graph_node_987, graph_node_782, graph_node_764, graph_node_761, graph_node_760, graph_node_649, graph_node_648, graph_node_641, graph_node_639, graph_node_638, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_4_re, graph_power_4_im, graph_power_8_re, graph_power_8_im, graph_power_13_re, graph_power_13_im, graph_power_19_re, graph_power_19_im, graph_power_26_re, graph_power_26_im, graph_power_34_re, graph_power_34_im, graph_power_43_re, graph_power_43_im, graph_power_53_re, graph_power_53_im, graph_power_64_re, graph_power_64_im, graph_poly_1_0_1, graph_poly_1_0_2, graph_poly_1_0_3, graph_poly_1_0_4, graph_poly_1_0_5, graph_poly_1_0_6, graph_poly_1_0_7, graph_poly_1_0_8, graph_poly_1_0_9, graph_poly_1_0_10, graph_poly_1_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Sww_im (env : ℕ → ℝ) :
    Annotated.value graph env 1932 = (finitePart .Sww (inputCurvature env) (env 2)).im := by
  simp only [graph_node_1932, graph_node_1930, graph_node_1929, graph_node_1926, graph_node_1925, graph_node_1923, graph_node_1922, graph_node_1919, graph_node_1918, graph_node_1916, graph_node_1915, graph_node_1912, graph_node_1911, graph_node_1909, graph_node_1908, graph_node_1905, graph_node_1904, graph_node_1902, graph_node_1901, graph_node_1898, graph_node_1897, graph_node_1895, graph_node_1894, graph_node_1891, graph_node_1890, graph_node_1888, graph_node_1887, graph_node_1884, graph_node_1883, graph_node_1881, graph_node_1880, graph_node_1877, graph_node_1876, graph_node_1874, graph_node_1873, graph_node_1870, graph_node_1869, graph_node_1867, graph_node_1866, graph_node_1863, graph_node_1862, graph_node_1860, graph_node_1859, graph_node_1856, graph_node_1081, graph_node_1075, graph_node_1070, graph_node_1064, graph_node_1059, graph_node_1053, graph_node_1048, graph_node_1042, graph_node_1037, graph_node_1031, graph_node_1026, graph_node_1020, graph_node_1015, graph_node_1009, graph_node_1004, graph_node_998, graph_node_993, graph_node_987, graph_node_782, graph_node_765, graph_node_763, graph_node_762, graph_node_651, graph_node_641, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_4_re, graph_power_4_im, graph_power_8_re, graph_power_8_im, graph_power_13_re, graph_power_13_im, graph_power_19_re, graph_power_19_im, graph_power_26_re, graph_power_26_im, graph_power_34_re, graph_power_34_im, graph_power_43_re, graph_power_43_im, graph_power_53_re, graph_power_53_im, graph_power_64_re, graph_power_64_im, graph_poly_1_0_1, graph_poly_1_0_2, graph_poly_1_0_3, graph_poly_1_0_4, graph_poly_1_0_5, graph_poly_1_0_6, graph_poly_1_0_7, graph_poly_1_0_8, graph_poly_1_0_9, graph_poly_1_0_10, graph_poly_1_0_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Swy_re (env : ℕ → ℝ) :
    Annotated.value graph env 2005 = (finitePart .Swy (inputCurvature env) (env 2)).re := by
  simp only [graph_node_2005, graph_node_2002, graph_node_2001, graph_node_2000, graph_node_1998, graph_node_1995, graph_node_1994, graph_node_1993, graph_node_1991, graph_node_1988, graph_node_1987, graph_node_1986, graph_node_1984, graph_node_1981, graph_node_1980, graph_node_1979, graph_node_1977, graph_node_1974, graph_node_1973, graph_node_1972, graph_node_1970, graph_node_1967, graph_node_1966, graph_node_1965, graph_node_1963, graph_node_1960, graph_node_1959, graph_node_1958, graph_node_1956, graph_node_1953, graph_node_1952, graph_node_1951, graph_node_1949, graph_node_1946, graph_node_1945, graph_node_1944, graph_node_1942, graph_node_1939, graph_node_1938, graph_node_1937, graph_node_1100, graph_node_1097, graph_node_1096, graph_node_1094, graph_node_1091, graph_node_1090, graph_node_892, graph_node_874, graph_node_873, graph_node_870, graph_node_863, graph_node_862, graph_node_859, graph_node_852, graph_node_851, graph_node_848, graph_node_841, graph_node_840, graph_node_837, graph_node_830, graph_node_829, graph_node_826, graph_node_819, graph_node_818, graph_node_815, graph_node_808, graph_node_807, graph_node_804, graph_node_797, graph_node_796, graph_node_793, graph_node_786, graph_node_785, graph_node_782, graph_node_775, graph_node_774, graph_node_639, graph_node_638, graph_node_23, graph_node_14, graph_power_0_re, graph_power_0_im, graph_power_2_re, graph_power_2_im, graph_power_5_re, graph_power_5_im, graph_power_9_re, graph_power_9_im, graph_power_14_re, graph_power_14_im, graph_power_20_re, graph_power_20_im, graph_power_27_re, graph_power_27_im, graph_power_35_re, graph_power_35_im, graph_power_44_re, graph_power_44_im, graph_power_54_re, graph_power_54_im, graph_power_65_re, graph_power_65_im, graph_poly_1_1_2, graph_poly_1_1_3, graph_poly_1_1_4, graph_poly_1_1_5, graph_poly_1_1_6, graph_poly_1_1_7, graph_poly_1_1_8, graph_poly_1_1_9, graph_poly_1_1_10, graph_poly_1_1_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Swy_im (env : ℕ → ℝ) :
    Annotated.value graph env 2006 = (finitePart .Swy (inputCurvature env) (env 2)).im := by
  simp only [graph_node_2006, graph_node_2004, graph_node_2003, graph_node_2000, graph_node_1999, graph_node_1997, graph_node_1996, graph_node_1993, graph_node_1992, graph_node_1990, graph_node_1989, graph_node_1986, graph_node_1985, graph_node_1983, graph_node_1982, graph_node_1979, graph_node_1978, graph_node_1976, graph_node_1975, graph_node_1972, graph_node_1971, graph_node_1969, graph_node_1968, graph_node_1965, graph_node_1964, graph_node_1962, graph_node_1961, graph_node_1958, graph_node_1957, graph_node_1955, graph_node_1954, graph_node_1951, graph_node_1950, graph_node_1948, graph_node_1947, graph_node_1944, graph_node_1943, graph_node_1941, graph_node_1940, graph_node_1937, graph_node_1101, graph_node_1099, graph_node_1098, graph_node_1095, graph_node_1093, graph_node_1092, graph_node_892, graph_node_876, graph_node_870, graph_node_865, graph_node_859, graph_node_854, graph_node_848, graph_node_843, graph_node_837, graph_node_832, graph_node_826, graph_node_821, graph_node_815, graph_node_810, graph_node_804, graph_node_799, graph_node_793, graph_node_788, graph_node_782, graph_node_777, graph_node_641, graph_node_638, graph_node_23, graph_node_14, graph_power_0_re, graph_power_0_im, graph_power_2_re, graph_power_2_im, graph_power_5_re, graph_power_5_im, graph_power_9_re, graph_power_9_im, graph_power_14_re, graph_power_14_im, graph_power_20_re, graph_power_20_im, graph_power_27_re, graph_power_27_im, graph_power_35_re, graph_power_35_im, graph_power_44_re, graph_power_44_im, graph_power_54_re, graph_power_54_im, graph_power_65_re, graph_power_65_im, graph_poly_1_1_2, graph_poly_1_1_3, graph_poly_1_1_4, graph_poly_1_1_5, graph_poly_1_1_6, graph_poly_1_1_7, graph_poly_1_1_8, graph_poly_1_1_9, graph_poly_1_1_10, graph_poly_1_1_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Syy_re (env : ℕ → ℝ) :
    Annotated.value graph env 2079 = (finitePart .Syy (inputCurvature env) (env 2)).re := by
  simp only [graph_node_2079, graph_node_2076, graph_node_2075, graph_node_2074, graph_node_2072, graph_node_2069, graph_node_2068, graph_node_2067, graph_node_2065, graph_node_2062, graph_node_2061, graph_node_2060, graph_node_2058, graph_node_2055, graph_node_2054, graph_node_2053, graph_node_2051, graph_node_2048, graph_node_2047, graph_node_2046, graph_node_2044, graph_node_2041, graph_node_2040, graph_node_2039, graph_node_2037, graph_node_2034, graph_node_2033, graph_node_2032, graph_node_2030, graph_node_2027, graph_node_2026, graph_node_2025, graph_node_2023, graph_node_2020, graph_node_2019, graph_node_2018, graph_node_2016, graph_node_2013, graph_node_2012, graph_node_2011, graph_node_1180, graph_node_1177, graph_node_1176, graph_node_890, graph_node_887, graph_node_886, graph_node_885, graph_node_749, graph_node_748, graph_node_739, graph_node_738, graph_node_729, graph_node_728, graph_node_719, graph_node_718, graph_node_709, graph_node_708, graph_node_699, graph_node_698, graph_node_689, graph_node_688, graph_node_679, graph_node_678, graph_node_669, graph_node_668, graph_node_659, graph_node_658, graph_node_649, graph_node_648, graph_node_639, graph_node_638, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_1_2_2, graph_poly_1_2_3, graph_poly_1_2_4, graph_poly_1_2_5, graph_poly_1_2_6, graph_poly_1_2_7, graph_poly_1_2_8, graph_poly_1_2_9, graph_poly_1_2_10, graph_poly_1_2_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem graph_finite_1_Syy_im (env : ℕ → ℝ) :
    Annotated.value graph env 2080 = (finitePart .Syy (inputCurvature env) (env 2)).im := by
  simp only [graph_node_2080, graph_node_2078, graph_node_2077, graph_node_2074, graph_node_2073, graph_node_2071, graph_node_2070, graph_node_2067, graph_node_2066, graph_node_2064, graph_node_2063, graph_node_2060, graph_node_2059, graph_node_2057, graph_node_2056, graph_node_2053, graph_node_2052, graph_node_2050, graph_node_2049, graph_node_2046, graph_node_2045, graph_node_2043, graph_node_2042, graph_node_2039, graph_node_2038, graph_node_2036, graph_node_2035, graph_node_2032, graph_node_2031, graph_node_2029, graph_node_2028, graph_node_2025, graph_node_2024, graph_node_2022, graph_node_2021, graph_node_2018, graph_node_2017, graph_node_2015, graph_node_2014, graph_node_2011, graph_node_1181, graph_node_1179, graph_node_1178, graph_node_891, graph_node_889, graph_node_888, graph_node_885, graph_node_751, graph_node_741, graph_node_731, graph_node_721, graph_node_711, graph_node_701, graph_node_691, graph_node_681, graph_node_671, graph_node_661, graph_node_651, graph_node_641, graph_power_0_re, graph_power_0_im, graph_power_1_re, graph_power_1_im, graph_power_3_re, graph_power_3_im, graph_power_6_re, graph_power_6_im, graph_power_10_re, graph_power_10_im, graph_power_15_re, graph_power_15_im, graph_power_21_re, graph_power_21_im, graph_power_28_re, graph_power_28_im, graph_power_36_re, graph_power_36_im, graph_power_45_re, graph_power_45_im, graph_power_55_re, graph_power_55_im, graph_power_66_re, graph_power_66_im, graph_poly_1_2_2, graph_poly_1_2_3, graph_poly_1_2_4, graph_poly_1_2_5, graph_poly_1_2_6, graph_poly_1_2_7, graph_poly_1_2_8, graph_poly_1_2_9, graph_poly_1_2_10, graph_poly_1_2_11]
  norm_num [finitePart,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Finset.sum_range_succ,Erdos513.Theta.triangular,Nat.choose,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

def kindIndex : Kind → ℕ
  | .S => 0 | .Sw => 1 | .Sy => 2 | .Sww => 3 | .Swy => 4 | .Syy => 5

noncomputable def finiteInputTerm (interior : Bool) (kind : Kind) (env : ℕ → ℝ) : ℂ :=
  finitePart kind (inputCurvature env) (if interior then env 2 else 1)+
    ⟨env (3+(if interior then 12 else 0)+2*kindIndex kind),
      env (4+(if interior then 12 else 0)+2*kindIndex kind)⟩

noncomputable def finiteInputJet (interior : Bool) (env : ℕ → ℝ) : RawJet where
  S := finiteInputTerm interior .S env
  Sw := finiteInputTerm interior .Sw env
  Sy := finiteInputTerm interior .Sy env
  Sww := finiteInputTerm interior .Sww env
  Swy := finiteInputTerm interior .Swy env
  Syy := finiteInputTerm interior .Syy env

theorem graph_raw_0_S_re (env : ℕ → ℝ) :
    Annotated.value graph env 757 = ((finiteInputJet false env).S).re := by
  simp only [graph_node_757, graph_node_756, graph_finite_0_S_re]
  rfl

theorem graph_raw_0_S_im (env : ℕ → ℝ) :
    Annotated.value graph env 759 = ((finiteInputJet false env).S).im := by
  simp only [graph_node_759, graph_node_758, graph_finite_0_S_im]
  rfl

theorem graph_raw_0_Sw_re (env : ℕ → ℝ) :
    Annotated.value graph env 882 = ((finiteInputJet false env).Sw).re := by
  simp only [graph_node_882, graph_node_881, graph_finite_0_Sw_re]
  rfl

theorem graph_raw_0_Sw_im (env : ℕ → ℝ) :
    Annotated.value graph env 884 = ((finiteInputJet false env).Sw).im := by
  simp only [graph_node_884, graph_node_883, graph_finite_0_Sw_im]
  rfl

theorem graph_raw_0_Sy_re (env : ℕ → ℝ) :
    Annotated.value graph env 970 = ((finiteInputJet false env).Sy).re := by
  simp only [graph_node_970, graph_node_969, graph_finite_0_Sy_re]
  rfl

theorem graph_raw_0_Sy_im (env : ℕ → ℝ) :
    Annotated.value graph env 972 = ((finiteInputJet false env).Sy).im := by
  simp only [graph_node_972, graph_node_971, graph_finite_0_Sy_im]
  rfl

theorem graph_raw_0_Sww_re (env : ℕ → ℝ) :
    Annotated.value graph env 1087 = ((finiteInputJet false env).Sww).re := by
  simp only [graph_node_1087, graph_node_1086, graph_finite_0_Sww_re]
  rfl

theorem graph_raw_0_Sww_im (env : ℕ → ℝ) :
    Annotated.value graph env 1089 = ((finiteInputJet false env).Sww).im := by
  simp only [graph_node_1089, graph_node_1088, graph_finite_0_Sww_im]
  rfl

theorem graph_raw_0_Swy_re (env : ℕ → ℝ) :
    Annotated.value graph env 1173 = ((finiteInputJet false env).Swy).re := by
  simp only [graph_node_1173, graph_node_1172, graph_finite_0_Swy_re]
  rfl

theorem graph_raw_0_Swy_im (env : ℕ → ℝ) :
    Annotated.value graph env 1175 = ((finiteInputJet false env).Swy).im := by
  simp only [graph_node_1175, graph_node_1174, graph_finite_0_Swy_im]
  rfl

theorem graph_raw_0_Syy_re (env : ℕ → ℝ) :
    Annotated.value graph env 1253 = ((finiteInputJet false env).Syy).re := by
  simp only [graph_node_1253, graph_node_1252, graph_finite_0_Syy_re]
  rfl

theorem graph_raw_0_Syy_im (env : ℕ → ℝ) :
    Annotated.value graph env 1255 = ((finiteInputJet false env).Syy).im := by
  simp only [graph_node_1255, graph_node_1254, graph_finite_0_Syy_im]
  rfl

theorem graph_raw_1_S_re (env : ℕ → ℝ) :
    Annotated.value graph env 1699 = ((finiteInputJet true env).S).re := by
  simp only [graph_node_1699, graph_node_1698, graph_finite_1_S_re]
  rfl

theorem graph_raw_1_S_im (env : ℕ → ℝ) :
    Annotated.value graph env 1701 = ((finiteInputJet true env).S).im := by
  simp only [graph_node_1701, graph_node_1700, graph_finite_1_S_im]
  rfl

theorem graph_raw_1_Sw_re (env : ℕ → ℝ) :
    Annotated.value graph env 1779 = ((finiteInputJet true env).Sw).re := by
  simp only [graph_node_1779, graph_node_1778, graph_finite_1_Sw_re]
  rfl

theorem graph_raw_1_Sw_im (env : ℕ → ℝ) :
    Annotated.value graph env 1781 = ((finiteInputJet true env).Sw).im := by
  simp only [graph_node_1781, graph_node_1780, graph_finite_1_Sw_im]
  rfl

theorem graph_raw_1_Sy_re (env : ℕ → ℝ) :
    Annotated.value graph env 1853 = ((finiteInputJet true env).Sy).re := by
  simp only [graph_node_1853, graph_node_1852, graph_finite_1_Sy_re]
  rfl

theorem graph_raw_1_Sy_im (env : ℕ → ℝ) :
    Annotated.value graph env 1855 = ((finiteInputJet true env).Sy).im := by
  simp only [graph_node_1855, graph_node_1854, graph_finite_1_Sy_im]
  rfl

theorem graph_raw_1_Sww_re (env : ℕ → ℝ) :
    Annotated.value graph env 1934 = ((finiteInputJet true env).Sww).re := by
  simp only [graph_node_1934, graph_node_1933, graph_finite_1_Sww_re]
  rfl

theorem graph_raw_1_Sww_im (env : ℕ → ℝ) :
    Annotated.value graph env 1936 = ((finiteInputJet true env).Sww).im := by
  simp only [graph_node_1936, graph_node_1935, graph_finite_1_Sww_im]
  rfl

theorem graph_raw_1_Swy_re (env : ℕ → ℝ) :
    Annotated.value graph env 2008 = ((finiteInputJet true env).Swy).re := by
  simp only [graph_node_2008, graph_node_2007, graph_finite_1_Swy_re]
  rfl

theorem graph_raw_1_Swy_im (env : ℕ → ℝ) :
    Annotated.value graph env 2010 = ((finiteInputJet true env).Swy).im := by
  simp only [graph_node_2010, graph_node_2009, graph_finite_1_Swy_im]
  rfl

theorem graph_raw_1_Syy_re (env : ℕ → ℝ) :
    Annotated.value graph env 2082 = ((finiteInputJet true env).Syy).re := by
  simp only [graph_node_2082, graph_node_2081, graph_finite_1_Syy_re]
  rfl

theorem graph_raw_1_Syy_im (env : ℕ → ℝ) :
    Annotated.value graph env 2084 = ((finiteInputJet true env).Syy).im := by
  simp only [graph_node_2084, graph_node_2083, graph_finite_1_Syy_im]
  rfl

noncomputable def finiteRealJet (interior : Bool) (env : ℕ → ℝ) : RealJet :=
  realJet (env 0) (env 1) (if interior then env 2 else 1) (finiteInputJet interior env)

theorem graph_partial_0_R (env : ℕ → ℝ) :
    Annotated.value graph env 1369 = (finiteRealJet false env).R := by
  simp only [graph_node_1369, graph_node_1368, graph_node_1367, graph_node_1366, graph_node_504, graph_node_14, graph_node_3, graph_raw_0_S_re, graph_raw_0_S_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_0_Rq (env : ℕ → ℝ) :
    Annotated.value graph env 1379 = (finiteRealJet false env).Rq := by
  simp only [graph_node_1379, graph_node_1375, graph_node_1374, graph_node_1373, graph_node_1372, graph_node_1371, graph_node_1370, graph_node_1262, graph_node_1261, graph_node_1260, graph_node_1259, graph_node_1258, graph_node_1257, graph_node_1256, graph_node_515, graph_node_3, graph_arc_re, graph_arc_im, graph_raw_0_S_re, graph_raw_0_S_im, graph_raw_0_Sw_re, graph_raw_0_Sw_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_0_Rt (env : ℕ → ℝ) :
    Annotated.value graph env 1387 = (finiteRealJet false env).Rt := by
  simp only [graph_node_1387, graph_node_1383, graph_node_1382, graph_node_1381, graph_node_1380, graph_node_1371, graph_node_1370, graph_node_1276, graph_node_1275, graph_node_1274, graph_node_1273, graph_node_1272, graph_node_1271, graph_node_1270, graph_node_1269, graph_node_1268, graph_node_1267, graph_node_1266, graph_node_1265, graph_node_1264, graph_node_1263, graph_node_515, graph_node_4, graph_node_3, graph_node_0, graph_arcFirst_re, graph_arcFirst_im, graph_raw_0_S_re, graph_raw_0_S_im, graph_raw_0_Sw_re, graph_raw_0_Sw_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_0_Ry (env : ℕ → ℝ) :
    Annotated.value graph env 1397 = (finiteRealJet false env).Ry := by
  simp only [graph_node_1397, graph_node_1396, graph_node_1392, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1388, graph_node_1371, graph_node_1370, graph_node_1368, graph_node_1367, graph_node_1366, graph_node_515, graph_node_14, graph_node_3, graph_raw_0_S_re, graph_raw_0_S_im, graph_raw_0_Sy_re, graph_raw_0_Sy_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_0_Rqq (env : ℕ → ℝ) :
    Annotated.value graph env 1409 = (finiteRealJet false env).Rqq := by
  simp only [graph_node_1409, graph_node_1408, graph_node_1407, graph_node_1406, graph_node_1405, graph_node_1401, graph_node_1400, graph_node_1399, graph_node_1398, graph_node_1371, graph_node_1370, graph_node_1290, graph_node_1289, graph_node_1288, graph_node_1287, graph_node_1286, graph_node_1285, graph_node_1284, graph_node_1283, graph_node_1282, graph_node_1281, graph_node_1280, graph_node_1279, graph_node_1278, graph_node_1277, graph_node_1262, graph_node_1261, graph_node_1260, graph_node_1259, graph_node_1258, graph_node_1257, graph_node_1256, graph_node_515, graph_node_3, graph_arc_re, graph_arc_im, graph_raw_0_S_re, graph_raw_0_S_im, graph_raw_0_Sw_re, graph_raw_0_Sw_im, graph_raw_0_Sww_re, graph_raw_0_Sww_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_0_Rqt (env : ℕ → ℝ) :
    Annotated.value graph env 1427 = (finiteRealJet false env).Rqt := by
  simp only [graph_node_1427, graph_node_1425, graph_node_1421, graph_node_1420, graph_node_1419, graph_node_1418, graph_node_1417, graph_node_1413, graph_node_1412, graph_node_1411, graph_node_1410, graph_node_1371, graph_node_1370, graph_node_1306, graph_node_1305, graph_node_1304, graph_node_1303, graph_node_1302, graph_node_1301, graph_node_1300, graph_node_1299, graph_node_1298, graph_node_1297, graph_node_1296, graph_node_1295, graph_node_1294, graph_node_1293, graph_node_1292, graph_node_1291, graph_node_1283, graph_node_1282, graph_node_1281, graph_node_1280, graph_node_1279, graph_node_1278, graph_node_1277, graph_node_1276, graph_node_1275, graph_node_1274, graph_node_1273, graph_node_1272, graph_node_1271, graph_node_1270, graph_node_1269, graph_node_1268, graph_node_1267, graph_node_1266, graph_node_1265, graph_node_1264, graph_node_1263, graph_node_1262, graph_node_1261, graph_node_1260, graph_node_1259, graph_node_1258, graph_node_1257, graph_node_1256, graph_node_515, graph_node_4, graph_node_3, graph_node_0, graph_arc_re, graph_arc_im, graph_arcFirst_re, graph_arcFirst_im, graph_raw_0_S_re, graph_raw_0_S_im, graph_raw_0_Sw_re, graph_raw_0_Sw_im, graph_raw_0_Sww_re, graph_raw_0_Sww_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_0_Rtt (env : ℕ → ℝ) :
    Annotated.value graph env 1439 = (finiteRealJet false env).Rtt := by
  simp only [graph_node_1439, graph_node_1438, graph_node_1437, graph_node_1436, graph_node_1435, graph_node_1431, graph_node_1430, graph_node_1429, graph_node_1428, graph_node_1371, graph_node_1370, graph_node_1344, graph_node_1343, graph_node_1342, graph_node_1341, graph_node_1340, graph_node_1339, graph_node_1338, graph_node_1337, graph_node_1336, graph_node_1335, graph_node_1334, graph_node_1333, graph_node_1332, graph_node_1331, graph_node_1330, graph_node_1329, graph_node_1328, graph_node_1327, graph_node_1326, graph_node_1325, graph_node_1324, graph_node_1323, graph_node_1322, graph_node_1321, graph_node_1320, graph_node_1319, graph_node_1318, graph_node_1317, graph_node_1316, graph_node_1315, graph_node_1314, graph_node_1313, graph_node_1312, graph_node_1311, graph_node_1310, graph_node_1309, graph_node_1308, graph_node_1307, graph_node_1276, graph_node_1275, graph_node_1274, graph_node_1273, graph_node_1272, graph_node_1271, graph_node_1270, graph_node_1269, graph_node_1268, graph_node_1267, graph_node_1266, graph_node_1265, graph_node_1264, graph_node_1263, graph_node_515, graph_node_4, graph_node_3, graph_node_0, graph_arcFirst_re, graph_arcFirst_im, graph_arcSecond_re, graph_arcSecond_im, graph_raw_0_S_re, graph_raw_0_S_im, graph_raw_0_Sw_re, graph_raw_0_Sw_im, graph_raw_0_Sww_re, graph_raw_0_Sww_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_0_Rqy (env : ℕ → ℝ) :
    Annotated.value graph env 1459 = (finiteRealJet false env).Rqy := by
  simp only [graph_node_1459, graph_node_1458, graph_node_1456, graph_node_1452, graph_node_1451, graph_node_1450, graph_node_1449, graph_node_1448, graph_node_1444, graph_node_1443, graph_node_1442, graph_node_1441, graph_node_1440, graph_node_1375, graph_node_1374, graph_node_1373, graph_node_1372, graph_node_1371, graph_node_1370, graph_node_1351, graph_node_1350, graph_node_1349, graph_node_1348, graph_node_1347, graph_node_1346, graph_node_1345, graph_node_1262, graph_node_1261, graph_node_1260, graph_node_1259, graph_node_1258, graph_node_1257, graph_node_1256, graph_node_515, graph_node_3, graph_arc_re, graph_arc_im, graph_raw_0_S_re, graph_raw_0_S_im, graph_raw_0_Sw_re, graph_raw_0_Sw_im, graph_raw_0_Sy_re, graph_raw_0_Sy_im, graph_raw_0_Swy_re, graph_raw_0_Swy_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_0_Rty (env : ℕ → ℝ) :
    Annotated.value graph env 1478 = (finiteRealJet false env).Rty := by
  simp only [graph_node_1478, graph_node_1477, graph_node_1475, graph_node_1471, graph_node_1470, graph_node_1469, graph_node_1468, graph_node_1464, graph_node_1463, graph_node_1462, graph_node_1461, graph_node_1460, graph_node_1448, graph_node_1383, graph_node_1382, graph_node_1381, graph_node_1380, graph_node_1371, graph_node_1370, graph_node_1365, graph_node_1364, graph_node_1363, graph_node_1362, graph_node_1361, graph_node_1360, graph_node_1359, graph_node_1358, graph_node_1357, graph_node_1356, graph_node_1355, graph_node_1354, graph_node_1353, graph_node_1352, graph_node_1276, graph_node_1275, graph_node_1274, graph_node_1273, graph_node_1272, graph_node_1271, graph_node_1270, graph_node_1269, graph_node_1268, graph_node_1267, graph_node_1266, graph_node_1265, graph_node_1264, graph_node_1263, graph_node_515, graph_node_4, graph_node_3, graph_node_0, graph_arcFirst_re, graph_arcFirst_im, graph_raw_0_S_re, graph_raw_0_S_im, graph_raw_0_Sw_re, graph_raw_0_Sw_im, graph_raw_0_Sy_re, graph_raw_0_Sy_im, graph_raw_0_Swy_re, graph_raw_0_Swy_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_0_Ryy (env : ℕ → ℝ) :
    Annotated.value graph env 1493 = (finiteRealJet false env).Ryy := by
  simp only [graph_node_1493, graph_node_1492, graph_node_1491, graph_node_1490, graph_node_1489, graph_node_1488, graph_node_1484, graph_node_1483, graph_node_1482, graph_node_1481, graph_node_1480, graph_node_1479, graph_node_1392, graph_node_1391, graph_node_1390, graph_node_1389, graph_node_1371, graph_node_1370, graph_node_515, graph_node_3, graph_raw_0_S_re, graph_raw_0_S_im, graph_raw_0_Sy_re, graph_raw_0_Sy_im, graph_raw_0_Syy_re, graph_raw_0_Syy_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_R (env : ℕ → ℝ) :
    Annotated.value graph env 2197 = (finiteRealJet true env).R := by
  simp only [graph_node_2197, graph_node_2196, graph_node_2195, graph_node_2194, graph_node_1494, graph_node_14, graph_node_2, graph_raw_1_S_re, graph_raw_1_S_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_Rq (env : ℕ → ℝ) :
    Annotated.value graph env 2207 = (finiteRealJet true env).Rq := by
  simp only [graph_node_2207, graph_node_2203, graph_node_2202, graph_node_2201, graph_node_2200, graph_node_2199, graph_node_2198, graph_node_2091, graph_node_2090, graph_node_2089, graph_node_2088, graph_node_2087, graph_node_2086, graph_node_2085, graph_node_515, graph_node_2, graph_arc_re, graph_arc_im, graph_raw_1_S_re, graph_raw_1_S_im, graph_raw_1_Sw_re, graph_raw_1_Sw_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_Rt (env : ℕ → ℝ) :
    Annotated.value graph env 2215 = (finiteRealJet true env).Rt := by
  simp only [graph_node_2215, graph_node_2211, graph_node_2210, graph_node_2209, graph_node_2208, graph_node_2199, graph_node_2198, graph_node_2105, graph_node_2104, graph_node_2103, graph_node_2102, graph_node_2101, graph_node_2100, graph_node_2099, graph_node_2098, graph_node_2097, graph_node_2096, graph_node_2095, graph_node_2094, graph_node_2093, graph_node_2092, graph_node_515, graph_node_4, graph_node_2, graph_node_0, graph_arcFirst_re, graph_arcFirst_im, graph_raw_1_S_re, graph_raw_1_S_im, graph_raw_1_Sw_re, graph_raw_1_Sw_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_Ry (env : ℕ → ℝ) :
    Annotated.value graph env 2225 = (finiteRealJet true env).Ry := by
  simp only [graph_node_2225, graph_node_2224, graph_node_2220, graph_node_2219, graph_node_2218, graph_node_2217, graph_node_2216, graph_node_2199, graph_node_2198, graph_node_2196, graph_node_2195, graph_node_2194, graph_node_515, graph_node_14, graph_node_2, graph_raw_1_S_re, graph_raw_1_S_im, graph_raw_1_Sy_re, graph_raw_1_Sy_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_Rqq (env : ℕ → ℝ) :
    Annotated.value graph env 2237 = (finiteRealJet true env).Rqq := by
  simp only [graph_node_2237, graph_node_2236, graph_node_2235, graph_node_2234, graph_node_2233, graph_node_2229, graph_node_2228, graph_node_2227, graph_node_2226, graph_node_2199, graph_node_2198, graph_node_2119, graph_node_2118, graph_node_2117, graph_node_2116, graph_node_2115, graph_node_2114, graph_node_2113, graph_node_2112, graph_node_2111, graph_node_2110, graph_node_2109, graph_node_2108, graph_node_2107, graph_node_2106, graph_node_2091, graph_node_2090, graph_node_2089, graph_node_2088, graph_node_2087, graph_node_2086, graph_node_2085, graph_node_515, graph_node_2, graph_arc_re, graph_arc_im, graph_raw_1_S_re, graph_raw_1_S_im, graph_raw_1_Sw_re, graph_raw_1_Sw_im, graph_raw_1_Sww_re, graph_raw_1_Sww_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_Rqt (env : ℕ → ℝ) :
    Annotated.value graph env 2255 = (finiteRealJet true env).Rqt := by
  simp only [graph_node_2255, graph_node_2253, graph_node_2249, graph_node_2248, graph_node_2247, graph_node_2246, graph_node_2245, graph_node_2241, graph_node_2240, graph_node_2239, graph_node_2238, graph_node_2199, graph_node_2198, graph_node_2135, graph_node_2134, graph_node_2133, graph_node_2132, graph_node_2131, graph_node_2130, graph_node_2129, graph_node_2128, graph_node_2127, graph_node_2126, graph_node_2125, graph_node_2124, graph_node_2123, graph_node_2122, graph_node_2121, graph_node_2120, graph_node_2112, graph_node_2111, graph_node_2110, graph_node_2109, graph_node_2108, graph_node_2107, graph_node_2106, graph_node_2105, graph_node_2104, graph_node_2103, graph_node_2102, graph_node_2101, graph_node_2100, graph_node_2099, graph_node_2098, graph_node_2097, graph_node_2096, graph_node_2095, graph_node_2094, graph_node_2093, graph_node_2092, graph_node_2091, graph_node_2090, graph_node_2089, graph_node_2088, graph_node_2087, graph_node_2086, graph_node_2085, graph_node_515, graph_node_4, graph_node_2, graph_node_0, graph_arc_re, graph_arc_im, graph_arcFirst_re, graph_arcFirst_im, graph_raw_1_S_re, graph_raw_1_S_im, graph_raw_1_Sw_re, graph_raw_1_Sw_im, graph_raw_1_Sww_re, graph_raw_1_Sww_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_Rtt (env : ℕ → ℝ) :
    Annotated.value graph env 2267 = (finiteRealJet true env).Rtt := by
  simp only [graph_node_2267, graph_node_2266, graph_node_2265, graph_node_2264, graph_node_2263, graph_node_2259, graph_node_2258, graph_node_2257, graph_node_2256, graph_node_2199, graph_node_2198, graph_node_2172, graph_node_2171, graph_node_2170, graph_node_2169, graph_node_2168, graph_node_2167, graph_node_2166, graph_node_2165, graph_node_2164, graph_node_2163, graph_node_2162, graph_node_2161, graph_node_2160, graph_node_2159, graph_node_2158, graph_node_2157, graph_node_2156, graph_node_2155, graph_node_2154, graph_node_2153, graph_node_2152, graph_node_2151, graph_node_2150, graph_node_2149, graph_node_2148, graph_node_2147, graph_node_2146, graph_node_2145, graph_node_2144, graph_node_2143, graph_node_2142, graph_node_2141, graph_node_2140, graph_node_2139, graph_node_2138, graph_node_2137, graph_node_2136, graph_node_2105, graph_node_2104, graph_node_2103, graph_node_2102, graph_node_2101, graph_node_2100, graph_node_2099, graph_node_2098, graph_node_2097, graph_node_2096, graph_node_2095, graph_node_2094, graph_node_2093, graph_node_2092, graph_node_1321, graph_node_515, graph_node_4, graph_node_2, graph_node_0, graph_arcFirst_re, graph_arcFirst_im, graph_arcSecond_re, graph_arcSecond_im, graph_raw_1_S_re, graph_raw_1_S_im, graph_raw_1_Sw_re, graph_raw_1_Sw_im, graph_raw_1_Sww_re, graph_raw_1_Sww_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_Rqy (env : ℕ → ℝ) :
    Annotated.value graph env 2287 = (finiteRealJet true env).Rqy := by
  simp only [graph_node_2287, graph_node_2286, graph_node_2284, graph_node_2280, graph_node_2279, graph_node_2278, graph_node_2277, graph_node_2276, graph_node_2272, graph_node_2271, graph_node_2270, graph_node_2269, graph_node_2268, graph_node_2203, graph_node_2202, graph_node_2201, graph_node_2200, graph_node_2199, graph_node_2198, graph_node_2179, graph_node_2178, graph_node_2177, graph_node_2176, graph_node_2175, graph_node_2174, graph_node_2173, graph_node_2091, graph_node_2090, graph_node_2089, graph_node_2088, graph_node_2087, graph_node_2086, graph_node_2085, graph_node_515, graph_node_2, graph_arc_re, graph_arc_im, graph_raw_1_S_re, graph_raw_1_S_im, graph_raw_1_Sw_re, graph_raw_1_Sw_im, graph_raw_1_Sy_re, graph_raw_1_Sy_im, graph_raw_1_Swy_re, graph_raw_1_Swy_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_Rty (env : ℕ → ℝ) :
    Annotated.value graph env 2306 = (finiteRealJet true env).Rty := by
  simp only [graph_node_2306, graph_node_2305, graph_node_2303, graph_node_2299, graph_node_2298, graph_node_2297, graph_node_2296, graph_node_2292, graph_node_2291, graph_node_2290, graph_node_2289, graph_node_2288, graph_node_2276, graph_node_2211, graph_node_2210, graph_node_2209, graph_node_2208, graph_node_2199, graph_node_2198, graph_node_2193, graph_node_2192, graph_node_2191, graph_node_2190, graph_node_2189, graph_node_2188, graph_node_2187, graph_node_2186, graph_node_2185, graph_node_2184, graph_node_2183, graph_node_2182, graph_node_2181, graph_node_2180, graph_node_2105, graph_node_2104, graph_node_2103, graph_node_2102, graph_node_2101, graph_node_2100, graph_node_2099, graph_node_2098, graph_node_2097, graph_node_2096, graph_node_2095, graph_node_2094, graph_node_2093, graph_node_2092, graph_node_515, graph_node_4, graph_node_2, graph_node_0, graph_arcFirst_re, graph_arcFirst_im, graph_raw_1_S_re, graph_raw_1_S_im, graph_raw_1_Sw_re, graph_raw_1_Sw_im, graph_raw_1_Sy_re, graph_raw_1_Sy_im, graph_raw_1_Swy_re, graph_raw_1_Swy_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

theorem graph_partial_1_Ryy (env : ℕ → ℝ) :
    Annotated.value graph env 2320 = (finiteRealJet true env).Ryy := by
  simp only [graph_node_2320, graph_node_2319, graph_node_2318, graph_node_2317, graph_node_2316, graph_node_2315, graph_node_2311, graph_node_2310, graph_node_2309, graph_node_2308, graph_node_2307, graph_node_2220, graph_node_2219, graph_node_2218, graph_node_2217, graph_node_2199, graph_node_2198, graph_node_1479, graph_node_515, graph_node_2, graph_raw_1_S_re, graph_raw_1_S_im, graph_raw_1_Sy_re, graph_raw_1_Sy_im, graph_raw_1_Syy_re, graph_raw_1_Syy_im]
  simp only [finiteRealJet,realJet,Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_pow,pow_two]
  ring

noncomputable def finiteResidual (env : ℕ → ℝ) : Fin 3 → ℝ :=
  residualFromJets (finiteRealJet false env) (finiteRealJet true env)

noncomputable def finiteJacobian (env : ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  jacobianFromJets (finiteRealJet false env) (finiteRealJet true env)

theorem graph_residual_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2225 = finiteResidual env 0 := by
  simp only [graph_partial_1_Ry]
  norm_num [finiteResidual,residualFromJets]
  <;> ring

theorem graph_residual_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2322 = finiteResidual env 1 := by
  simp only [graph_node_2322, graph_node_2321, graph_partial_0_R, graph_partial_1_R]
  norm_num [finiteResidual,residualFromJets]
  <;> ring

theorem graph_residual_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2326 = finiteResidual env 2 := by
  simp only [graph_node_2326, graph_node_2325, graph_node_2324, graph_node_2323, graph_partial_0_Rq, graph_partial_0_Rt, graph_partial_1_Rq, graph_partial_1_Rt]
  norm_num [finiteResidual,residualFromJets]
  <;> ring

theorem graph_jacobian_0_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2287 = finiteJacobian env 0 0 := by
  simp only [graph_partial_1_Rqy]
  norm_num [finiteJacobian,jacobianFromJets]
  <;> ring

theorem graph_jacobian_0_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2306 = finiteJacobian env 0 1 := by
  simp only [graph_partial_1_Rty]
  norm_num [finiteJacobian,jacobianFromJets]
  <;> ring

theorem graph_jacobian_0_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2320 = finiteJacobian env 0 2 := by
  simp only [graph_partial_1_Ryy]
  norm_num [finiteJacobian,jacobianFromJets]
  <;> ring

theorem graph_jacobian_1_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2328 = finiteJacobian env 1 0 := by
  simp only [graph_node_2328, graph_node_2327, graph_partial_0_Rq, graph_partial_1_Rq]
  norm_num [finiteJacobian,jacobianFromJets]
  <;> ring

theorem graph_jacobian_1_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2330 = finiteJacobian env 1 1 := by
  simp only [graph_node_2330, graph_node_2329, graph_partial_0_Rt, graph_partial_1_Rt]
  norm_num [finiteJacobian,jacobianFromJets]
  <;> ring

theorem graph_jacobian_1_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2331 = finiteJacobian env 1 2 := by
  simp only [graph_node_2331, graph_partial_1_Ry]
  norm_num [finiteJacobian,jacobianFromJets]
  <;> ring

theorem graph_jacobian_2_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2340 = finiteJacobian env 2 0 := by
  simp only [graph_node_2340, graph_node_2339, graph_node_2338, graph_node_2337, graph_node_2336, graph_node_2335, graph_node_2334, graph_node_2333, graph_node_2332, graph_partial_0_Rq, graph_partial_0_Rt, graph_partial_0_Rqq, graph_partial_0_Rqt, graph_partial_1_Rq, graph_partial_1_Rt, graph_partial_1_Rqq, graph_partial_1_Rqt]
  norm_num [finiteJacobian,jacobianFromJets]
  <;> ring

theorem graph_jacobian_2_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2349 = finiteJacobian env 2 1 := by
  simp only [graph_node_2349, graph_node_2348, graph_node_2347, graph_node_2346, graph_node_2345, graph_node_2344, graph_node_2343, graph_node_2342, graph_node_2341, graph_partial_0_Rq, graph_partial_0_Rt, graph_partial_0_Rqt, graph_partial_0_Rtt, graph_partial_1_Rq, graph_partial_1_Rt, graph_partial_1_Rqt, graph_partial_1_Rtt]
  norm_num [finiteJacobian,jacobianFromJets]
  <;> ring

theorem graph_jacobian_2_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2353 = finiteJacobian env 2 2 := by
  simp only [graph_node_2353, graph_node_2352, graph_node_2351, graph_node_2350, graph_partial_0_Rq, graph_partial_0_Rt, graph_partial_1_Rqy, graph_partial_1_Rty]
  norm_num [finiteJacobian,jacobianFromJets]
  <;> ring

theorem graph_preconditioned_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2369 = (J *ᵥ finiteResidual env) 0 := by
  simp only [graph_node_2369, graph_node_2368, graph_node_2367, graph_node_2366, graph_node_2365, graph_node_2364, graph_node_2363, graph_node_2362, graph_node_2361, graph_node_2360, graph_node_2359, graph_node_2358, graph_node_2357, graph_node_2356, graph_node_2355, graph_node_2354, graph_node_4, graph_residual_0, graph_residual_1, graph_residual_2]
  norm_num [J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_preconditioned_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2383 = (J *ᵥ finiteResidual env) 1 := by
  simp only [graph_node_2383, graph_node_2382, graph_node_2381, graph_node_2380, graph_node_2379, graph_node_2378, graph_node_2377, graph_node_2376, graph_node_2375, graph_node_2374, graph_node_2373, graph_node_2372, graph_node_2371, graph_node_2370, graph_node_4, graph_residual_0, graph_residual_1, graph_residual_2]
  norm_num [J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_preconditioned_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2397 = (J *ᵥ finiteResidual env) 2 := by
  simp only [graph_node_2397, graph_node_2396, graph_node_2395, graph_node_2394, graph_node_2393, graph_node_2392, graph_node_2391, graph_node_2390, graph_node_2389, graph_node_2388, graph_node_2387, graph_node_2386, graph_node_2385, graph_node_2384, graph_node_2372, graph_node_2371, graph_node_2356, graph_node_2355, graph_node_4, graph_residual_0, graph_residual_1, graph_residual_2]
  norm_num [J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_error_0_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2405 = (1-J*finiteJacobian env) 0 0 := by
  simp only [graph_node_2405, graph_node_2404, graph_node_2403, graph_node_2402, graph_node_2401, graph_node_2400, graph_node_2399, graph_node_2398, graph_node_2367, graph_node_2366, graph_node_2363, graph_node_2362, graph_node_2361, graph_node_2360, graph_node_2357, graph_node_2356, graph_node_2355, graph_node_2354, graph_node_4, graph_node_3, graph_jacobian_0_0, graph_jacobian_1_0, graph_jacobian_2_0]
  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_error_0_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2413 = (1-J*finiteJacobian env) 0 1 := by
  simp only [graph_node_2413, graph_node_2412, graph_node_2411, graph_node_2410, graph_node_2409, graph_node_2408, graph_node_2407, graph_node_2406, graph_node_2367, graph_node_2366, graph_node_2363, graph_node_2362, graph_node_2361, graph_node_2360, graph_node_2357, graph_node_2356, graph_node_2355, graph_node_2354, graph_node_4, graph_jacobian_0_1, graph_jacobian_1_1, graph_jacobian_2_1]
  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_error_0_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2421 = (1-J*finiteJacobian env) 0 2 := by
  simp only [graph_node_2421, graph_node_2420, graph_node_2419, graph_node_2418, graph_node_2417, graph_node_2416, graph_node_2415, graph_node_2414, graph_node_2367, graph_node_2366, graph_node_2363, graph_node_2362, graph_node_2361, graph_node_2360, graph_node_2357, graph_node_2356, graph_node_2355, graph_node_2354, graph_node_4, graph_jacobian_0_2, graph_jacobian_1_2, graph_jacobian_2_2]
  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_error_1_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2429 = (1-J*finiteJacobian env) 1 0 := by
  simp only [graph_node_2429, graph_node_2428, graph_node_2427, graph_node_2426, graph_node_2425, graph_node_2424, graph_node_2423, graph_node_2422, graph_node_2381, graph_node_2380, graph_node_2377, graph_node_2376, graph_node_2373, graph_node_2372, graph_node_2371, graph_node_2370, graph_node_4, graph_jacobian_0_0, graph_jacobian_1_0, graph_jacobian_2_0]
  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_error_1_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2437 = (1-J*finiteJacobian env) 1 1 := by
  simp only [graph_node_2437, graph_node_2436, graph_node_2435, graph_node_2434, graph_node_2433, graph_node_2432, graph_node_2431, graph_node_2430, graph_node_2381, graph_node_2380, graph_node_2377, graph_node_2376, graph_node_2373, graph_node_2372, graph_node_2371, graph_node_2370, graph_node_4, graph_node_3, graph_jacobian_0_1, graph_jacobian_1_1, graph_jacobian_2_1]
  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_error_1_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2445 = (1-J*finiteJacobian env) 1 2 := by
  simp only [graph_node_2445, graph_node_2444, graph_node_2443, graph_node_2442, graph_node_2441, graph_node_2440, graph_node_2439, graph_node_2438, graph_node_2381, graph_node_2380, graph_node_2377, graph_node_2376, graph_node_2373, graph_node_2372, graph_node_2371, graph_node_2370, graph_node_4, graph_jacobian_0_2, graph_jacobian_1_2, graph_jacobian_2_2]
  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_error_2_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2453 = (1-J*finiteJacobian env) 2 0 := by
  simp only [graph_node_2453, graph_node_2452, graph_node_2451, graph_node_2450, graph_node_2449, graph_node_2448, graph_node_2447, graph_node_2446, graph_node_2395, graph_node_2394, graph_node_2391, graph_node_2390, graph_node_2387, graph_node_2386, graph_node_2385, graph_node_2384, graph_node_2372, graph_node_2371, graph_node_2356, graph_node_2355, graph_node_4, graph_jacobian_0_0, graph_jacobian_1_0, graph_jacobian_2_0]
  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_error_2_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2461 = (1-J*finiteJacobian env) 2 1 := by
  simp only [graph_node_2461, graph_node_2460, graph_node_2459, graph_node_2458, graph_node_2457, graph_node_2456, graph_node_2455, graph_node_2454, graph_node_2395, graph_node_2394, graph_node_2391, graph_node_2390, graph_node_2387, graph_node_2386, graph_node_2385, graph_node_2384, graph_node_2372, graph_node_2371, graph_node_2356, graph_node_2355, graph_node_4, graph_jacobian_0_1, graph_jacobian_1_1, graph_jacobian_2_1]
  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_error_2_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2469 = (1-J*finiteJacobian env) 2 2 := by
  simp only [graph_node_2469, graph_node_2468, graph_node_2467, graph_node_2466, graph_node_2465, graph_node_2464, graph_node_2463, graph_node_2462, graph_node_2395, graph_node_2394, graph_node_2391, graph_node_2390, graph_node_2387, graph_node_2386, graph_node_2385, graph_node_2384, graph_node_2372, graph_node_2371, graph_node_2356, graph_node_2355, graph_node_4, graph_node_3, graph_jacobian_0_2, graph_jacobian_1_2, graph_jacobian_2_2]
  norm_num [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  <;> ring

theorem graph_center_test_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2474 = eta - (J *ᵥ finiteResidual env) 0 := by
  simp only [graph_node_2474, graph_node_2473, graph_node_2472, graph_node_2471, graph_node_2470, graph_node_3, graph_preconditioned_0]
  norm_num [eta]
  <;> ring

theorem graph_center_test_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2475 = eta + (J *ᵥ finiteResidual env) 0 := by
  simp only [graph_node_2475, graph_node_2472, graph_node_2471, graph_node_2470, graph_node_3, graph_preconditioned_0]
  norm_num [eta]
  <;> ring

theorem graph_center_test_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2477 = eta - (J *ᵥ finiteResidual env) 1 := by
  simp only [graph_node_2477, graph_node_2476, graph_node_2472, graph_node_2471, graph_node_2470, graph_node_3, graph_preconditioned_1]
  norm_num [eta]
  <;> ring

theorem graph_center_test_3 (env : ℕ → ℝ) :
    Annotated.value graph env 2478 = eta + (J *ᵥ finiteResidual env) 1 := by
  simp only [graph_node_2478, graph_node_2472, graph_node_2471, graph_node_2470, graph_node_3, graph_preconditioned_1]
  norm_num [eta]
  <;> ring

theorem graph_center_test_4 (env : ℕ → ℝ) :
    Annotated.value graph env 2480 = eta - (J *ᵥ finiteResidual env) 2 := by
  simp only [graph_node_2480, graph_node_2479, graph_node_2472, graph_node_2471, graph_node_2470, graph_node_3, graph_preconditioned_2]
  norm_num [eta]
  <;> ring

theorem graph_center_test_5 (env : ℕ → ℝ) :
    Annotated.value graph env 2481 = eta + (J *ᵥ finiteResidual env) 2 := by
  simp only [graph_node_2481, graph_node_2472, graph_node_2471, graph_node_2470, graph_node_3, graph_preconditioned_2]
  norm_num [eta]
  <;> ring

theorem graph_box_test_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2486 = kappa/3 - (1-J*finiteJacobian env) 0 0 := by
  simp only [graph_node_2486, graph_node_2485, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_0_0]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2487 = kappa/3 + (1-J*finiteJacobian env) 0 0 := by
  simp only [graph_node_2487, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_0_0]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2489 = kappa/3 - (1-J*finiteJacobian env) 0 1 := by
  simp only [graph_node_2489, graph_node_2488, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_0_1]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_3 (env : ℕ → ℝ) :
    Annotated.value graph env 2490 = kappa/3 + (1-J*finiteJacobian env) 0 1 := by
  simp only [graph_node_2490, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_0_1]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_4 (env : ℕ → ℝ) :
    Annotated.value graph env 2492 = kappa/3 - (1-J*finiteJacobian env) 0 2 := by
  simp only [graph_node_2492, graph_node_2491, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_0_2]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_5 (env : ℕ → ℝ) :
    Annotated.value graph env 2493 = kappa/3 + (1-J*finiteJacobian env) 0 2 := by
  simp only [graph_node_2493, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_0_2]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_6 (env : ℕ → ℝ) :
    Annotated.value graph env 2495 = kappa/3 - (1-J*finiteJacobian env) 1 0 := by
  simp only [graph_node_2495, graph_node_2494, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_1_0]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_7 (env : ℕ → ℝ) :
    Annotated.value graph env 2496 = kappa/3 + (1-J*finiteJacobian env) 1 0 := by
  simp only [graph_node_2496, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_1_0]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_8 (env : ℕ → ℝ) :
    Annotated.value graph env 2498 = kappa/3 - (1-J*finiteJacobian env) 1 1 := by
  simp only [graph_node_2498, graph_node_2497, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_1_1]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_9 (env : ℕ → ℝ) :
    Annotated.value graph env 2499 = kappa/3 + (1-J*finiteJacobian env) 1 1 := by
  simp only [graph_node_2499, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_1_1]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_10 (env : ℕ → ℝ) :
    Annotated.value graph env 2501 = kappa/3 - (1-J*finiteJacobian env) 1 2 := by
  simp only [graph_node_2501, graph_node_2500, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_1_2]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_11 (env : ℕ → ℝ) :
    Annotated.value graph env 2502 = kappa/3 + (1-J*finiteJacobian env) 1 2 := by
  simp only [graph_node_2502, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_1_2]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_12 (env : ℕ → ℝ) :
    Annotated.value graph env 2504 = kappa/3 - (1-J*finiteJacobian env) 2 0 := by
  simp only [graph_node_2504, graph_node_2503, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_2_0]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_13 (env : ℕ → ℝ) :
    Annotated.value graph env 2505 = kappa/3 + (1-J*finiteJacobian env) 2 0 := by
  simp only [graph_node_2505, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_2_0]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_14 (env : ℕ → ℝ) :
    Annotated.value graph env 2507 = kappa/3 - (1-J*finiteJacobian env) 2 1 := by
  simp only [graph_node_2507, graph_node_2506, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_2_1]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_15 (env : ℕ → ℝ) :
    Annotated.value graph env 2508 = kappa/3 + (1-J*finiteJacobian env) 2 1 := by
  simp only [graph_node_2508, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_2_1]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_16 (env : ℕ → ℝ) :
    Annotated.value graph env 2510 = kappa/3 - (1-J*finiteJacobian env) 2 2 := by
  simp only [graph_node_2510, graph_node_2509, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_2_2]
  norm_num [kappa]
  <;> ring

theorem graph_box_test_17 (env : ℕ → ℝ) :
    Annotated.value graph env 2511 = kappa/3 + (1-J*finiteJacobian env) 2 2 := by
  simp only [graph_node_2511, graph_node_2484, graph_node_2483, graph_node_2482, graph_node_3, graph_error_2_2]
  norm_num [kappa]
  <;> ring

theorem graph_value_test_0 (env : ℕ → ℝ) :
    Annotated.value graph env 2517 = (finiteRealJet false env).R-lowerNorm^2 := by
  simp only [graph_node_2517, graph_node_2516, graph_node_2515, graph_node_2514, graph_node_2513, graph_node_2512, graph_partial_0_R]
  norm_num [lowerNorm,upperNorm]
  <;> ring

theorem graph_value_test_1 (env : ℕ → ℝ) :
    Annotated.value graph env 2523 = upperNorm^2-(finiteRealJet false env).R := by
  simp only [graph_node_2523, graph_node_2522, graph_node_2521, graph_node_2520, graph_node_2519, graph_node_2518, graph_partial_0_R]
  norm_num [lowerNorm,upperNorm]
  <;> ring

end Erdos513.Certificates.ThetaNewton
