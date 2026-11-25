import Erdos513.Certificates.PlateauPNodes

/-! Exact covered-domain certificate for Section 6's radial Schur test P.
The generated data are untrusted; all finite acceptance claims are checked
by the kernel, and the complete rectangular cover is proved explicitly. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.PlateauP
open Erdos513.Certificates.IntervalKernel


open Erdos513.PlateauP
set_option linter.unusedSimpArgs false

theorem test_identity_0 (c u : ℝ) :
    Annotated.value graph (environment c u) 62 = (xi c)^2-1 := by
  simp only [graph_node_62, graph_node_61, graph_node_27, graph_node_22, graph_node_12, graph_node_11, graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_4, graph_node_3, graph_node_2, graph_node_0]
  norm_num [environment,xi,c2,allowance,remainder,linearTest,cutoff,r0,s0,schurL,a0,cap]
  <;> ring

theorem test_identity_1 (c u : ℝ) :
    Annotated.value graph (environment c u) 66 = c2 c-u-allowance c := by
  simp only [graph_node_66, graph_node_65, graph_node_64, graph_node_63, graph_node_30, graph_node_29, graph_node_28, graph_node_27, graph_node_26, graph_node_25, graph_node_24, graph_node_23, graph_node_22, graph_node_21, graph_node_20, graph_node_19, graph_node_18, graph_node_17, graph_node_16, graph_node_15, graph_node_14, graph_node_13, graph_node_12, graph_node_11, graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_4, graph_node_3, graph_node_2, graph_node_1, graph_node_0]
  norm_num [environment,xi,c2,allowance,remainder,linearTest,cutoff,r0,s0,schurL,a0,cap]
  <;> ring

theorem test_identity_2 (c u : ℝ) :
    Annotated.value graph (environment c u) 69 = u-c2 c-allowance c := by
  simp only [graph_node_69, graph_node_68, graph_node_67, graph_node_65, graph_node_30, graph_node_29, graph_node_28, graph_node_27, graph_node_26, graph_node_25, graph_node_24, graph_node_23, graph_node_22, graph_node_21, graph_node_20, graph_node_19, graph_node_18, graph_node_17, graph_node_16, graph_node_15, graph_node_14, graph_node_13, graph_node_12, graph_node_11, graph_node_10, graph_node_9, graph_node_8, graph_node_7, graph_node_6, graph_node_5, graph_node_4, graph_node_3, graph_node_2, graph_node_1, graph_node_0]
  norm_num [environment,xi,c2,allowance,remainder,linearTest,cutoff,r0,s0,schurL,a0,cap]
  <;> ring

theorem test_identity_3 (c u : ℝ) :
    Annotated.value graph (environment c u) 70 = -remainder c u := by
  simp only [graph_node_70, graph_node_50, graph_node_49, graph_node_48, graph_node_47, graph_node_46, graph_node_45, graph_node_44, graph_node_43, graph_node_42, graph_node_41, graph_node_40, graph_node_39, graph_node_38, graph_node_37, graph_node_36, graph_node_35, graph_node_34, graph_node_33, graph_node_32, graph_node_31, graph_node_16, graph_node_2, graph_node_1, graph_node_0]
  norm_num [environment,xi,c2,allowance,remainder,linearTest,cutoff,r0,s0,schurL,a0,cap]
  <;> ring

theorem test_identity_4 (c u : ℝ) :
    Annotated.value graph (environment c u) 60 = linearTest u := by
  simp only [graph_node_60, graph_node_59, graph_node_58, graph_node_57, graph_node_56, graph_node_55, graph_node_54, graph_node_53, graph_node_52, graph_node_51, graph_node_27, graph_node_1]
  norm_num [environment,xi,c2,allowance,remainder,linearTest,cutoff,r0,s0,schurL,a0,cap]
  <;> ring

theorem test_identity_5 (c u : ℝ) :
    Annotated.value graph (environment c u) 82 = (linearTest u)^2-cutoff^3*remainder c u/(1-cutoff) := by
  simp only [graph_node_82, graph_node_81, graph_node_80, graph_node_79, graph_node_78, graph_node_77, graph_node_76, graph_node_75, graph_node_74, graph_node_73, graph_node_72, graph_node_71, graph_node_60, graph_node_59, graph_node_58, graph_node_57, graph_node_56, graph_node_55, graph_node_54, graph_node_53, graph_node_52, graph_node_51, graph_node_50, graph_node_49, graph_node_48, graph_node_47, graph_node_46, graph_node_45, graph_node_44, graph_node_43, graph_node_42, graph_node_41, graph_node_40, graph_node_39, graph_node_38, graph_node_37, graph_node_36, graph_node_35, graph_node_34, graph_node_33, graph_node_32, graph_node_31, graph_node_27, graph_node_16, graph_node_2, graph_node_1, graph_node_0]
  norm_num [environment,xi,c2,allowance,remainder,linearTest,cutoff,r0,s0,schurL,a0,cap]
  <;> ring

end Erdos513.Certificates.PlateauP
