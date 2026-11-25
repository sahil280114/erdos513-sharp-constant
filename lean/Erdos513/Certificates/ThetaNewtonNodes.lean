import Erdos513.Certificates.ThetaNewtonData

/-! Generated exact Newton certificate data. The generator is untrusted;
each proposed integer enclosure is checked by Lean's kernel. These arithmetic
claims are connected to the actual infinite jets in ThetaNewtonInfinite. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaNewton
open Erdos513.Certificates.IntervalKernel


deriving instance DecidableEq for Instr

theorem graph_node_0 (env : ℕ → ℝ) :
    Annotated.value graph env 0 = env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 0 (.input 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1 (env : ℕ → ℝ) :
    Annotated.value graph env 1 = env 1 := by
  simpa [Instr.value] using Annotated.value_at graph env 1 (.input 1)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2 (env : ℕ → ℝ) :
    Annotated.value graph env 2 = env 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2 (.input 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_3 (env : ℕ → ℝ) :
    Annotated.value graph env 3 = (1 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 3 (.integer 1)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_4 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = (0 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 4 (.integer 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_5 (env : ℕ → ℝ) :
    Annotated.value graph env 5 = Annotated.value graph env 1 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 5 (.pow 1 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_6 (env : ℕ → ℝ) :
    Annotated.value graph env 6 = Annotated.value graph env 5 + Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 6 (.add 5 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_7 (env : ℕ → ℝ) :
    Annotated.value graph env 7 = -Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 7 (.neg 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_8 (env : ℕ → ℝ) :
    Annotated.value graph env 8 = Annotated.value graph env 5 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 8 (.add 5 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_9 (env : ℕ → ℝ) :
    Annotated.value graph env 9 = 1 / Annotated.value graph env 6 := by
  simpa [Instr.value] using Annotated.value_at graph env 9 (.inv 6 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_10 (env : ℕ → ℝ) :
    Annotated.value graph env 10 = Annotated.value graph env 8 * Annotated.value graph env 9 := by
  simpa [Instr.value] using Annotated.value_at graph env 10 (.mul 8 9)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_11 (env : ℕ → ℝ) :
    Annotated.value graph env 11 = (2 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 11 (.integer 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_12 (env : ℕ → ℝ) :
    Annotated.value graph env 12 = Annotated.value graph env 1 * Annotated.value graph env 11 := by
  simpa [Instr.value] using Annotated.value_at graph env 12 (.mul 1 11)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_13 (env : ℕ → ℝ) :
    Annotated.value graph env 13 = Annotated.value graph env 12 * Annotated.value graph env 9 := by
  simpa [Instr.value] using Annotated.value_at graph env 13 (.mul 12 9)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_14 (env : ℕ → ℝ) :
    Annotated.value graph env 14 = (4 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 14 (.integer 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_15 (env : ℕ → ℝ) :
    Annotated.value graph env 15 = Annotated.value graph env 1 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 15 (.mul 1 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_16 (env : ℕ → ℝ) :
    Annotated.value graph env 16 = Annotated.value graph env 6 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 16 (.pow 6 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_17 (env : ℕ → ℝ) :
    Annotated.value graph env 17 = 1 / Annotated.value graph env 16 := by
  simpa [Instr.value] using Annotated.value_at graph env 17 (.inv 16 1)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_18 (env : ℕ → ℝ) :
    Annotated.value graph env 18 = Annotated.value graph env 15 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 18 (.mul 15 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_19 (env : ℕ → ℝ) :
    Annotated.value graph env 19 = -Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 19 (.neg 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_20 (env : ℕ → ℝ) :
    Annotated.value graph env 20 = Annotated.value graph env 3 + Annotated.value graph env 19 := by
  simpa [Instr.value] using Annotated.value_at graph env 20 (.add 3 19)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_21 (env : ℕ → ℝ) :
    Annotated.value graph env 21 = Annotated.value graph env 20 * Annotated.value graph env 11 := by
  simpa [Instr.value] using Annotated.value_at graph env 21 (.mul 20 11)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_22 (env : ℕ → ℝ) :
    Annotated.value graph env 22 = Annotated.value graph env 21 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 22 (.mul 21 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_23 (env : ℕ → ℝ) :
    Annotated.value graph env 23 = (3 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 23 (.integer 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_24 (env : ℕ → ℝ) :
    Annotated.value graph env 24 = Annotated.value graph env 5 * Annotated.value graph env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 24 (.mul 5 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_25 (env : ℕ → ℝ) :
    Annotated.value graph env 25 = -Annotated.value graph env 24 := by
  simpa [Instr.value] using Annotated.value_at graph env 25 (.neg 24)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_26 (env : ℕ → ℝ) :
    Annotated.value graph env 26 = Annotated.value graph env 3 + Annotated.value graph env 25 := by
  simpa [Instr.value] using Annotated.value_at graph env 26 (.add 3 25)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_27 (env : ℕ → ℝ) :
    Annotated.value graph env 27 = Annotated.value graph env 26 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 27 (.mul 26 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_28 (env : ℕ → ℝ) :
    Annotated.value graph env 28 = Annotated.value graph env 6 ^ 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 28 (.pow 6 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_29 (env : ℕ → ℝ) :
    Annotated.value graph env 29 = 1 / Annotated.value graph env 28 := by
  simpa [Instr.value] using Annotated.value_at graph env 29 (.inv 28 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_30 (env : ℕ → ℝ) :
    Annotated.value graph env 30 = Annotated.value graph env 27 * Annotated.value graph env 29 := by
  simpa [Instr.value] using Annotated.value_at graph env 30 (.mul 27 29)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_31 (env : ℕ → ℝ) :
    Annotated.value graph env 31 = -Annotated.value graph env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 31 (.neg 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_32 (env : ℕ → ℝ) :
    Annotated.value graph env 32 = Annotated.value graph env 5 + Annotated.value graph env 31 := by
  simpa [Instr.value] using Annotated.value_at graph env 32 (.add 5 31)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_33 (env : ℕ → ℝ) :
    Annotated.value graph env 33 = Annotated.value graph env 15 * Annotated.value graph env 32 := by
  simpa [Instr.value] using Annotated.value_at graph env 33 (.mul 15 32)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_34 (env : ℕ → ℝ) :
    Annotated.value graph env 34 = Annotated.value graph env 33 * Annotated.value graph env 29 := by
  simpa [Instr.value] using Annotated.value_at graph env 34 (.mul 33 29)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_35 (env : ℕ → ℝ) :
    Annotated.value graph env 35 = Annotated.value graph env 10 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 35 (.mul 10 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_36 (env : ℕ → ℝ) :
    Annotated.value graph env 36 = Annotated.value graph env 13 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 36 (.mul 13 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_37 (env : ℕ → ℝ) :
    Annotated.value graph env 37 = -Annotated.value graph env 36 := by
  simpa [Instr.value] using Annotated.value_at graph env 37 (.neg 36)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_38 (env : ℕ → ℝ) :
    Annotated.value graph env 38 = Annotated.value graph env 35 + Annotated.value graph env 37 := by
  simpa [Instr.value] using Annotated.value_at graph env 38 (.add 35 37)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_39 (env : ℕ → ℝ) :
    Annotated.value graph env 39 = Annotated.value graph env 10 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 39 (.mul 10 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_40 (env : ℕ → ℝ) :
    Annotated.value graph env 40 = Annotated.value graph env 13 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 40 (.mul 13 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_41 (env : ℕ → ℝ) :
    Annotated.value graph env 41 = Annotated.value graph env 39 + Annotated.value graph env 40 := by
  simpa [Instr.value] using Annotated.value_at graph env 41 (.add 39 40)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_42 (env : ℕ → ℝ) :
    Annotated.value graph env 42 = Annotated.value graph env 3 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 42 (.mul 3 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_43 (env : ℕ → ℝ) :
    Annotated.value graph env 43 = Annotated.value graph env 4 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 43 (.mul 4 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_44 (env : ℕ → ℝ) :
    Annotated.value graph env 44 = -Annotated.value graph env 43 := by
  simpa [Instr.value] using Annotated.value_at graph env 44 (.neg 43)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_45 (env : ℕ → ℝ) :
    Annotated.value graph env 45 = Annotated.value graph env 42 + Annotated.value graph env 44 := by
  simpa [Instr.value] using Annotated.value_at graph env 45 (.add 42 44)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_46 (env : ℕ → ℝ) :
    Annotated.value graph env 46 = Annotated.value graph env 3 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 46 (.mul 3 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_47 (env : ℕ → ℝ) :
    Annotated.value graph env 47 = Annotated.value graph env 4 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 47 (.mul 4 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_48 (env : ℕ → ℝ) :
    Annotated.value graph env 48 = Annotated.value graph env 46 + Annotated.value graph env 47 := by
  simpa [Instr.value] using Annotated.value_at graph env 48 (.add 46 47)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_49 (env : ℕ → ℝ) :
    Annotated.value graph env 49 = Annotated.value graph env 45 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 49 (.mul 45 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_50 (env : ℕ → ℝ) :
    Annotated.value graph env 50 = Annotated.value graph env 48 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 50 (.mul 48 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_51 (env : ℕ → ℝ) :
    Annotated.value graph env 51 = -Annotated.value graph env 50 := by
  simpa [Instr.value] using Annotated.value_at graph env 51 (.neg 50)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_52 (env : ℕ → ℝ) :
    Annotated.value graph env 52 = Annotated.value graph env 49 + Annotated.value graph env 51 := by
  simpa [Instr.value] using Annotated.value_at graph env 52 (.add 49 51)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_53 (env : ℕ → ℝ) :
    Annotated.value graph env 53 = Annotated.value graph env 45 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 53 (.mul 45 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_54 (env : ℕ → ℝ) :
    Annotated.value graph env 54 = Annotated.value graph env 48 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 54 (.mul 48 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_55 (env : ℕ → ℝ) :
    Annotated.value graph env 55 = Annotated.value graph env 53 + Annotated.value graph env 54 := by
  simpa [Instr.value] using Annotated.value_at graph env 55 (.add 53 54)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_56 (env : ℕ → ℝ) :
    Annotated.value graph env 56 = Annotated.value graph env 52 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 56 (.mul 52 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_57 (env : ℕ → ℝ) :
    Annotated.value graph env 57 = Annotated.value graph env 55 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 57 (.mul 55 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_58 (env : ℕ → ℝ) :
    Annotated.value graph env 58 = -Annotated.value graph env 57 := by
  simpa [Instr.value] using Annotated.value_at graph env 58 (.neg 57)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_59 (env : ℕ → ℝ) :
    Annotated.value graph env 59 = Annotated.value graph env 56 + Annotated.value graph env 58 := by
  simpa [Instr.value] using Annotated.value_at graph env 59 (.add 56 58)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_60 (env : ℕ → ℝ) :
    Annotated.value graph env 60 = Annotated.value graph env 52 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 60 (.mul 52 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_61 (env : ℕ → ℝ) :
    Annotated.value graph env 61 = Annotated.value graph env 55 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 61 (.mul 55 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_62 (env : ℕ → ℝ) :
    Annotated.value graph env 62 = Annotated.value graph env 60 + Annotated.value graph env 61 := by
  simpa [Instr.value] using Annotated.value_at graph env 62 (.add 60 61)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_63 (env : ℕ → ℝ) :
    Annotated.value graph env 63 = Annotated.value graph env 59 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 63 (.mul 59 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_64 (env : ℕ → ℝ) :
    Annotated.value graph env 64 = Annotated.value graph env 62 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 64 (.mul 62 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_65 (env : ℕ → ℝ) :
    Annotated.value graph env 65 = -Annotated.value graph env 64 := by
  simpa [Instr.value] using Annotated.value_at graph env 65 (.neg 64)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_66 (env : ℕ → ℝ) :
    Annotated.value graph env 66 = Annotated.value graph env 63 + Annotated.value graph env 65 := by
  simpa [Instr.value] using Annotated.value_at graph env 66 (.add 63 65)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_67 (env : ℕ → ℝ) :
    Annotated.value graph env 67 = Annotated.value graph env 59 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 67 (.mul 59 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_68 (env : ℕ → ℝ) :
    Annotated.value graph env 68 = Annotated.value graph env 62 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 68 (.mul 62 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_69 (env : ℕ → ℝ) :
    Annotated.value graph env 69 = Annotated.value graph env 67 + Annotated.value graph env 68 := by
  simpa [Instr.value] using Annotated.value_at graph env 69 (.add 67 68)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_70 (env : ℕ → ℝ) :
    Annotated.value graph env 70 = Annotated.value graph env 66 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 70 (.mul 66 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_71 (env : ℕ → ℝ) :
    Annotated.value graph env 71 = Annotated.value graph env 69 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 71 (.mul 69 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_72 (env : ℕ → ℝ) :
    Annotated.value graph env 72 = -Annotated.value graph env 71 := by
  simpa [Instr.value] using Annotated.value_at graph env 72 (.neg 71)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_73 (env : ℕ → ℝ) :
    Annotated.value graph env 73 = Annotated.value graph env 70 + Annotated.value graph env 72 := by
  simpa [Instr.value] using Annotated.value_at graph env 73 (.add 70 72)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_74 (env : ℕ → ℝ) :
    Annotated.value graph env 74 = Annotated.value graph env 66 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 74 (.mul 66 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_75 (env : ℕ → ℝ) :
    Annotated.value graph env 75 = Annotated.value graph env 69 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 75 (.mul 69 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_76 (env : ℕ → ℝ) :
    Annotated.value graph env 76 = Annotated.value graph env 74 + Annotated.value graph env 75 := by
  simpa [Instr.value] using Annotated.value_at graph env 76 (.add 74 75)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_77 (env : ℕ → ℝ) :
    Annotated.value graph env 77 = Annotated.value graph env 73 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 77 (.mul 73 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_78 (env : ℕ → ℝ) :
    Annotated.value graph env 78 = Annotated.value graph env 76 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 78 (.mul 76 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_79 (env : ℕ → ℝ) :
    Annotated.value graph env 79 = -Annotated.value graph env 78 := by
  simpa [Instr.value] using Annotated.value_at graph env 79 (.neg 78)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_80 (env : ℕ → ℝ) :
    Annotated.value graph env 80 = Annotated.value graph env 77 + Annotated.value graph env 79 := by
  simpa [Instr.value] using Annotated.value_at graph env 80 (.add 77 79)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_81 (env : ℕ → ℝ) :
    Annotated.value graph env 81 = Annotated.value graph env 73 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 81 (.mul 73 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_82 (env : ℕ → ℝ) :
    Annotated.value graph env 82 = Annotated.value graph env 76 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 82 (.mul 76 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_83 (env : ℕ → ℝ) :
    Annotated.value graph env 83 = Annotated.value graph env 81 + Annotated.value graph env 82 := by
  simpa [Instr.value] using Annotated.value_at graph env 83 (.add 81 82)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_84 (env : ℕ → ℝ) :
    Annotated.value graph env 84 = Annotated.value graph env 80 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 84 (.mul 80 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_85 (env : ℕ → ℝ) :
    Annotated.value graph env 85 = Annotated.value graph env 83 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 85 (.mul 83 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_86 (env : ℕ → ℝ) :
    Annotated.value graph env 86 = -Annotated.value graph env 85 := by
  simpa [Instr.value] using Annotated.value_at graph env 86 (.neg 85)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_87 (env : ℕ → ℝ) :
    Annotated.value graph env 87 = Annotated.value graph env 84 + Annotated.value graph env 86 := by
  simpa [Instr.value] using Annotated.value_at graph env 87 (.add 84 86)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_88 (env : ℕ → ℝ) :
    Annotated.value graph env 88 = Annotated.value graph env 80 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 88 (.mul 80 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_89 (env : ℕ → ℝ) :
    Annotated.value graph env 89 = Annotated.value graph env 83 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 89 (.mul 83 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_90 (env : ℕ → ℝ) :
    Annotated.value graph env 90 = Annotated.value graph env 88 + Annotated.value graph env 89 := by
  simpa [Instr.value] using Annotated.value_at graph env 90 (.add 88 89)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_91 (env : ℕ → ℝ) :
    Annotated.value graph env 91 = Annotated.value graph env 87 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 91 (.mul 87 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_92 (env : ℕ → ℝ) :
    Annotated.value graph env 92 = Annotated.value graph env 90 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 92 (.mul 90 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_93 (env : ℕ → ℝ) :
    Annotated.value graph env 93 = -Annotated.value graph env 92 := by
  simpa [Instr.value] using Annotated.value_at graph env 93 (.neg 92)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_94 (env : ℕ → ℝ) :
    Annotated.value graph env 94 = Annotated.value graph env 91 + Annotated.value graph env 93 := by
  simpa [Instr.value] using Annotated.value_at graph env 94 (.add 91 93)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_95 (env : ℕ → ℝ) :
    Annotated.value graph env 95 = Annotated.value graph env 87 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 95 (.mul 87 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_96 (env : ℕ → ℝ) :
    Annotated.value graph env 96 = Annotated.value graph env 90 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 96 (.mul 90 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_97 (env : ℕ → ℝ) :
    Annotated.value graph env 97 = Annotated.value graph env 95 + Annotated.value graph env 96 := by
  simpa [Instr.value] using Annotated.value_at graph env 97 (.add 95 96)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_98 (env : ℕ → ℝ) :
    Annotated.value graph env 98 = Annotated.value graph env 94 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 98 (.mul 94 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_99 (env : ℕ → ℝ) :
    Annotated.value graph env 99 = Annotated.value graph env 97 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 99 (.mul 97 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_100 (env : ℕ → ℝ) :
    Annotated.value graph env 100 = -Annotated.value graph env 99 := by
  simpa [Instr.value] using Annotated.value_at graph env 100 (.neg 99)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_101 (env : ℕ → ℝ) :
    Annotated.value graph env 101 = Annotated.value graph env 98 + Annotated.value graph env 100 := by
  simpa [Instr.value] using Annotated.value_at graph env 101 (.add 98 100)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_102 (env : ℕ → ℝ) :
    Annotated.value graph env 102 = Annotated.value graph env 94 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 102 (.mul 94 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_103 (env : ℕ → ℝ) :
    Annotated.value graph env 103 = Annotated.value graph env 97 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 103 (.mul 97 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_104 (env : ℕ → ℝ) :
    Annotated.value graph env 104 = Annotated.value graph env 102 + Annotated.value graph env 103 := by
  simpa [Instr.value] using Annotated.value_at graph env 104 (.add 102 103)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_105 (env : ℕ → ℝ) :
    Annotated.value graph env 105 = Annotated.value graph env 101 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 105 (.mul 101 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_106 (env : ℕ → ℝ) :
    Annotated.value graph env 106 = Annotated.value graph env 104 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 106 (.mul 104 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_107 (env : ℕ → ℝ) :
    Annotated.value graph env 107 = -Annotated.value graph env 106 := by
  simpa [Instr.value] using Annotated.value_at graph env 107 (.neg 106)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_108 (env : ℕ → ℝ) :
    Annotated.value graph env 108 = Annotated.value graph env 105 + Annotated.value graph env 107 := by
  simpa [Instr.value] using Annotated.value_at graph env 108 (.add 105 107)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_109 (env : ℕ → ℝ) :
    Annotated.value graph env 109 = Annotated.value graph env 101 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 109 (.mul 101 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_110 (env : ℕ → ℝ) :
    Annotated.value graph env 110 = Annotated.value graph env 104 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 110 (.mul 104 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_111 (env : ℕ → ℝ) :
    Annotated.value graph env 111 = Annotated.value graph env 109 + Annotated.value graph env 110 := by
  simpa [Instr.value] using Annotated.value_at graph env 111 (.add 109 110)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_112 (env : ℕ → ℝ) :
    Annotated.value graph env 112 = Annotated.value graph env 108 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 112 (.mul 108 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_113 (env : ℕ → ℝ) :
    Annotated.value graph env 113 = Annotated.value graph env 111 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 113 (.mul 111 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_114 (env : ℕ → ℝ) :
    Annotated.value graph env 114 = -Annotated.value graph env 113 := by
  simpa [Instr.value] using Annotated.value_at graph env 114 (.neg 113)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_115 (env : ℕ → ℝ) :
    Annotated.value graph env 115 = Annotated.value graph env 112 + Annotated.value graph env 114 := by
  simpa [Instr.value] using Annotated.value_at graph env 115 (.add 112 114)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_116 (env : ℕ → ℝ) :
    Annotated.value graph env 116 = Annotated.value graph env 108 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 116 (.mul 108 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_117 (env : ℕ → ℝ) :
    Annotated.value graph env 117 = Annotated.value graph env 111 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 117 (.mul 111 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_118 (env : ℕ → ℝ) :
    Annotated.value graph env 118 = Annotated.value graph env 116 + Annotated.value graph env 117 := by
  simpa [Instr.value] using Annotated.value_at graph env 118 (.add 116 117)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_119 (env : ℕ → ℝ) :
    Annotated.value graph env 119 = Annotated.value graph env 115 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 119 (.mul 115 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_120 (env : ℕ → ℝ) :
    Annotated.value graph env 120 = Annotated.value graph env 118 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 120 (.mul 118 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_121 (env : ℕ → ℝ) :
    Annotated.value graph env 121 = -Annotated.value graph env 120 := by
  simpa [Instr.value] using Annotated.value_at graph env 121 (.neg 120)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_122 (env : ℕ → ℝ) :
    Annotated.value graph env 122 = Annotated.value graph env 119 + Annotated.value graph env 121 := by
  simpa [Instr.value] using Annotated.value_at graph env 122 (.add 119 121)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_123 (env : ℕ → ℝ) :
    Annotated.value graph env 123 = Annotated.value graph env 115 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 123 (.mul 115 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_124 (env : ℕ → ℝ) :
    Annotated.value graph env 124 = Annotated.value graph env 118 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 124 (.mul 118 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_125 (env : ℕ → ℝ) :
    Annotated.value graph env 125 = Annotated.value graph env 123 + Annotated.value graph env 124 := by
  simpa [Instr.value] using Annotated.value_at graph env 125 (.add 123 124)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_126 (env : ℕ → ℝ) :
    Annotated.value graph env 126 = Annotated.value graph env 122 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 126 (.mul 122 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_127 (env : ℕ → ℝ) :
    Annotated.value graph env 127 = Annotated.value graph env 125 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 127 (.mul 125 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_128 (env : ℕ → ℝ) :
    Annotated.value graph env 128 = -Annotated.value graph env 127 := by
  simpa [Instr.value] using Annotated.value_at graph env 128 (.neg 127)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_129 (env : ℕ → ℝ) :
    Annotated.value graph env 129 = Annotated.value graph env 126 + Annotated.value graph env 128 := by
  simpa [Instr.value] using Annotated.value_at graph env 129 (.add 126 128)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_130 (env : ℕ → ℝ) :
    Annotated.value graph env 130 = Annotated.value graph env 122 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 130 (.mul 122 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_131 (env : ℕ → ℝ) :
    Annotated.value graph env 131 = Annotated.value graph env 125 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 131 (.mul 125 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_132 (env : ℕ → ℝ) :
    Annotated.value graph env 132 = Annotated.value graph env 130 + Annotated.value graph env 131 := by
  simpa [Instr.value] using Annotated.value_at graph env 132 (.add 130 131)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_133 (env : ℕ → ℝ) :
    Annotated.value graph env 133 = Annotated.value graph env 129 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 133 (.mul 129 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_134 (env : ℕ → ℝ) :
    Annotated.value graph env 134 = Annotated.value graph env 132 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 134 (.mul 132 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_135 (env : ℕ → ℝ) :
    Annotated.value graph env 135 = -Annotated.value graph env 134 := by
  simpa [Instr.value] using Annotated.value_at graph env 135 (.neg 134)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_136 (env : ℕ → ℝ) :
    Annotated.value graph env 136 = Annotated.value graph env 133 + Annotated.value graph env 135 := by
  simpa [Instr.value] using Annotated.value_at graph env 136 (.add 133 135)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_137 (env : ℕ → ℝ) :
    Annotated.value graph env 137 = Annotated.value graph env 129 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 137 (.mul 129 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_138 (env : ℕ → ℝ) :
    Annotated.value graph env 138 = Annotated.value graph env 132 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 138 (.mul 132 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_139 (env : ℕ → ℝ) :
    Annotated.value graph env 139 = Annotated.value graph env 137 + Annotated.value graph env 138 := by
  simpa [Instr.value] using Annotated.value_at graph env 139 (.add 137 138)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_140 (env : ℕ → ℝ) :
    Annotated.value graph env 140 = Annotated.value graph env 136 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 140 (.mul 136 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_141 (env : ℕ → ℝ) :
    Annotated.value graph env 141 = Annotated.value graph env 139 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 141 (.mul 139 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_142 (env : ℕ → ℝ) :
    Annotated.value graph env 142 = -Annotated.value graph env 141 := by
  simpa [Instr.value] using Annotated.value_at graph env 142 (.neg 141)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_143 (env : ℕ → ℝ) :
    Annotated.value graph env 143 = Annotated.value graph env 140 + Annotated.value graph env 142 := by
  simpa [Instr.value] using Annotated.value_at graph env 143 (.add 140 142)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_144 (env : ℕ → ℝ) :
    Annotated.value graph env 144 = Annotated.value graph env 136 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 144 (.mul 136 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_145 (env : ℕ → ℝ) :
    Annotated.value graph env 145 = Annotated.value graph env 139 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 145 (.mul 139 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_146 (env : ℕ → ℝ) :
    Annotated.value graph env 146 = Annotated.value graph env 144 + Annotated.value graph env 145 := by
  simpa [Instr.value] using Annotated.value_at graph env 146 (.add 144 145)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_147 (env : ℕ → ℝ) :
    Annotated.value graph env 147 = Annotated.value graph env 143 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 147 (.mul 143 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_148 (env : ℕ → ℝ) :
    Annotated.value graph env 148 = Annotated.value graph env 146 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 148 (.mul 146 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_149 (env : ℕ → ℝ) :
    Annotated.value graph env 149 = -Annotated.value graph env 148 := by
  simpa [Instr.value] using Annotated.value_at graph env 149 (.neg 148)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_150 (env : ℕ → ℝ) :
    Annotated.value graph env 150 = Annotated.value graph env 147 + Annotated.value graph env 149 := by
  simpa [Instr.value] using Annotated.value_at graph env 150 (.add 147 149)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_151 (env : ℕ → ℝ) :
    Annotated.value graph env 151 = Annotated.value graph env 143 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 151 (.mul 143 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_152 (env : ℕ → ℝ) :
    Annotated.value graph env 152 = Annotated.value graph env 146 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 152 (.mul 146 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_153 (env : ℕ → ℝ) :
    Annotated.value graph env 153 = Annotated.value graph env 151 + Annotated.value graph env 152 := by
  simpa [Instr.value] using Annotated.value_at graph env 153 (.add 151 152)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_154 (env : ℕ → ℝ) :
    Annotated.value graph env 154 = Annotated.value graph env 150 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 154 (.mul 150 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_155 (env : ℕ → ℝ) :
    Annotated.value graph env 155 = Annotated.value graph env 153 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 155 (.mul 153 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_156 (env : ℕ → ℝ) :
    Annotated.value graph env 156 = -Annotated.value graph env 155 := by
  simpa [Instr.value] using Annotated.value_at graph env 156 (.neg 155)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_157 (env : ℕ → ℝ) :
    Annotated.value graph env 157 = Annotated.value graph env 154 + Annotated.value graph env 156 := by
  simpa [Instr.value] using Annotated.value_at graph env 157 (.add 154 156)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_158 (env : ℕ → ℝ) :
    Annotated.value graph env 158 = Annotated.value graph env 150 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 158 (.mul 150 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_159 (env : ℕ → ℝ) :
    Annotated.value graph env 159 = Annotated.value graph env 153 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 159 (.mul 153 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_160 (env : ℕ → ℝ) :
    Annotated.value graph env 160 = Annotated.value graph env 158 + Annotated.value graph env 159 := by
  simpa [Instr.value] using Annotated.value_at graph env 160 (.add 158 159)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_161 (env : ℕ → ℝ) :
    Annotated.value graph env 161 = Annotated.value graph env 157 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 161 (.mul 157 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_162 (env : ℕ → ℝ) :
    Annotated.value graph env 162 = Annotated.value graph env 160 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 162 (.mul 160 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_163 (env : ℕ → ℝ) :
    Annotated.value graph env 163 = -Annotated.value graph env 162 := by
  simpa [Instr.value] using Annotated.value_at graph env 163 (.neg 162)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_164 (env : ℕ → ℝ) :
    Annotated.value graph env 164 = Annotated.value graph env 161 + Annotated.value graph env 163 := by
  simpa [Instr.value] using Annotated.value_at graph env 164 (.add 161 163)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_165 (env : ℕ → ℝ) :
    Annotated.value graph env 165 = Annotated.value graph env 157 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 165 (.mul 157 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_166 (env : ℕ → ℝ) :
    Annotated.value graph env 166 = Annotated.value graph env 160 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 166 (.mul 160 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_167 (env : ℕ → ℝ) :
    Annotated.value graph env 167 = Annotated.value graph env 165 + Annotated.value graph env 166 := by
  simpa [Instr.value] using Annotated.value_at graph env 167 (.add 165 166)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_168 (env : ℕ → ℝ) :
    Annotated.value graph env 168 = Annotated.value graph env 164 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 168 (.mul 164 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_169 (env : ℕ → ℝ) :
    Annotated.value graph env 169 = Annotated.value graph env 167 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 169 (.mul 167 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_170 (env : ℕ → ℝ) :
    Annotated.value graph env 170 = -Annotated.value graph env 169 := by
  simpa [Instr.value] using Annotated.value_at graph env 170 (.neg 169)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_171 (env : ℕ → ℝ) :
    Annotated.value graph env 171 = Annotated.value graph env 168 + Annotated.value graph env 170 := by
  simpa [Instr.value] using Annotated.value_at graph env 171 (.add 168 170)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_172 (env : ℕ → ℝ) :
    Annotated.value graph env 172 = Annotated.value graph env 164 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 172 (.mul 164 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_173 (env : ℕ → ℝ) :
    Annotated.value graph env 173 = Annotated.value graph env 167 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 173 (.mul 167 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_174 (env : ℕ → ℝ) :
    Annotated.value graph env 174 = Annotated.value graph env 172 + Annotated.value graph env 173 := by
  simpa [Instr.value] using Annotated.value_at graph env 174 (.add 172 173)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_175 (env : ℕ → ℝ) :
    Annotated.value graph env 175 = Annotated.value graph env 171 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 175 (.mul 171 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_176 (env : ℕ → ℝ) :
    Annotated.value graph env 176 = Annotated.value graph env 174 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 176 (.mul 174 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_177 (env : ℕ → ℝ) :
    Annotated.value graph env 177 = -Annotated.value graph env 176 := by
  simpa [Instr.value] using Annotated.value_at graph env 177 (.neg 176)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_178 (env : ℕ → ℝ) :
    Annotated.value graph env 178 = Annotated.value graph env 175 + Annotated.value graph env 177 := by
  simpa [Instr.value] using Annotated.value_at graph env 178 (.add 175 177)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_179 (env : ℕ → ℝ) :
    Annotated.value graph env 179 = Annotated.value graph env 171 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 179 (.mul 171 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_180 (env : ℕ → ℝ) :
    Annotated.value graph env 180 = Annotated.value graph env 174 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 180 (.mul 174 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_181 (env : ℕ → ℝ) :
    Annotated.value graph env 181 = Annotated.value graph env 179 + Annotated.value graph env 180 := by
  simpa [Instr.value] using Annotated.value_at graph env 181 (.add 179 180)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_182 (env : ℕ → ℝ) :
    Annotated.value graph env 182 = Annotated.value graph env 178 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 182 (.mul 178 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_183 (env : ℕ → ℝ) :
    Annotated.value graph env 183 = Annotated.value graph env 181 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 183 (.mul 181 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_184 (env : ℕ → ℝ) :
    Annotated.value graph env 184 = -Annotated.value graph env 183 := by
  simpa [Instr.value] using Annotated.value_at graph env 184 (.neg 183)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_185 (env : ℕ → ℝ) :
    Annotated.value graph env 185 = Annotated.value graph env 182 + Annotated.value graph env 184 := by
  simpa [Instr.value] using Annotated.value_at graph env 185 (.add 182 184)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_186 (env : ℕ → ℝ) :
    Annotated.value graph env 186 = Annotated.value graph env 178 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 186 (.mul 178 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_187 (env : ℕ → ℝ) :
    Annotated.value graph env 187 = Annotated.value graph env 181 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 187 (.mul 181 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_188 (env : ℕ → ℝ) :
    Annotated.value graph env 188 = Annotated.value graph env 186 + Annotated.value graph env 187 := by
  simpa [Instr.value] using Annotated.value_at graph env 188 (.add 186 187)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_189 (env : ℕ → ℝ) :
    Annotated.value graph env 189 = Annotated.value graph env 185 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 189 (.mul 185 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_190 (env : ℕ → ℝ) :
    Annotated.value graph env 190 = Annotated.value graph env 188 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 190 (.mul 188 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_191 (env : ℕ → ℝ) :
    Annotated.value graph env 191 = -Annotated.value graph env 190 := by
  simpa [Instr.value] using Annotated.value_at graph env 191 (.neg 190)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_192 (env : ℕ → ℝ) :
    Annotated.value graph env 192 = Annotated.value graph env 189 + Annotated.value graph env 191 := by
  simpa [Instr.value] using Annotated.value_at graph env 192 (.add 189 191)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_193 (env : ℕ → ℝ) :
    Annotated.value graph env 193 = Annotated.value graph env 185 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 193 (.mul 185 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_194 (env : ℕ → ℝ) :
    Annotated.value graph env 194 = Annotated.value graph env 188 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 194 (.mul 188 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_195 (env : ℕ → ℝ) :
    Annotated.value graph env 195 = Annotated.value graph env 193 + Annotated.value graph env 194 := by
  simpa [Instr.value] using Annotated.value_at graph env 195 (.add 193 194)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_196 (env : ℕ → ℝ) :
    Annotated.value graph env 196 = Annotated.value graph env 192 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 196 (.mul 192 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_197 (env : ℕ → ℝ) :
    Annotated.value graph env 197 = Annotated.value graph env 195 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 197 (.mul 195 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_198 (env : ℕ → ℝ) :
    Annotated.value graph env 198 = -Annotated.value graph env 197 := by
  simpa [Instr.value] using Annotated.value_at graph env 198 (.neg 197)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_199 (env : ℕ → ℝ) :
    Annotated.value graph env 199 = Annotated.value graph env 196 + Annotated.value graph env 198 := by
  simpa [Instr.value] using Annotated.value_at graph env 199 (.add 196 198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_200 (env : ℕ → ℝ) :
    Annotated.value graph env 200 = Annotated.value graph env 192 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 200 (.mul 192 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_201 (env : ℕ → ℝ) :
    Annotated.value graph env 201 = Annotated.value graph env 195 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 201 (.mul 195 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_202 (env : ℕ → ℝ) :
    Annotated.value graph env 202 = Annotated.value graph env 200 + Annotated.value graph env 201 := by
  simpa [Instr.value] using Annotated.value_at graph env 202 (.add 200 201)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_203 (env : ℕ → ℝ) :
    Annotated.value graph env 203 = Annotated.value graph env 199 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 203 (.mul 199 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_204 (env : ℕ → ℝ) :
    Annotated.value graph env 204 = Annotated.value graph env 202 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 204 (.mul 202 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_205 (env : ℕ → ℝ) :
    Annotated.value graph env 205 = -Annotated.value graph env 204 := by
  simpa [Instr.value] using Annotated.value_at graph env 205 (.neg 204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_206 (env : ℕ → ℝ) :
    Annotated.value graph env 206 = Annotated.value graph env 203 + Annotated.value graph env 205 := by
  simpa [Instr.value] using Annotated.value_at graph env 206 (.add 203 205)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_207 (env : ℕ → ℝ) :
    Annotated.value graph env 207 = Annotated.value graph env 199 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 207 (.mul 199 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_208 (env : ℕ → ℝ) :
    Annotated.value graph env 208 = Annotated.value graph env 202 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 208 (.mul 202 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_209 (env : ℕ → ℝ) :
    Annotated.value graph env 209 = Annotated.value graph env 207 + Annotated.value graph env 208 := by
  simpa [Instr.value] using Annotated.value_at graph env 209 (.add 207 208)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_210 (env : ℕ → ℝ) :
    Annotated.value graph env 210 = Annotated.value graph env 206 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 210 (.mul 206 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_211 (env : ℕ → ℝ) :
    Annotated.value graph env 211 = Annotated.value graph env 209 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 211 (.mul 209 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_212 (env : ℕ → ℝ) :
    Annotated.value graph env 212 = -Annotated.value graph env 211 := by
  simpa [Instr.value] using Annotated.value_at graph env 212 (.neg 211)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_213 (env : ℕ → ℝ) :
    Annotated.value graph env 213 = Annotated.value graph env 210 + Annotated.value graph env 212 := by
  simpa [Instr.value] using Annotated.value_at graph env 213 (.add 210 212)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_214 (env : ℕ → ℝ) :
    Annotated.value graph env 214 = Annotated.value graph env 206 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 214 (.mul 206 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_215 (env : ℕ → ℝ) :
    Annotated.value graph env 215 = Annotated.value graph env 209 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 215 (.mul 209 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_216 (env : ℕ → ℝ) :
    Annotated.value graph env 216 = Annotated.value graph env 214 + Annotated.value graph env 215 := by
  simpa [Instr.value] using Annotated.value_at graph env 216 (.add 214 215)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_217 (env : ℕ → ℝ) :
    Annotated.value graph env 217 = Annotated.value graph env 213 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 217 (.mul 213 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_218 (env : ℕ → ℝ) :
    Annotated.value graph env 218 = Annotated.value graph env 216 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 218 (.mul 216 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_219 (env : ℕ → ℝ) :
    Annotated.value graph env 219 = -Annotated.value graph env 218 := by
  simpa [Instr.value] using Annotated.value_at graph env 219 (.neg 218)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_220 (env : ℕ → ℝ) :
    Annotated.value graph env 220 = Annotated.value graph env 217 + Annotated.value graph env 219 := by
  simpa [Instr.value] using Annotated.value_at graph env 220 (.add 217 219)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_221 (env : ℕ → ℝ) :
    Annotated.value graph env 221 = Annotated.value graph env 213 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 221 (.mul 213 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_222 (env : ℕ → ℝ) :
    Annotated.value graph env 222 = Annotated.value graph env 216 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 222 (.mul 216 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_223 (env : ℕ → ℝ) :
    Annotated.value graph env 223 = Annotated.value graph env 221 + Annotated.value graph env 222 := by
  simpa [Instr.value] using Annotated.value_at graph env 223 (.add 221 222)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_224 (env : ℕ → ℝ) :
    Annotated.value graph env 224 = Annotated.value graph env 220 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 224 (.mul 220 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_225 (env : ℕ → ℝ) :
    Annotated.value graph env 225 = Annotated.value graph env 223 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 225 (.mul 223 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_226 (env : ℕ → ℝ) :
    Annotated.value graph env 226 = -Annotated.value graph env 225 := by
  simpa [Instr.value] using Annotated.value_at graph env 226 (.neg 225)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_227 (env : ℕ → ℝ) :
    Annotated.value graph env 227 = Annotated.value graph env 224 + Annotated.value graph env 226 := by
  simpa [Instr.value] using Annotated.value_at graph env 227 (.add 224 226)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_228 (env : ℕ → ℝ) :
    Annotated.value graph env 228 = Annotated.value graph env 220 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 228 (.mul 220 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_229 (env : ℕ → ℝ) :
    Annotated.value graph env 229 = Annotated.value graph env 223 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 229 (.mul 223 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_230 (env : ℕ → ℝ) :
    Annotated.value graph env 230 = Annotated.value graph env 228 + Annotated.value graph env 229 := by
  simpa [Instr.value] using Annotated.value_at graph env 230 (.add 228 229)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_231 (env : ℕ → ℝ) :
    Annotated.value graph env 231 = Annotated.value graph env 227 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 231 (.mul 227 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_232 (env : ℕ → ℝ) :
    Annotated.value graph env 232 = Annotated.value graph env 230 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 232 (.mul 230 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_233 (env : ℕ → ℝ) :
    Annotated.value graph env 233 = -Annotated.value graph env 232 := by
  simpa [Instr.value] using Annotated.value_at graph env 233 (.neg 232)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_234 (env : ℕ → ℝ) :
    Annotated.value graph env 234 = Annotated.value graph env 231 + Annotated.value graph env 233 := by
  simpa [Instr.value] using Annotated.value_at graph env 234 (.add 231 233)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_235 (env : ℕ → ℝ) :
    Annotated.value graph env 235 = Annotated.value graph env 227 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 235 (.mul 227 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_236 (env : ℕ → ℝ) :
    Annotated.value graph env 236 = Annotated.value graph env 230 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 236 (.mul 230 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_237 (env : ℕ → ℝ) :
    Annotated.value graph env 237 = Annotated.value graph env 235 + Annotated.value graph env 236 := by
  simpa [Instr.value] using Annotated.value_at graph env 237 (.add 235 236)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_238 (env : ℕ → ℝ) :
    Annotated.value graph env 238 = Annotated.value graph env 234 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 238 (.mul 234 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_239 (env : ℕ → ℝ) :
    Annotated.value graph env 239 = Annotated.value graph env 237 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 239 (.mul 237 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_240 (env : ℕ → ℝ) :
    Annotated.value graph env 240 = -Annotated.value graph env 239 := by
  simpa [Instr.value] using Annotated.value_at graph env 240 (.neg 239)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_241 (env : ℕ → ℝ) :
    Annotated.value graph env 241 = Annotated.value graph env 238 + Annotated.value graph env 240 := by
  simpa [Instr.value] using Annotated.value_at graph env 241 (.add 238 240)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_242 (env : ℕ → ℝ) :
    Annotated.value graph env 242 = Annotated.value graph env 234 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 242 (.mul 234 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_243 (env : ℕ → ℝ) :
    Annotated.value graph env 243 = Annotated.value graph env 237 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 243 (.mul 237 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_244 (env : ℕ → ℝ) :
    Annotated.value graph env 244 = Annotated.value graph env 242 + Annotated.value graph env 243 := by
  simpa [Instr.value] using Annotated.value_at graph env 244 (.add 242 243)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_245 (env : ℕ → ℝ) :
    Annotated.value graph env 245 = Annotated.value graph env 241 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 245 (.mul 241 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_246 (env : ℕ → ℝ) :
    Annotated.value graph env 246 = Annotated.value graph env 244 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 246 (.mul 244 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_247 (env : ℕ → ℝ) :
    Annotated.value graph env 247 = -Annotated.value graph env 246 := by
  simpa [Instr.value] using Annotated.value_at graph env 247 (.neg 246)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_248 (env : ℕ → ℝ) :
    Annotated.value graph env 248 = Annotated.value graph env 245 + Annotated.value graph env 247 := by
  simpa [Instr.value] using Annotated.value_at graph env 248 (.add 245 247)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_249 (env : ℕ → ℝ) :
    Annotated.value graph env 249 = Annotated.value graph env 241 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 249 (.mul 241 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_250 (env : ℕ → ℝ) :
    Annotated.value graph env 250 = Annotated.value graph env 244 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 250 (.mul 244 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_251 (env : ℕ → ℝ) :
    Annotated.value graph env 251 = Annotated.value graph env 249 + Annotated.value graph env 250 := by
  simpa [Instr.value] using Annotated.value_at graph env 251 (.add 249 250)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_252 (env : ℕ → ℝ) :
    Annotated.value graph env 252 = Annotated.value graph env 248 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 252 (.mul 248 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_253 (env : ℕ → ℝ) :
    Annotated.value graph env 253 = Annotated.value graph env 251 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 253 (.mul 251 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_254 (env : ℕ → ℝ) :
    Annotated.value graph env 254 = -Annotated.value graph env 253 := by
  simpa [Instr.value] using Annotated.value_at graph env 254 (.neg 253)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_255 (env : ℕ → ℝ) :
    Annotated.value graph env 255 = Annotated.value graph env 252 + Annotated.value graph env 254 := by
  simpa [Instr.value] using Annotated.value_at graph env 255 (.add 252 254)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_256 (env : ℕ → ℝ) :
    Annotated.value graph env 256 = Annotated.value graph env 248 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 256 (.mul 248 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_257 (env : ℕ → ℝ) :
    Annotated.value graph env 257 = Annotated.value graph env 251 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 257 (.mul 251 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_258 (env : ℕ → ℝ) :
    Annotated.value graph env 258 = Annotated.value graph env 256 + Annotated.value graph env 257 := by
  simpa [Instr.value] using Annotated.value_at graph env 258 (.add 256 257)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_259 (env : ℕ → ℝ) :
    Annotated.value graph env 259 = Annotated.value graph env 255 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 259 (.mul 255 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_260 (env : ℕ → ℝ) :
    Annotated.value graph env 260 = Annotated.value graph env 258 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 260 (.mul 258 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_261 (env : ℕ → ℝ) :
    Annotated.value graph env 261 = -Annotated.value graph env 260 := by
  simpa [Instr.value] using Annotated.value_at graph env 261 (.neg 260)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_262 (env : ℕ → ℝ) :
    Annotated.value graph env 262 = Annotated.value graph env 259 + Annotated.value graph env 261 := by
  simpa [Instr.value] using Annotated.value_at graph env 262 (.add 259 261)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_263 (env : ℕ → ℝ) :
    Annotated.value graph env 263 = Annotated.value graph env 255 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 263 (.mul 255 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_264 (env : ℕ → ℝ) :
    Annotated.value graph env 264 = Annotated.value graph env 258 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 264 (.mul 258 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_265 (env : ℕ → ℝ) :
    Annotated.value graph env 265 = Annotated.value graph env 263 + Annotated.value graph env 264 := by
  simpa [Instr.value] using Annotated.value_at graph env 265 (.add 263 264)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_266 (env : ℕ → ℝ) :
    Annotated.value graph env 266 = Annotated.value graph env 262 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 266 (.mul 262 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_267 (env : ℕ → ℝ) :
    Annotated.value graph env 267 = Annotated.value graph env 265 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 267 (.mul 265 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_268 (env : ℕ → ℝ) :
    Annotated.value graph env 268 = -Annotated.value graph env 267 := by
  simpa [Instr.value] using Annotated.value_at graph env 268 (.neg 267)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_269 (env : ℕ → ℝ) :
    Annotated.value graph env 269 = Annotated.value graph env 266 + Annotated.value graph env 268 := by
  simpa [Instr.value] using Annotated.value_at graph env 269 (.add 266 268)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_270 (env : ℕ → ℝ) :
    Annotated.value graph env 270 = Annotated.value graph env 262 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 270 (.mul 262 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_271 (env : ℕ → ℝ) :
    Annotated.value graph env 271 = Annotated.value graph env 265 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 271 (.mul 265 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_272 (env : ℕ → ℝ) :
    Annotated.value graph env 272 = Annotated.value graph env 270 + Annotated.value graph env 271 := by
  simpa [Instr.value] using Annotated.value_at graph env 272 (.add 270 271)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_273 (env : ℕ → ℝ) :
    Annotated.value graph env 273 = Annotated.value graph env 269 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 273 (.mul 269 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_274 (env : ℕ → ℝ) :
    Annotated.value graph env 274 = Annotated.value graph env 272 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 274 (.mul 272 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_275 (env : ℕ → ℝ) :
    Annotated.value graph env 275 = -Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 275 (.neg 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_276 (env : ℕ → ℝ) :
    Annotated.value graph env 276 = Annotated.value graph env 273 + Annotated.value graph env 275 := by
  simpa [Instr.value] using Annotated.value_at graph env 276 (.add 273 275)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_277 (env : ℕ → ℝ) :
    Annotated.value graph env 277 = Annotated.value graph env 269 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 277 (.mul 269 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_278 (env : ℕ → ℝ) :
    Annotated.value graph env 278 = Annotated.value graph env 272 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 278 (.mul 272 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_279 (env : ℕ → ℝ) :
    Annotated.value graph env 279 = Annotated.value graph env 277 + Annotated.value graph env 278 := by
  simpa [Instr.value] using Annotated.value_at graph env 279 (.add 277 278)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_280 (env : ℕ → ℝ) :
    Annotated.value graph env 280 = Annotated.value graph env 276 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 280 (.mul 276 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_281 (env : ℕ → ℝ) :
    Annotated.value graph env 281 = Annotated.value graph env 279 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 281 (.mul 279 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_282 (env : ℕ → ℝ) :
    Annotated.value graph env 282 = -Annotated.value graph env 281 := by
  simpa [Instr.value] using Annotated.value_at graph env 282 (.neg 281)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_283 (env : ℕ → ℝ) :
    Annotated.value graph env 283 = Annotated.value graph env 280 + Annotated.value graph env 282 := by
  simpa [Instr.value] using Annotated.value_at graph env 283 (.add 280 282)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_284 (env : ℕ → ℝ) :
    Annotated.value graph env 284 = Annotated.value graph env 276 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 284 (.mul 276 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_285 (env : ℕ → ℝ) :
    Annotated.value graph env 285 = Annotated.value graph env 279 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 285 (.mul 279 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_286 (env : ℕ → ℝ) :
    Annotated.value graph env 286 = Annotated.value graph env 284 + Annotated.value graph env 285 := by
  simpa [Instr.value] using Annotated.value_at graph env 286 (.add 284 285)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_287 (env : ℕ → ℝ) :
    Annotated.value graph env 287 = Annotated.value graph env 283 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 287 (.mul 283 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_288 (env : ℕ → ℝ) :
    Annotated.value graph env 288 = Annotated.value graph env 286 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 288 (.mul 286 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_289 (env : ℕ → ℝ) :
    Annotated.value graph env 289 = -Annotated.value graph env 288 := by
  simpa [Instr.value] using Annotated.value_at graph env 289 (.neg 288)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_290 (env : ℕ → ℝ) :
    Annotated.value graph env 290 = Annotated.value graph env 287 + Annotated.value graph env 289 := by
  simpa [Instr.value] using Annotated.value_at graph env 290 (.add 287 289)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_291 (env : ℕ → ℝ) :
    Annotated.value graph env 291 = Annotated.value graph env 283 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 291 (.mul 283 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_292 (env : ℕ → ℝ) :
    Annotated.value graph env 292 = Annotated.value graph env 286 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 292 (.mul 286 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_293 (env : ℕ → ℝ) :
    Annotated.value graph env 293 = Annotated.value graph env 291 + Annotated.value graph env 292 := by
  simpa [Instr.value] using Annotated.value_at graph env 293 (.add 291 292)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_294 (env : ℕ → ℝ) :
    Annotated.value graph env 294 = Annotated.value graph env 290 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 294 (.mul 290 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_295 (env : ℕ → ℝ) :
    Annotated.value graph env 295 = Annotated.value graph env 293 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 295 (.mul 293 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_296 (env : ℕ → ℝ) :
    Annotated.value graph env 296 = -Annotated.value graph env 295 := by
  simpa [Instr.value] using Annotated.value_at graph env 296 (.neg 295)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_297 (env : ℕ → ℝ) :
    Annotated.value graph env 297 = Annotated.value graph env 294 + Annotated.value graph env 296 := by
  simpa [Instr.value] using Annotated.value_at graph env 297 (.add 294 296)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_298 (env : ℕ → ℝ) :
    Annotated.value graph env 298 = Annotated.value graph env 290 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 298 (.mul 290 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_299 (env : ℕ → ℝ) :
    Annotated.value graph env 299 = Annotated.value graph env 293 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 299 (.mul 293 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_300 (env : ℕ → ℝ) :
    Annotated.value graph env 300 = Annotated.value graph env 298 + Annotated.value graph env 299 := by
  simpa [Instr.value] using Annotated.value_at graph env 300 (.add 298 299)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_301 (env : ℕ → ℝ) :
    Annotated.value graph env 301 = Annotated.value graph env 297 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 301 (.mul 297 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_302 (env : ℕ → ℝ) :
    Annotated.value graph env 302 = Annotated.value graph env 300 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 302 (.mul 300 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_303 (env : ℕ → ℝ) :
    Annotated.value graph env 303 = -Annotated.value graph env 302 := by
  simpa [Instr.value] using Annotated.value_at graph env 303 (.neg 302)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_304 (env : ℕ → ℝ) :
    Annotated.value graph env 304 = Annotated.value graph env 301 + Annotated.value graph env 303 := by
  simpa [Instr.value] using Annotated.value_at graph env 304 (.add 301 303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_305 (env : ℕ → ℝ) :
    Annotated.value graph env 305 = Annotated.value graph env 297 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 305 (.mul 297 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_306 (env : ℕ → ℝ) :
    Annotated.value graph env 306 = Annotated.value graph env 300 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 306 (.mul 300 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_307 (env : ℕ → ℝ) :
    Annotated.value graph env 307 = Annotated.value graph env 305 + Annotated.value graph env 306 := by
  simpa [Instr.value] using Annotated.value_at graph env 307 (.add 305 306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_308 (env : ℕ → ℝ) :
    Annotated.value graph env 308 = Annotated.value graph env 304 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 308 (.mul 304 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_309 (env : ℕ → ℝ) :
    Annotated.value graph env 309 = Annotated.value graph env 307 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 309 (.mul 307 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_310 (env : ℕ → ℝ) :
    Annotated.value graph env 310 = -Annotated.value graph env 309 := by
  simpa [Instr.value] using Annotated.value_at graph env 310 (.neg 309)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_311 (env : ℕ → ℝ) :
    Annotated.value graph env 311 = Annotated.value graph env 308 + Annotated.value graph env 310 := by
  simpa [Instr.value] using Annotated.value_at graph env 311 (.add 308 310)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_312 (env : ℕ → ℝ) :
    Annotated.value graph env 312 = Annotated.value graph env 304 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 312 (.mul 304 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_313 (env : ℕ → ℝ) :
    Annotated.value graph env 313 = Annotated.value graph env 307 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 313 (.mul 307 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_314 (env : ℕ → ℝ) :
    Annotated.value graph env 314 = Annotated.value graph env 312 + Annotated.value graph env 313 := by
  simpa [Instr.value] using Annotated.value_at graph env 314 (.add 312 313)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_315 (env : ℕ → ℝ) :
    Annotated.value graph env 315 = Annotated.value graph env 311 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 315 (.mul 311 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_316 (env : ℕ → ℝ) :
    Annotated.value graph env 316 = Annotated.value graph env 314 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 316 (.mul 314 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_317 (env : ℕ → ℝ) :
    Annotated.value graph env 317 = -Annotated.value graph env 316 := by
  simpa [Instr.value] using Annotated.value_at graph env 317 (.neg 316)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_318 (env : ℕ → ℝ) :
    Annotated.value graph env 318 = Annotated.value graph env 315 + Annotated.value graph env 317 := by
  simpa [Instr.value] using Annotated.value_at graph env 318 (.add 315 317)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_319 (env : ℕ → ℝ) :
    Annotated.value graph env 319 = Annotated.value graph env 311 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 319 (.mul 311 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_320 (env : ℕ → ℝ) :
    Annotated.value graph env 320 = Annotated.value graph env 314 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 320 (.mul 314 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_321 (env : ℕ → ℝ) :
    Annotated.value graph env 321 = Annotated.value graph env 319 + Annotated.value graph env 320 := by
  simpa [Instr.value] using Annotated.value_at graph env 321 (.add 319 320)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_322 (env : ℕ → ℝ) :
    Annotated.value graph env 322 = Annotated.value graph env 318 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 322 (.mul 318 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_323 (env : ℕ → ℝ) :
    Annotated.value graph env 323 = Annotated.value graph env 321 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 323 (.mul 321 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_324 (env : ℕ → ℝ) :
    Annotated.value graph env 324 = -Annotated.value graph env 323 := by
  simpa [Instr.value] using Annotated.value_at graph env 324 (.neg 323)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_325 (env : ℕ → ℝ) :
    Annotated.value graph env 325 = Annotated.value graph env 322 + Annotated.value graph env 324 := by
  simpa [Instr.value] using Annotated.value_at graph env 325 (.add 322 324)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_326 (env : ℕ → ℝ) :
    Annotated.value graph env 326 = Annotated.value graph env 318 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 326 (.mul 318 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_327 (env : ℕ → ℝ) :
    Annotated.value graph env 327 = Annotated.value graph env 321 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 327 (.mul 321 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_328 (env : ℕ → ℝ) :
    Annotated.value graph env 328 = Annotated.value graph env 326 + Annotated.value graph env 327 := by
  simpa [Instr.value] using Annotated.value_at graph env 328 (.add 326 327)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_329 (env : ℕ → ℝ) :
    Annotated.value graph env 329 = Annotated.value graph env 325 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 329 (.mul 325 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_330 (env : ℕ → ℝ) :
    Annotated.value graph env 330 = Annotated.value graph env 328 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 330 (.mul 328 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_331 (env : ℕ → ℝ) :
    Annotated.value graph env 331 = -Annotated.value graph env 330 := by
  simpa [Instr.value] using Annotated.value_at graph env 331 (.neg 330)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_332 (env : ℕ → ℝ) :
    Annotated.value graph env 332 = Annotated.value graph env 329 + Annotated.value graph env 331 := by
  simpa [Instr.value] using Annotated.value_at graph env 332 (.add 329 331)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_333 (env : ℕ → ℝ) :
    Annotated.value graph env 333 = Annotated.value graph env 325 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 333 (.mul 325 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_334 (env : ℕ → ℝ) :
    Annotated.value graph env 334 = Annotated.value graph env 328 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 334 (.mul 328 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_335 (env : ℕ → ℝ) :
    Annotated.value graph env 335 = Annotated.value graph env 333 + Annotated.value graph env 334 := by
  simpa [Instr.value] using Annotated.value_at graph env 335 (.add 333 334)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_336 (env : ℕ → ℝ) :
    Annotated.value graph env 336 = Annotated.value graph env 332 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 336 (.mul 332 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_337 (env : ℕ → ℝ) :
    Annotated.value graph env 337 = Annotated.value graph env 335 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 337 (.mul 335 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_338 (env : ℕ → ℝ) :
    Annotated.value graph env 338 = -Annotated.value graph env 337 := by
  simpa [Instr.value] using Annotated.value_at graph env 338 (.neg 337)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_339 (env : ℕ → ℝ) :
    Annotated.value graph env 339 = Annotated.value graph env 336 + Annotated.value graph env 338 := by
  simpa [Instr.value] using Annotated.value_at graph env 339 (.add 336 338)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_340 (env : ℕ → ℝ) :
    Annotated.value graph env 340 = Annotated.value graph env 332 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 340 (.mul 332 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_341 (env : ℕ → ℝ) :
    Annotated.value graph env 341 = Annotated.value graph env 335 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 341 (.mul 335 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_342 (env : ℕ → ℝ) :
    Annotated.value graph env 342 = Annotated.value graph env 340 + Annotated.value graph env 341 := by
  simpa [Instr.value] using Annotated.value_at graph env 342 (.add 340 341)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_343 (env : ℕ → ℝ) :
    Annotated.value graph env 343 = Annotated.value graph env 339 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 343 (.mul 339 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_344 (env : ℕ → ℝ) :
    Annotated.value graph env 344 = Annotated.value graph env 342 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 344 (.mul 342 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_345 (env : ℕ → ℝ) :
    Annotated.value graph env 345 = -Annotated.value graph env 344 := by
  simpa [Instr.value] using Annotated.value_at graph env 345 (.neg 344)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_346 (env : ℕ → ℝ) :
    Annotated.value graph env 346 = Annotated.value graph env 343 + Annotated.value graph env 345 := by
  simpa [Instr.value] using Annotated.value_at graph env 346 (.add 343 345)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_347 (env : ℕ → ℝ) :
    Annotated.value graph env 347 = Annotated.value graph env 339 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 347 (.mul 339 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_348 (env : ℕ → ℝ) :
    Annotated.value graph env 348 = Annotated.value graph env 342 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 348 (.mul 342 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_349 (env : ℕ → ℝ) :
    Annotated.value graph env 349 = Annotated.value graph env 347 + Annotated.value graph env 348 := by
  simpa [Instr.value] using Annotated.value_at graph env 349 (.add 347 348)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_350 (env : ℕ → ℝ) :
    Annotated.value graph env 350 = Annotated.value graph env 346 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 350 (.mul 346 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_351 (env : ℕ → ℝ) :
    Annotated.value graph env 351 = Annotated.value graph env 349 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 351 (.mul 349 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_352 (env : ℕ → ℝ) :
    Annotated.value graph env 352 = -Annotated.value graph env 351 := by
  simpa [Instr.value] using Annotated.value_at graph env 352 (.neg 351)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_353 (env : ℕ → ℝ) :
    Annotated.value graph env 353 = Annotated.value graph env 350 + Annotated.value graph env 352 := by
  simpa [Instr.value] using Annotated.value_at graph env 353 (.add 350 352)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_354 (env : ℕ → ℝ) :
    Annotated.value graph env 354 = Annotated.value graph env 346 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 354 (.mul 346 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_355 (env : ℕ → ℝ) :
    Annotated.value graph env 355 = Annotated.value graph env 349 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 355 (.mul 349 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_356 (env : ℕ → ℝ) :
    Annotated.value graph env 356 = Annotated.value graph env 354 + Annotated.value graph env 355 := by
  simpa [Instr.value] using Annotated.value_at graph env 356 (.add 354 355)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_357 (env : ℕ → ℝ) :
    Annotated.value graph env 357 = Annotated.value graph env 353 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 357 (.mul 353 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_358 (env : ℕ → ℝ) :
    Annotated.value graph env 358 = Annotated.value graph env 356 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 358 (.mul 356 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_359 (env : ℕ → ℝ) :
    Annotated.value graph env 359 = -Annotated.value graph env 358 := by
  simpa [Instr.value] using Annotated.value_at graph env 359 (.neg 358)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_360 (env : ℕ → ℝ) :
    Annotated.value graph env 360 = Annotated.value graph env 357 + Annotated.value graph env 359 := by
  simpa [Instr.value] using Annotated.value_at graph env 360 (.add 357 359)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_361 (env : ℕ → ℝ) :
    Annotated.value graph env 361 = Annotated.value graph env 353 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 361 (.mul 353 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_362 (env : ℕ → ℝ) :
    Annotated.value graph env 362 = Annotated.value graph env 356 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 362 (.mul 356 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_363 (env : ℕ → ℝ) :
    Annotated.value graph env 363 = Annotated.value graph env 361 + Annotated.value graph env 362 := by
  simpa [Instr.value] using Annotated.value_at graph env 363 (.add 361 362)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_364 (env : ℕ → ℝ) :
    Annotated.value graph env 364 = Annotated.value graph env 360 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 364 (.mul 360 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_365 (env : ℕ → ℝ) :
    Annotated.value graph env 365 = Annotated.value graph env 363 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 365 (.mul 363 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_366 (env : ℕ → ℝ) :
    Annotated.value graph env 366 = -Annotated.value graph env 365 := by
  simpa [Instr.value] using Annotated.value_at graph env 366 (.neg 365)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_367 (env : ℕ → ℝ) :
    Annotated.value graph env 367 = Annotated.value graph env 364 + Annotated.value graph env 366 := by
  simpa [Instr.value] using Annotated.value_at graph env 367 (.add 364 366)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_368 (env : ℕ → ℝ) :
    Annotated.value graph env 368 = Annotated.value graph env 360 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 368 (.mul 360 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_369 (env : ℕ → ℝ) :
    Annotated.value graph env 369 = Annotated.value graph env 363 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 369 (.mul 363 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_370 (env : ℕ → ℝ) :
    Annotated.value graph env 370 = Annotated.value graph env 368 + Annotated.value graph env 369 := by
  simpa [Instr.value] using Annotated.value_at graph env 370 (.add 368 369)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_371 (env : ℕ → ℝ) :
    Annotated.value graph env 371 = Annotated.value graph env 367 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 371 (.mul 367 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_372 (env : ℕ → ℝ) :
    Annotated.value graph env 372 = Annotated.value graph env 370 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 372 (.mul 370 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_373 (env : ℕ → ℝ) :
    Annotated.value graph env 373 = -Annotated.value graph env 372 := by
  simpa [Instr.value] using Annotated.value_at graph env 373 (.neg 372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_374 (env : ℕ → ℝ) :
    Annotated.value graph env 374 = Annotated.value graph env 371 + Annotated.value graph env 373 := by
  simpa [Instr.value] using Annotated.value_at graph env 374 (.add 371 373)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_375 (env : ℕ → ℝ) :
    Annotated.value graph env 375 = Annotated.value graph env 367 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 375 (.mul 367 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_376 (env : ℕ → ℝ) :
    Annotated.value graph env 376 = Annotated.value graph env 370 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 376 (.mul 370 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_377 (env : ℕ → ℝ) :
    Annotated.value graph env 377 = Annotated.value graph env 375 + Annotated.value graph env 376 := by
  simpa [Instr.value] using Annotated.value_at graph env 377 (.add 375 376)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_378 (env : ℕ → ℝ) :
    Annotated.value graph env 378 = Annotated.value graph env 374 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 378 (.mul 374 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_379 (env : ℕ → ℝ) :
    Annotated.value graph env 379 = Annotated.value graph env 377 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 379 (.mul 377 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_380 (env : ℕ → ℝ) :
    Annotated.value graph env 380 = -Annotated.value graph env 379 := by
  simpa [Instr.value] using Annotated.value_at graph env 380 (.neg 379)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_381 (env : ℕ → ℝ) :
    Annotated.value graph env 381 = Annotated.value graph env 378 + Annotated.value graph env 380 := by
  simpa [Instr.value] using Annotated.value_at graph env 381 (.add 378 380)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_382 (env : ℕ → ℝ) :
    Annotated.value graph env 382 = Annotated.value graph env 374 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 382 (.mul 374 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_383 (env : ℕ → ℝ) :
    Annotated.value graph env 383 = Annotated.value graph env 377 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 383 (.mul 377 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_384 (env : ℕ → ℝ) :
    Annotated.value graph env 384 = Annotated.value graph env 382 + Annotated.value graph env 383 := by
  simpa [Instr.value] using Annotated.value_at graph env 384 (.add 382 383)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_385 (env : ℕ → ℝ) :
    Annotated.value graph env 385 = Annotated.value graph env 381 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 385 (.mul 381 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_386 (env : ℕ → ℝ) :
    Annotated.value graph env 386 = Annotated.value graph env 384 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 386 (.mul 384 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_387 (env : ℕ → ℝ) :
    Annotated.value graph env 387 = -Annotated.value graph env 386 := by
  simpa [Instr.value] using Annotated.value_at graph env 387 (.neg 386)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_388 (env : ℕ → ℝ) :
    Annotated.value graph env 388 = Annotated.value graph env 385 + Annotated.value graph env 387 := by
  simpa [Instr.value] using Annotated.value_at graph env 388 (.add 385 387)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_389 (env : ℕ → ℝ) :
    Annotated.value graph env 389 = Annotated.value graph env 381 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 389 (.mul 381 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_390 (env : ℕ → ℝ) :
    Annotated.value graph env 390 = Annotated.value graph env 384 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 390 (.mul 384 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_391 (env : ℕ → ℝ) :
    Annotated.value graph env 391 = Annotated.value graph env 389 + Annotated.value graph env 390 := by
  simpa [Instr.value] using Annotated.value_at graph env 391 (.add 389 390)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_392 (env : ℕ → ℝ) :
    Annotated.value graph env 392 = Annotated.value graph env 388 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 392 (.mul 388 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_393 (env : ℕ → ℝ) :
    Annotated.value graph env 393 = Annotated.value graph env 391 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 393 (.mul 391 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_394 (env : ℕ → ℝ) :
    Annotated.value graph env 394 = -Annotated.value graph env 393 := by
  simpa [Instr.value] using Annotated.value_at graph env 394 (.neg 393)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_395 (env : ℕ → ℝ) :
    Annotated.value graph env 395 = Annotated.value graph env 392 + Annotated.value graph env 394 := by
  simpa [Instr.value] using Annotated.value_at graph env 395 (.add 392 394)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_396 (env : ℕ → ℝ) :
    Annotated.value graph env 396 = Annotated.value graph env 388 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 396 (.mul 388 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_397 (env : ℕ → ℝ) :
    Annotated.value graph env 397 = Annotated.value graph env 391 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 397 (.mul 391 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_398 (env : ℕ → ℝ) :
    Annotated.value graph env 398 = Annotated.value graph env 396 + Annotated.value graph env 397 := by
  simpa [Instr.value] using Annotated.value_at graph env 398 (.add 396 397)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_399 (env : ℕ → ℝ) :
    Annotated.value graph env 399 = Annotated.value graph env 395 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 399 (.mul 395 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_400 (env : ℕ → ℝ) :
    Annotated.value graph env 400 = Annotated.value graph env 398 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 400 (.mul 398 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_401 (env : ℕ → ℝ) :
    Annotated.value graph env 401 = -Annotated.value graph env 400 := by
  simpa [Instr.value] using Annotated.value_at graph env 401 (.neg 400)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_402 (env : ℕ → ℝ) :
    Annotated.value graph env 402 = Annotated.value graph env 399 + Annotated.value graph env 401 := by
  simpa [Instr.value] using Annotated.value_at graph env 402 (.add 399 401)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_403 (env : ℕ → ℝ) :
    Annotated.value graph env 403 = Annotated.value graph env 395 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 403 (.mul 395 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_404 (env : ℕ → ℝ) :
    Annotated.value graph env 404 = Annotated.value graph env 398 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 404 (.mul 398 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_405 (env : ℕ → ℝ) :
    Annotated.value graph env 405 = Annotated.value graph env 403 + Annotated.value graph env 404 := by
  simpa [Instr.value] using Annotated.value_at graph env 405 (.add 403 404)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_406 (env : ℕ → ℝ) :
    Annotated.value graph env 406 = Annotated.value graph env 402 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 406 (.mul 402 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_407 (env : ℕ → ℝ) :
    Annotated.value graph env 407 = Annotated.value graph env 405 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 407 (.mul 405 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_408 (env : ℕ → ℝ) :
    Annotated.value graph env 408 = -Annotated.value graph env 407 := by
  simpa [Instr.value] using Annotated.value_at graph env 408 (.neg 407)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_409 (env : ℕ → ℝ) :
    Annotated.value graph env 409 = Annotated.value graph env 406 + Annotated.value graph env 408 := by
  simpa [Instr.value] using Annotated.value_at graph env 409 (.add 406 408)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_410 (env : ℕ → ℝ) :
    Annotated.value graph env 410 = Annotated.value graph env 402 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 410 (.mul 402 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_411 (env : ℕ → ℝ) :
    Annotated.value graph env 411 = Annotated.value graph env 405 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 411 (.mul 405 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_412 (env : ℕ → ℝ) :
    Annotated.value graph env 412 = Annotated.value graph env 410 + Annotated.value graph env 411 := by
  simpa [Instr.value] using Annotated.value_at graph env 412 (.add 410 411)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_413 (env : ℕ → ℝ) :
    Annotated.value graph env 413 = Annotated.value graph env 409 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 413 (.mul 409 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_414 (env : ℕ → ℝ) :
    Annotated.value graph env 414 = Annotated.value graph env 412 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 414 (.mul 412 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_415 (env : ℕ → ℝ) :
    Annotated.value graph env 415 = -Annotated.value graph env 414 := by
  simpa [Instr.value] using Annotated.value_at graph env 415 (.neg 414)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_416 (env : ℕ → ℝ) :
    Annotated.value graph env 416 = Annotated.value graph env 413 + Annotated.value graph env 415 := by
  simpa [Instr.value] using Annotated.value_at graph env 416 (.add 413 415)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_417 (env : ℕ → ℝ) :
    Annotated.value graph env 417 = Annotated.value graph env 409 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 417 (.mul 409 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_418 (env : ℕ → ℝ) :
    Annotated.value graph env 418 = Annotated.value graph env 412 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 418 (.mul 412 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_419 (env : ℕ → ℝ) :
    Annotated.value graph env 419 = Annotated.value graph env 417 + Annotated.value graph env 418 := by
  simpa [Instr.value] using Annotated.value_at graph env 419 (.add 417 418)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_420 (env : ℕ → ℝ) :
    Annotated.value graph env 420 = Annotated.value graph env 416 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 420 (.mul 416 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_421 (env : ℕ → ℝ) :
    Annotated.value graph env 421 = Annotated.value graph env 419 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 421 (.mul 419 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_422 (env : ℕ → ℝ) :
    Annotated.value graph env 422 = -Annotated.value graph env 421 := by
  simpa [Instr.value] using Annotated.value_at graph env 422 (.neg 421)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_423 (env : ℕ → ℝ) :
    Annotated.value graph env 423 = Annotated.value graph env 420 + Annotated.value graph env 422 := by
  simpa [Instr.value] using Annotated.value_at graph env 423 (.add 420 422)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_424 (env : ℕ → ℝ) :
    Annotated.value graph env 424 = Annotated.value graph env 416 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 424 (.mul 416 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_425 (env : ℕ → ℝ) :
    Annotated.value graph env 425 = Annotated.value graph env 419 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 425 (.mul 419 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_426 (env : ℕ → ℝ) :
    Annotated.value graph env 426 = Annotated.value graph env 424 + Annotated.value graph env 425 := by
  simpa [Instr.value] using Annotated.value_at graph env 426 (.add 424 425)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_427 (env : ℕ → ℝ) :
    Annotated.value graph env 427 = Annotated.value graph env 423 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 427 (.mul 423 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_428 (env : ℕ → ℝ) :
    Annotated.value graph env 428 = Annotated.value graph env 426 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 428 (.mul 426 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_429 (env : ℕ → ℝ) :
    Annotated.value graph env 429 = -Annotated.value graph env 428 := by
  simpa [Instr.value] using Annotated.value_at graph env 429 (.neg 428)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_430 (env : ℕ → ℝ) :
    Annotated.value graph env 430 = Annotated.value graph env 427 + Annotated.value graph env 429 := by
  simpa [Instr.value] using Annotated.value_at graph env 430 (.add 427 429)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_431 (env : ℕ → ℝ) :
    Annotated.value graph env 431 = Annotated.value graph env 423 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 431 (.mul 423 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_432 (env : ℕ → ℝ) :
    Annotated.value graph env 432 = Annotated.value graph env 426 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 432 (.mul 426 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_433 (env : ℕ → ℝ) :
    Annotated.value graph env 433 = Annotated.value graph env 431 + Annotated.value graph env 432 := by
  simpa [Instr.value] using Annotated.value_at graph env 433 (.add 431 432)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_434 (env : ℕ → ℝ) :
    Annotated.value graph env 434 = Annotated.value graph env 430 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 434 (.mul 430 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_435 (env : ℕ → ℝ) :
    Annotated.value graph env 435 = Annotated.value graph env 433 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 435 (.mul 433 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_436 (env : ℕ → ℝ) :
    Annotated.value graph env 436 = -Annotated.value graph env 435 := by
  simpa [Instr.value] using Annotated.value_at graph env 436 (.neg 435)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_437 (env : ℕ → ℝ) :
    Annotated.value graph env 437 = Annotated.value graph env 434 + Annotated.value graph env 436 := by
  simpa [Instr.value] using Annotated.value_at graph env 437 (.add 434 436)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_438 (env : ℕ → ℝ) :
    Annotated.value graph env 438 = Annotated.value graph env 430 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 438 (.mul 430 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_439 (env : ℕ → ℝ) :
    Annotated.value graph env 439 = Annotated.value graph env 433 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 439 (.mul 433 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_440 (env : ℕ → ℝ) :
    Annotated.value graph env 440 = Annotated.value graph env 438 + Annotated.value graph env 439 := by
  simpa [Instr.value] using Annotated.value_at graph env 440 (.add 438 439)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_441 (env : ℕ → ℝ) :
    Annotated.value graph env 441 = Annotated.value graph env 437 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 441 (.mul 437 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_442 (env : ℕ → ℝ) :
    Annotated.value graph env 442 = Annotated.value graph env 440 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 442 (.mul 440 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_443 (env : ℕ → ℝ) :
    Annotated.value graph env 443 = -Annotated.value graph env 442 := by
  simpa [Instr.value] using Annotated.value_at graph env 443 (.neg 442)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_444 (env : ℕ → ℝ) :
    Annotated.value graph env 444 = Annotated.value graph env 441 + Annotated.value graph env 443 := by
  simpa [Instr.value] using Annotated.value_at graph env 444 (.add 441 443)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_445 (env : ℕ → ℝ) :
    Annotated.value graph env 445 = Annotated.value graph env 437 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 445 (.mul 437 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_446 (env : ℕ → ℝ) :
    Annotated.value graph env 446 = Annotated.value graph env 440 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 446 (.mul 440 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_447 (env : ℕ → ℝ) :
    Annotated.value graph env 447 = Annotated.value graph env 445 + Annotated.value graph env 446 := by
  simpa [Instr.value] using Annotated.value_at graph env 447 (.add 445 446)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_448 (env : ℕ → ℝ) :
    Annotated.value graph env 448 = Annotated.value graph env 444 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 448 (.mul 444 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_449 (env : ℕ → ℝ) :
    Annotated.value graph env 449 = Annotated.value graph env 447 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 449 (.mul 447 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_450 (env : ℕ → ℝ) :
    Annotated.value graph env 450 = -Annotated.value graph env 449 := by
  simpa [Instr.value] using Annotated.value_at graph env 450 (.neg 449)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_451 (env : ℕ → ℝ) :
    Annotated.value graph env 451 = Annotated.value graph env 448 + Annotated.value graph env 450 := by
  simpa [Instr.value] using Annotated.value_at graph env 451 (.add 448 450)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_452 (env : ℕ → ℝ) :
    Annotated.value graph env 452 = Annotated.value graph env 444 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 452 (.mul 444 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_453 (env : ℕ → ℝ) :
    Annotated.value graph env 453 = Annotated.value graph env 447 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 453 (.mul 447 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_454 (env : ℕ → ℝ) :
    Annotated.value graph env 454 = Annotated.value graph env 452 + Annotated.value graph env 453 := by
  simpa [Instr.value] using Annotated.value_at graph env 454 (.add 452 453)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_455 (env : ℕ → ℝ) :
    Annotated.value graph env 455 = Annotated.value graph env 451 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 455 (.mul 451 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_456 (env : ℕ → ℝ) :
    Annotated.value graph env 456 = Annotated.value graph env 454 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 456 (.mul 454 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_457 (env : ℕ → ℝ) :
    Annotated.value graph env 457 = -Annotated.value graph env 456 := by
  simpa [Instr.value] using Annotated.value_at graph env 457 (.neg 456)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_458 (env : ℕ → ℝ) :
    Annotated.value graph env 458 = Annotated.value graph env 455 + Annotated.value graph env 457 := by
  simpa [Instr.value] using Annotated.value_at graph env 458 (.add 455 457)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_459 (env : ℕ → ℝ) :
    Annotated.value graph env 459 = Annotated.value graph env 451 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 459 (.mul 451 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_460 (env : ℕ → ℝ) :
    Annotated.value graph env 460 = Annotated.value graph env 454 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 460 (.mul 454 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_461 (env : ℕ → ℝ) :
    Annotated.value graph env 461 = Annotated.value graph env 459 + Annotated.value graph env 460 := by
  simpa [Instr.value] using Annotated.value_at graph env 461 (.add 459 460)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_462 (env : ℕ → ℝ) :
    Annotated.value graph env 462 = Annotated.value graph env 458 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 462 (.mul 458 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_463 (env : ℕ → ℝ) :
    Annotated.value graph env 463 = Annotated.value graph env 461 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 463 (.mul 461 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_464 (env : ℕ → ℝ) :
    Annotated.value graph env 464 = -Annotated.value graph env 463 := by
  simpa [Instr.value] using Annotated.value_at graph env 464 (.neg 463)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_465 (env : ℕ → ℝ) :
    Annotated.value graph env 465 = Annotated.value graph env 462 + Annotated.value graph env 464 := by
  simpa [Instr.value] using Annotated.value_at graph env 465 (.add 462 464)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_466 (env : ℕ → ℝ) :
    Annotated.value graph env 466 = Annotated.value graph env 458 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 466 (.mul 458 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_467 (env : ℕ → ℝ) :
    Annotated.value graph env 467 = Annotated.value graph env 461 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 467 (.mul 461 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_468 (env : ℕ → ℝ) :
    Annotated.value graph env 468 = Annotated.value graph env 466 + Annotated.value graph env 467 := by
  simpa [Instr.value] using Annotated.value_at graph env 468 (.add 466 467)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_469 (env : ℕ → ℝ) :
    Annotated.value graph env 469 = Annotated.value graph env 465 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 469 (.mul 465 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_470 (env : ℕ → ℝ) :
    Annotated.value graph env 470 = Annotated.value graph env 468 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 470 (.mul 468 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_471 (env : ℕ → ℝ) :
    Annotated.value graph env 471 = -Annotated.value graph env 470 := by
  simpa [Instr.value] using Annotated.value_at graph env 471 (.neg 470)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_472 (env : ℕ → ℝ) :
    Annotated.value graph env 472 = Annotated.value graph env 469 + Annotated.value graph env 471 := by
  simpa [Instr.value] using Annotated.value_at graph env 472 (.add 469 471)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_473 (env : ℕ → ℝ) :
    Annotated.value graph env 473 = Annotated.value graph env 465 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 473 (.mul 465 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_474 (env : ℕ → ℝ) :
    Annotated.value graph env 474 = Annotated.value graph env 468 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 474 (.mul 468 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_475 (env : ℕ → ℝ) :
    Annotated.value graph env 475 = Annotated.value graph env 473 + Annotated.value graph env 474 := by
  simpa [Instr.value] using Annotated.value_at graph env 475 (.add 473 474)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_476 (env : ℕ → ℝ) :
    Annotated.value graph env 476 = Annotated.value graph env 472 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 476 (.mul 472 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_477 (env : ℕ → ℝ) :
    Annotated.value graph env 477 = Annotated.value graph env 475 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 477 (.mul 475 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_478 (env : ℕ → ℝ) :
    Annotated.value graph env 478 = -Annotated.value graph env 477 := by
  simpa [Instr.value] using Annotated.value_at graph env 478 (.neg 477)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_479 (env : ℕ → ℝ) :
    Annotated.value graph env 479 = Annotated.value graph env 476 + Annotated.value graph env 478 := by
  simpa [Instr.value] using Annotated.value_at graph env 479 (.add 476 478)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_480 (env : ℕ → ℝ) :
    Annotated.value graph env 480 = Annotated.value graph env 472 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 480 (.mul 472 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_481 (env : ℕ → ℝ) :
    Annotated.value graph env 481 = Annotated.value graph env 475 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 481 (.mul 475 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_482 (env : ℕ → ℝ) :
    Annotated.value graph env 482 = Annotated.value graph env 480 + Annotated.value graph env 481 := by
  simpa [Instr.value] using Annotated.value_at graph env 482 (.add 480 481)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_483 (env : ℕ → ℝ) :
    Annotated.value graph env 483 = Annotated.value graph env 479 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 483 (.mul 479 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_484 (env : ℕ → ℝ) :
    Annotated.value graph env 484 = Annotated.value graph env 482 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 484 (.mul 482 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_485 (env : ℕ → ℝ) :
    Annotated.value graph env 485 = -Annotated.value graph env 484 := by
  simpa [Instr.value] using Annotated.value_at graph env 485 (.neg 484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_486 (env : ℕ → ℝ) :
    Annotated.value graph env 486 = Annotated.value graph env 483 + Annotated.value graph env 485 := by
  simpa [Instr.value] using Annotated.value_at graph env 486 (.add 483 485)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_487 (env : ℕ → ℝ) :
    Annotated.value graph env 487 = Annotated.value graph env 479 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 487 (.mul 479 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_488 (env : ℕ → ℝ) :
    Annotated.value graph env 488 = Annotated.value graph env 482 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 488 (.mul 482 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_489 (env : ℕ → ℝ) :
    Annotated.value graph env 489 = Annotated.value graph env 487 + Annotated.value graph env 488 := by
  simpa [Instr.value] using Annotated.value_at graph env 489 (.add 487 488)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_490 (env : ℕ → ℝ) :
    Annotated.value graph env 490 = Annotated.value graph env 486 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 490 (.mul 486 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_491 (env : ℕ → ℝ) :
    Annotated.value graph env 491 = Annotated.value graph env 489 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 491 (.mul 489 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_492 (env : ℕ → ℝ) :
    Annotated.value graph env 492 = -Annotated.value graph env 491 := by
  simpa [Instr.value] using Annotated.value_at graph env 492 (.neg 491)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_493 (env : ℕ → ℝ) :
    Annotated.value graph env 493 = Annotated.value graph env 490 + Annotated.value graph env 492 := by
  simpa [Instr.value] using Annotated.value_at graph env 493 (.add 490 492)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_494 (env : ℕ → ℝ) :
    Annotated.value graph env 494 = Annotated.value graph env 486 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 494 (.mul 486 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_495 (env : ℕ → ℝ) :
    Annotated.value graph env 495 = Annotated.value graph env 489 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 495 (.mul 489 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_496 (env : ℕ → ℝ) :
    Annotated.value graph env 496 = Annotated.value graph env 494 + Annotated.value graph env 495 := by
  simpa [Instr.value] using Annotated.value_at graph env 496 (.add 494 495)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_497 (env : ℕ → ℝ) :
    Annotated.value graph env 497 = Annotated.value graph env 493 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 497 (.mul 493 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_498 (env : ℕ → ℝ) :
    Annotated.value graph env 498 = Annotated.value graph env 496 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 498 (.mul 496 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_499 (env : ℕ → ℝ) :
    Annotated.value graph env 499 = -Annotated.value graph env 498 := by
  simpa [Instr.value] using Annotated.value_at graph env 499 (.neg 498)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_500 (env : ℕ → ℝ) :
    Annotated.value graph env 500 = Annotated.value graph env 497 + Annotated.value graph env 499 := by
  simpa [Instr.value] using Annotated.value_at graph env 500 (.add 497 499)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_501 (env : ℕ → ℝ) :
    Annotated.value graph env 501 = Annotated.value graph env 493 * Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 501 (.mul 493 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_502 (env : ℕ → ℝ) :
    Annotated.value graph env 502 = Annotated.value graph env 496 * Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 502 (.mul 496 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_503 (env : ℕ → ℝ) :
    Annotated.value graph env 503 = Annotated.value graph env 501 + Annotated.value graph env 502 := by
  simpa [Instr.value] using Annotated.value_at graph env 503 (.add 501 502)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_504 (env : ℕ → ℝ) :
    Annotated.value graph env 504 = Annotated.value graph env 3 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 504 (.mul 3 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_505 (env : ℕ → ℝ) :
    Annotated.value graph env 505 = Annotated.value graph env 504 + Annotated.value graph env 31 := by
  simpa [Instr.value] using Annotated.value_at graph env 505 (.add 504 31)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_506 (env : ℕ → ℝ) :
    Annotated.value graph env 506 = -Annotated.value graph env 11 := by
  simpa [Instr.value] using Annotated.value_at graph env 506 (.neg 11)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_507 (env : ℕ → ℝ) :
    Annotated.value graph env 507 = Annotated.value graph env 504 + Annotated.value graph env 506 := by
  simpa [Instr.value] using Annotated.value_at graph env 507 (.add 504 506)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_508 (env : ℕ → ℝ) :
    Annotated.value graph env 508 = Annotated.value graph env 507 * Annotated.value graph env 505 := by
  simpa [Instr.value] using Annotated.value_at graph env 508 (.mul 507 505)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_509 (env : ℕ → ℝ) :
    Annotated.value graph env 509 = Annotated.value graph env 508 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 509 (.add 508 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_510 (env : ℕ → ℝ) :
    Annotated.value graph env 510 = Annotated.value graph env 505 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 510 (.mul 505 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_511 (env : ℕ → ℝ) :
    Annotated.value graph env 511 = Annotated.value graph env 507 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 511 (.mul 507 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_512 (env : ℕ → ℝ) :
    Annotated.value graph env 512 = Annotated.value graph env 510 + Annotated.value graph env 511 := by
  simpa [Instr.value] using Annotated.value_at graph env 512 (.add 510 511)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_513 (env : ℕ → ℝ) :
    Annotated.value graph env 513 = -Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 513 (.neg 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_514 (env : ℕ → ℝ) :
    Annotated.value graph env 514 = Annotated.value graph env 512 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 514 (.add 512 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_515 (env : ℕ → ℝ) :
    Annotated.value graph env 515 = (8 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 515 (.integer 8)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_516 (env : ℕ → ℝ) :
    Annotated.value graph env 516 = Annotated.value graph env 14 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 516 (.mul 14 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_517 (env : ℕ → ℝ) :
    Annotated.value graph env 517 = Annotated.value graph env 507 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 517 (.mul 507 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_518 (env : ℕ → ℝ) :
    Annotated.value graph env 518 = Annotated.value graph env 516 + Annotated.value graph env 517 := by
  simpa [Instr.value] using Annotated.value_at graph env 518 (.add 516 517)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_519 (env : ℕ → ℝ) :
    Annotated.value graph env 519 = Annotated.value graph env 518 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 519 (.add 518 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_520 (env : ℕ → ℝ) :
    Annotated.value graph env 520 = Annotated.value graph env 507 * Annotated.value graph env 509 := by
  simpa [Instr.value] using Annotated.value_at graph env 520 (.mul 507 509)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_521 (env : ℕ → ℝ) :
    Annotated.value graph env 521 = -Annotated.value graph env 505 := by
  simpa [Instr.value] using Annotated.value_at graph env 521 (.neg 505)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_522 (env : ℕ → ℝ) :
    Annotated.value graph env 522 = Annotated.value graph env 520 + Annotated.value graph env 521 := by
  simpa [Instr.value] using Annotated.value_at graph env 522 (.add 520 521)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_523 (env : ℕ → ℝ) :
    Annotated.value graph env 523 = Annotated.value graph env 509 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 523 (.mul 509 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_524 (env : ℕ → ℝ) :
    Annotated.value graph env 524 = Annotated.value graph env 507 * Annotated.value graph env 514 := by
  simpa [Instr.value] using Annotated.value_at graph env 524 (.mul 507 514)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_525 (env : ℕ → ℝ) :
    Annotated.value graph env 525 = Annotated.value graph env 523 + Annotated.value graph env 524 := by
  simpa [Instr.value] using Annotated.value_at graph env 525 (.add 523 524)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_526 (env : ℕ → ℝ) :
    Annotated.value graph env 526 = -Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 526 (.neg 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_527 (env : ℕ → ℝ) :
    Annotated.value graph env 527 = Annotated.value graph env 525 + Annotated.value graph env 526 := by
  simpa [Instr.value] using Annotated.value_at graph env 527 (.add 525 526)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_528 (env : ℕ → ℝ) :
    Annotated.value graph env 528 = Annotated.value graph env 514 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 528 (.mul 514 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_529 (env : ℕ → ℝ) :
    Annotated.value graph env 529 = Annotated.value graph env 507 * Annotated.value graph env 519 := by
  simpa [Instr.value] using Annotated.value_at graph env 529 (.mul 507 519)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_530 (env : ℕ → ℝ) :
    Annotated.value graph env 530 = Annotated.value graph env 528 + Annotated.value graph env 529 := by
  simpa [Instr.value] using Annotated.value_at graph env 530 (.add 528 529)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_531 (env : ℕ → ℝ) :
    Annotated.value graph env 531 = Annotated.value graph env 530 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 531 (.add 530 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_532 (env : ℕ → ℝ) :
    Annotated.value graph env 532 = Annotated.value graph env 507 * Annotated.value graph env 522 := by
  simpa [Instr.value] using Annotated.value_at graph env 532 (.mul 507 522)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_533 (env : ℕ → ℝ) :
    Annotated.value graph env 533 = -Annotated.value graph env 509 := by
  simpa [Instr.value] using Annotated.value_at graph env 533 (.neg 509)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_534 (env : ℕ → ℝ) :
    Annotated.value graph env 534 = Annotated.value graph env 532 + Annotated.value graph env 533 := by
  simpa [Instr.value] using Annotated.value_at graph env 534 (.add 532 533)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_535 (env : ℕ → ℝ) :
    Annotated.value graph env 535 = Annotated.value graph env 522 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 535 (.mul 522 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_536 (env : ℕ → ℝ) :
    Annotated.value graph env 536 = Annotated.value graph env 507 * Annotated.value graph env 527 := by
  simpa [Instr.value] using Annotated.value_at graph env 536 (.mul 507 527)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_537 (env : ℕ → ℝ) :
    Annotated.value graph env 537 = Annotated.value graph env 535 + Annotated.value graph env 536 := by
  simpa [Instr.value] using Annotated.value_at graph env 537 (.add 535 536)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_538 (env : ℕ → ℝ) :
    Annotated.value graph env 538 = -Annotated.value graph env 514 := by
  simpa [Instr.value] using Annotated.value_at graph env 538 (.neg 514)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_539 (env : ℕ → ℝ) :
    Annotated.value graph env 539 = Annotated.value graph env 537 + Annotated.value graph env 538 := by
  simpa [Instr.value] using Annotated.value_at graph env 539 (.add 537 538)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_540 (env : ℕ → ℝ) :
    Annotated.value graph env 540 = Annotated.value graph env 527 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 540 (.mul 527 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_541 (env : ℕ → ℝ) :
    Annotated.value graph env 541 = Annotated.value graph env 507 * Annotated.value graph env 531 := by
  simpa [Instr.value] using Annotated.value_at graph env 541 (.mul 507 531)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_542 (env : ℕ → ℝ) :
    Annotated.value graph env 542 = Annotated.value graph env 540 + Annotated.value graph env 541 := by
  simpa [Instr.value] using Annotated.value_at graph env 542 (.add 540 541)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_543 (env : ℕ → ℝ) :
    Annotated.value graph env 543 = -Annotated.value graph env 519 := by
  simpa [Instr.value] using Annotated.value_at graph env 543 (.neg 519)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_544 (env : ℕ → ℝ) :
    Annotated.value graph env 544 = Annotated.value graph env 542 + Annotated.value graph env 543 := by
  simpa [Instr.value] using Annotated.value_at graph env 544 (.add 542 543)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_545 (env : ℕ → ℝ) :
    Annotated.value graph env 545 = Annotated.value graph env 507 * Annotated.value graph env 534 := by
  simpa [Instr.value] using Annotated.value_at graph env 545 (.mul 507 534)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_546 (env : ℕ → ℝ) :
    Annotated.value graph env 546 = -Annotated.value graph env 522 := by
  simpa [Instr.value] using Annotated.value_at graph env 546 (.neg 522)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_547 (env : ℕ → ℝ) :
    Annotated.value graph env 547 = Annotated.value graph env 545 + Annotated.value graph env 546 := by
  simpa [Instr.value] using Annotated.value_at graph env 547 (.add 545 546)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_548 (env : ℕ → ℝ) :
    Annotated.value graph env 548 = Annotated.value graph env 534 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 548 (.mul 534 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_549 (env : ℕ → ℝ) :
    Annotated.value graph env 549 = Annotated.value graph env 507 * Annotated.value graph env 539 := by
  simpa [Instr.value] using Annotated.value_at graph env 549 (.mul 507 539)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_550 (env : ℕ → ℝ) :
    Annotated.value graph env 550 = Annotated.value graph env 548 + Annotated.value graph env 549 := by
  simpa [Instr.value] using Annotated.value_at graph env 550 (.add 548 549)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_551 (env : ℕ → ℝ) :
    Annotated.value graph env 551 = -Annotated.value graph env 527 := by
  simpa [Instr.value] using Annotated.value_at graph env 551 (.neg 527)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_552 (env : ℕ → ℝ) :
    Annotated.value graph env 552 = Annotated.value graph env 550 + Annotated.value graph env 551 := by
  simpa [Instr.value] using Annotated.value_at graph env 552 (.add 550 551)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_553 (env : ℕ → ℝ) :
    Annotated.value graph env 553 = Annotated.value graph env 539 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 553 (.mul 539 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_554 (env : ℕ → ℝ) :
    Annotated.value graph env 554 = Annotated.value graph env 507 * Annotated.value graph env 544 := by
  simpa [Instr.value] using Annotated.value_at graph env 554 (.mul 507 544)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_555 (env : ℕ → ℝ) :
    Annotated.value graph env 555 = Annotated.value graph env 553 + Annotated.value graph env 554 := by
  simpa [Instr.value] using Annotated.value_at graph env 555 (.add 553 554)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_556 (env : ℕ → ℝ) :
    Annotated.value graph env 556 = -Annotated.value graph env 531 := by
  simpa [Instr.value] using Annotated.value_at graph env 556 (.neg 531)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_557 (env : ℕ → ℝ) :
    Annotated.value graph env 557 = Annotated.value graph env 555 + Annotated.value graph env 556 := by
  simpa [Instr.value] using Annotated.value_at graph env 557 (.add 555 556)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_558 (env : ℕ → ℝ) :
    Annotated.value graph env 558 = Annotated.value graph env 507 * Annotated.value graph env 547 := by
  simpa [Instr.value] using Annotated.value_at graph env 558 (.mul 507 547)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_559 (env : ℕ → ℝ) :
    Annotated.value graph env 559 = -Annotated.value graph env 534 := by
  simpa [Instr.value] using Annotated.value_at graph env 559 (.neg 534)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_560 (env : ℕ → ℝ) :
    Annotated.value graph env 560 = Annotated.value graph env 558 + Annotated.value graph env 559 := by
  simpa [Instr.value] using Annotated.value_at graph env 560 (.add 558 559)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_561 (env : ℕ → ℝ) :
    Annotated.value graph env 561 = Annotated.value graph env 547 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 561 (.mul 547 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_562 (env : ℕ → ℝ) :
    Annotated.value graph env 562 = Annotated.value graph env 507 * Annotated.value graph env 552 := by
  simpa [Instr.value] using Annotated.value_at graph env 562 (.mul 507 552)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_563 (env : ℕ → ℝ) :
    Annotated.value graph env 563 = Annotated.value graph env 561 + Annotated.value graph env 562 := by
  simpa [Instr.value] using Annotated.value_at graph env 563 (.add 561 562)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_564 (env : ℕ → ℝ) :
    Annotated.value graph env 564 = -Annotated.value graph env 539 := by
  simpa [Instr.value] using Annotated.value_at graph env 564 (.neg 539)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_565 (env : ℕ → ℝ) :
    Annotated.value graph env 565 = Annotated.value graph env 563 + Annotated.value graph env 564 := by
  simpa [Instr.value] using Annotated.value_at graph env 565 (.add 563 564)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_566 (env : ℕ → ℝ) :
    Annotated.value graph env 566 = Annotated.value graph env 552 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 566 (.mul 552 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_567 (env : ℕ → ℝ) :
    Annotated.value graph env 567 = Annotated.value graph env 507 * Annotated.value graph env 557 := by
  simpa [Instr.value] using Annotated.value_at graph env 567 (.mul 507 557)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_568 (env : ℕ → ℝ) :
    Annotated.value graph env 568 = Annotated.value graph env 566 + Annotated.value graph env 567 := by
  simpa [Instr.value] using Annotated.value_at graph env 568 (.add 566 567)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_569 (env : ℕ → ℝ) :
    Annotated.value graph env 569 = -Annotated.value graph env 544 := by
  simpa [Instr.value] using Annotated.value_at graph env 569 (.neg 544)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_570 (env : ℕ → ℝ) :
    Annotated.value graph env 570 = Annotated.value graph env 568 + Annotated.value graph env 569 := by
  simpa [Instr.value] using Annotated.value_at graph env 570 (.add 568 569)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_571 (env : ℕ → ℝ) :
    Annotated.value graph env 571 = Annotated.value graph env 507 * Annotated.value graph env 560 := by
  simpa [Instr.value] using Annotated.value_at graph env 571 (.mul 507 560)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_572 (env : ℕ → ℝ) :
    Annotated.value graph env 572 = -Annotated.value graph env 547 := by
  simpa [Instr.value] using Annotated.value_at graph env 572 (.neg 547)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_573 (env : ℕ → ℝ) :
    Annotated.value graph env 573 = Annotated.value graph env 571 + Annotated.value graph env 572 := by
  simpa [Instr.value] using Annotated.value_at graph env 573 (.add 571 572)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_574 (env : ℕ → ℝ) :
    Annotated.value graph env 574 = Annotated.value graph env 560 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 574 (.mul 560 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_575 (env : ℕ → ℝ) :
    Annotated.value graph env 575 = Annotated.value graph env 507 * Annotated.value graph env 565 := by
  simpa [Instr.value] using Annotated.value_at graph env 575 (.mul 507 565)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_576 (env : ℕ → ℝ) :
    Annotated.value graph env 576 = Annotated.value graph env 574 + Annotated.value graph env 575 := by
  simpa [Instr.value] using Annotated.value_at graph env 576 (.add 574 575)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_577 (env : ℕ → ℝ) :
    Annotated.value graph env 577 = -Annotated.value graph env 552 := by
  simpa [Instr.value] using Annotated.value_at graph env 577 (.neg 552)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_578 (env : ℕ → ℝ) :
    Annotated.value graph env 578 = Annotated.value graph env 576 + Annotated.value graph env 577 := by
  simpa [Instr.value] using Annotated.value_at graph env 578 (.add 576 577)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_579 (env : ℕ → ℝ) :
    Annotated.value graph env 579 = Annotated.value graph env 565 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 579 (.mul 565 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_580 (env : ℕ → ℝ) :
    Annotated.value graph env 580 = Annotated.value graph env 507 * Annotated.value graph env 570 := by
  simpa [Instr.value] using Annotated.value_at graph env 580 (.mul 507 570)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_581 (env : ℕ → ℝ) :
    Annotated.value graph env 581 = Annotated.value graph env 579 + Annotated.value graph env 580 := by
  simpa [Instr.value] using Annotated.value_at graph env 581 (.add 579 580)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_582 (env : ℕ → ℝ) :
    Annotated.value graph env 582 = -Annotated.value graph env 557 := by
  simpa [Instr.value] using Annotated.value_at graph env 582 (.neg 557)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_583 (env : ℕ → ℝ) :
    Annotated.value graph env 583 = Annotated.value graph env 581 + Annotated.value graph env 582 := by
  simpa [Instr.value] using Annotated.value_at graph env 583 (.add 581 582)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_584 (env : ℕ → ℝ) :
    Annotated.value graph env 584 = Annotated.value graph env 507 * Annotated.value graph env 573 := by
  simpa [Instr.value] using Annotated.value_at graph env 584 (.mul 507 573)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_585 (env : ℕ → ℝ) :
    Annotated.value graph env 585 = -Annotated.value graph env 560 := by
  simpa [Instr.value] using Annotated.value_at graph env 585 (.neg 560)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_586 (env : ℕ → ℝ) :
    Annotated.value graph env 586 = Annotated.value graph env 584 + Annotated.value graph env 585 := by
  simpa [Instr.value] using Annotated.value_at graph env 586 (.add 584 585)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_587 (env : ℕ → ℝ) :
    Annotated.value graph env 587 = Annotated.value graph env 573 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 587 (.mul 573 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_588 (env : ℕ → ℝ) :
    Annotated.value graph env 588 = Annotated.value graph env 507 * Annotated.value graph env 578 := by
  simpa [Instr.value] using Annotated.value_at graph env 588 (.mul 507 578)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_589 (env : ℕ → ℝ) :
    Annotated.value graph env 589 = Annotated.value graph env 587 + Annotated.value graph env 588 := by
  simpa [Instr.value] using Annotated.value_at graph env 589 (.add 587 588)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_590 (env : ℕ → ℝ) :
    Annotated.value graph env 590 = -Annotated.value graph env 565 := by
  simpa [Instr.value] using Annotated.value_at graph env 590 (.neg 565)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_591 (env : ℕ → ℝ) :
    Annotated.value graph env 591 = Annotated.value graph env 589 + Annotated.value graph env 590 := by
  simpa [Instr.value] using Annotated.value_at graph env 591 (.add 589 590)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_592 (env : ℕ → ℝ) :
    Annotated.value graph env 592 = Annotated.value graph env 578 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 592 (.mul 578 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_593 (env : ℕ → ℝ) :
    Annotated.value graph env 593 = Annotated.value graph env 507 * Annotated.value graph env 583 := by
  simpa [Instr.value] using Annotated.value_at graph env 593 (.mul 507 583)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_594 (env : ℕ → ℝ) :
    Annotated.value graph env 594 = Annotated.value graph env 592 + Annotated.value graph env 593 := by
  simpa [Instr.value] using Annotated.value_at graph env 594 (.add 592 593)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_595 (env : ℕ → ℝ) :
    Annotated.value graph env 595 = -Annotated.value graph env 570 := by
  simpa [Instr.value] using Annotated.value_at graph env 595 (.neg 570)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_596 (env : ℕ → ℝ) :
    Annotated.value graph env 596 = Annotated.value graph env 594 + Annotated.value graph env 595 := by
  simpa [Instr.value] using Annotated.value_at graph env 596 (.add 594 595)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_597 (env : ℕ → ℝ) :
    Annotated.value graph env 597 = Annotated.value graph env 507 * Annotated.value graph env 586 := by
  simpa [Instr.value] using Annotated.value_at graph env 597 (.mul 507 586)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_598 (env : ℕ → ℝ) :
    Annotated.value graph env 598 = -Annotated.value graph env 573 := by
  simpa [Instr.value] using Annotated.value_at graph env 598 (.neg 573)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_599 (env : ℕ → ℝ) :
    Annotated.value graph env 599 = Annotated.value graph env 597 + Annotated.value graph env 598 := by
  simpa [Instr.value] using Annotated.value_at graph env 599 (.add 597 598)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_600 (env : ℕ → ℝ) :
    Annotated.value graph env 600 = Annotated.value graph env 586 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 600 (.mul 586 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_601 (env : ℕ → ℝ) :
    Annotated.value graph env 601 = Annotated.value graph env 507 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 601 (.mul 507 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_602 (env : ℕ → ℝ) :
    Annotated.value graph env 602 = Annotated.value graph env 600 + Annotated.value graph env 601 := by
  simpa [Instr.value] using Annotated.value_at graph env 602 (.add 600 601)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_603 (env : ℕ → ℝ) :
    Annotated.value graph env 603 = -Annotated.value graph env 578 := by
  simpa [Instr.value] using Annotated.value_at graph env 603 (.neg 578)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_604 (env : ℕ → ℝ) :
    Annotated.value graph env 604 = Annotated.value graph env 602 + Annotated.value graph env 603 := by
  simpa [Instr.value] using Annotated.value_at graph env 604 (.add 602 603)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_605 (env : ℕ → ℝ) :
    Annotated.value graph env 605 = Annotated.value graph env 591 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 605 (.mul 591 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_606 (env : ℕ → ℝ) :
    Annotated.value graph env 606 = Annotated.value graph env 507 * Annotated.value graph env 596 := by
  simpa [Instr.value] using Annotated.value_at graph env 606 (.mul 507 596)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_607 (env : ℕ → ℝ) :
    Annotated.value graph env 607 = Annotated.value graph env 605 + Annotated.value graph env 606 := by
  simpa [Instr.value] using Annotated.value_at graph env 607 (.add 605 606)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_608 (env : ℕ → ℝ) :
    Annotated.value graph env 608 = -Annotated.value graph env 583 := by
  simpa [Instr.value] using Annotated.value_at graph env 608 (.neg 583)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_609 (env : ℕ → ℝ) :
    Annotated.value graph env 609 = Annotated.value graph env 607 + Annotated.value graph env 608 := by
  simpa [Instr.value] using Annotated.value_at graph env 609 (.add 607 608)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_610 (env : ℕ → ℝ) :
    Annotated.value graph env 610 = Annotated.value graph env 507 * Annotated.value graph env 599 := by
  simpa [Instr.value] using Annotated.value_at graph env 610 (.mul 507 599)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_611 (env : ℕ → ℝ) :
    Annotated.value graph env 611 = -Annotated.value graph env 586 := by
  simpa [Instr.value] using Annotated.value_at graph env 611 (.neg 586)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_612 (env : ℕ → ℝ) :
    Annotated.value graph env 612 = Annotated.value graph env 610 + Annotated.value graph env 611 := by
  simpa [Instr.value] using Annotated.value_at graph env 612 (.add 610 611)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_613 (env : ℕ → ℝ) :
    Annotated.value graph env 613 = Annotated.value graph env 599 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 613 (.mul 599 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_614 (env : ℕ → ℝ) :
    Annotated.value graph env 614 = Annotated.value graph env 507 * Annotated.value graph env 604 := by
  simpa [Instr.value] using Annotated.value_at graph env 614 (.mul 507 604)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_615 (env : ℕ → ℝ) :
    Annotated.value graph env 615 = Annotated.value graph env 613 + Annotated.value graph env 614 := by
  simpa [Instr.value] using Annotated.value_at graph env 615 (.add 613 614)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_616 (env : ℕ → ℝ) :
    Annotated.value graph env 616 = -Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 616 (.neg 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_617 (env : ℕ → ℝ) :
    Annotated.value graph env 617 = Annotated.value graph env 615 + Annotated.value graph env 616 := by
  simpa [Instr.value] using Annotated.value_at graph env 617 (.add 615 616)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_618 (env : ℕ → ℝ) :
    Annotated.value graph env 618 = Annotated.value graph env 604 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 618 (.mul 604 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_619 (env : ℕ → ℝ) :
    Annotated.value graph env 619 = Annotated.value graph env 507 * Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 619 (.mul 507 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_620 (env : ℕ → ℝ) :
    Annotated.value graph env 620 = Annotated.value graph env 618 + Annotated.value graph env 619 := by
  simpa [Instr.value] using Annotated.value_at graph env 620 (.add 618 619)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_621 (env : ℕ → ℝ) :
    Annotated.value graph env 621 = -Annotated.value graph env 596 := by
  simpa [Instr.value] using Annotated.value_at graph env 621 (.neg 596)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_622 (env : ℕ → ℝ) :
    Annotated.value graph env 622 = Annotated.value graph env 620 + Annotated.value graph env 621 := by
  simpa [Instr.value] using Annotated.value_at graph env 622 (.add 620 621)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_623 (env : ℕ → ℝ) :
    Annotated.value graph env 623 = Annotated.value graph env 507 * Annotated.value graph env 612 := by
  simpa [Instr.value] using Annotated.value_at graph env 623 (.mul 507 612)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_624 (env : ℕ → ℝ) :
    Annotated.value graph env 624 = -Annotated.value graph env 599 := by
  simpa [Instr.value] using Annotated.value_at graph env 624 (.neg 599)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_625 (env : ℕ → ℝ) :
    Annotated.value graph env 625 = Annotated.value graph env 623 + Annotated.value graph env 624 := by
  simpa [Instr.value] using Annotated.value_at graph env 625 (.add 623 624)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_626 (env : ℕ → ℝ) :
    Annotated.value graph env 626 = Annotated.value graph env 612 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 626 (.mul 612 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_627 (env : ℕ → ℝ) :
    Annotated.value graph env 627 = Annotated.value graph env 507 * Annotated.value graph env 617 := by
  simpa [Instr.value] using Annotated.value_at graph env 627 (.mul 507 617)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_628 (env : ℕ → ℝ) :
    Annotated.value graph env 628 = Annotated.value graph env 626 + Annotated.value graph env 627 := by
  simpa [Instr.value] using Annotated.value_at graph env 628 (.add 626 627)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_629 (env : ℕ → ℝ) :
    Annotated.value graph env 629 = -Annotated.value graph env 604 := by
  simpa [Instr.value] using Annotated.value_at graph env 629 (.neg 604)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_630 (env : ℕ → ℝ) :
    Annotated.value graph env 630 = Annotated.value graph env 628 + Annotated.value graph env 629 := by
  simpa [Instr.value] using Annotated.value_at graph env 630 (.add 628 629)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_631 (env : ℕ → ℝ) :
    Annotated.value graph env 631 = Annotated.value graph env 617 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 631 (.mul 617 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_632 (env : ℕ → ℝ) :
    Annotated.value graph env 632 = Annotated.value graph env 507 * Annotated.value graph env 622 := by
  simpa [Instr.value] using Annotated.value_at graph env 632 (.mul 507 622)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_633 (env : ℕ → ℝ) :
    Annotated.value graph env 633 = Annotated.value graph env 631 + Annotated.value graph env 632 := by
  simpa [Instr.value] using Annotated.value_at graph env 633 (.add 631 632)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_634 (env : ℕ → ℝ) :
    Annotated.value graph env 634 = -Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 634 (.neg 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_635 (env : ℕ → ℝ) :
    Annotated.value graph env 635 = Annotated.value graph env 633 + Annotated.value graph env 634 := by
  simpa [Instr.value] using Annotated.value_at graph env 635 (.add 633 634)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_636 (env : ℕ → ℝ) :
    Annotated.value graph env 636 = Annotated.value graph env 3 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 636 (.mul 3 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_637 (env : ℕ → ℝ) :
    Annotated.value graph env 637 = Annotated.value graph env 3 * Annotated.value graph env 636 := by
  simpa [Instr.value] using Annotated.value_at graph env 637 (.mul 3 636)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_638 (env : ℕ → ℝ) :
    Annotated.value graph env 638 = Annotated.value graph env 4 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 638 (.mul 4 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_639 (env : ℕ → ℝ) :
    Annotated.value graph env 639 = -Annotated.value graph env 638 := by
  simpa [Instr.value] using Annotated.value_at graph env 639 (.neg 638)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_640 (env : ℕ → ℝ) :
    Annotated.value graph env 640 = Annotated.value graph env 637 + Annotated.value graph env 639 := by
  simpa [Instr.value] using Annotated.value_at graph env 640 (.add 637 639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_641 (env : ℕ → ℝ) :
    Annotated.value graph env 641 = Annotated.value graph env 3 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 641 (.mul 3 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_642 (env : ℕ → ℝ) :
    Annotated.value graph env 642 = Annotated.value graph env 4 * Annotated.value graph env 636 := by
  simpa [Instr.value] using Annotated.value_at graph env 642 (.mul 4 636)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_643 (env : ℕ → ℝ) :
    Annotated.value graph env 643 = Annotated.value graph env 641 + Annotated.value graph env 642 := by
  simpa [Instr.value] using Annotated.value_at graph env 643 (.add 641 642)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_644 (env : ℕ → ℝ) :
    Annotated.value graph env 644 = Annotated.value graph env 4 + Annotated.value graph env 640 := by
  simpa [Instr.value] using Annotated.value_at graph env 644 (.add 4 640)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_645 (env : ℕ → ℝ) :
    Annotated.value graph env 645 = Annotated.value graph env 4 + Annotated.value graph env 643 := by
  simpa [Instr.value] using Annotated.value_at graph env 645 (.add 4 643)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_646 (env : ℕ → ℝ) :
    Annotated.value graph env 646 = Annotated.value graph env 505 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 646 (.mul 505 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_647 (env : ℕ → ℝ) :
    Annotated.value graph env 647 = Annotated.value graph env 45 * Annotated.value graph env 646 := by
  simpa [Instr.value] using Annotated.value_at graph env 647 (.mul 45 646)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_648 (env : ℕ → ℝ) :
    Annotated.value graph env 648 = Annotated.value graph env 48 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 648 (.mul 48 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_649 (env : ℕ → ℝ) :
    Annotated.value graph env 649 = -Annotated.value graph env 648 := by
  simpa [Instr.value] using Annotated.value_at graph env 649 (.neg 648)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_650 (env : ℕ → ℝ) :
    Annotated.value graph env 650 = Annotated.value graph env 647 + Annotated.value graph env 649 := by
  simpa [Instr.value] using Annotated.value_at graph env 650 (.add 647 649)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_651 (env : ℕ → ℝ) :
    Annotated.value graph env 651 = Annotated.value graph env 45 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 651 (.mul 45 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_652 (env : ℕ → ℝ) :
    Annotated.value graph env 652 = Annotated.value graph env 48 * Annotated.value graph env 646 := by
  simpa [Instr.value] using Annotated.value_at graph env 652 (.mul 48 646)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_653 (env : ℕ → ℝ) :
    Annotated.value graph env 653 = Annotated.value graph env 651 + Annotated.value graph env 652 := by
  simpa [Instr.value] using Annotated.value_at graph env 653 (.add 651 652)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_654 (env : ℕ → ℝ) :
    Annotated.value graph env 654 = Annotated.value graph env 644 + Annotated.value graph env 650 := by
  simpa [Instr.value] using Annotated.value_at graph env 654 (.add 644 650)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_655 (env : ℕ → ℝ) :
    Annotated.value graph env 655 = Annotated.value graph env 645 + Annotated.value graph env 653 := by
  simpa [Instr.value] using Annotated.value_at graph env 655 (.add 645 653)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_656 (env : ℕ → ℝ) :
    Annotated.value graph env 656 = Annotated.value graph env 509 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 656 (.mul 509 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_657 (env : ℕ → ℝ) :
    Annotated.value graph env 657 = Annotated.value graph env 59 * Annotated.value graph env 656 := by
  simpa [Instr.value] using Annotated.value_at graph env 657 (.mul 59 656)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_658 (env : ℕ → ℝ) :
    Annotated.value graph env 658 = Annotated.value graph env 62 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 658 (.mul 62 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_659 (env : ℕ → ℝ) :
    Annotated.value graph env 659 = -Annotated.value graph env 658 := by
  simpa [Instr.value] using Annotated.value_at graph env 659 (.neg 658)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_660 (env : ℕ → ℝ) :
    Annotated.value graph env 660 = Annotated.value graph env 657 + Annotated.value graph env 659 := by
  simpa [Instr.value] using Annotated.value_at graph env 660 (.add 657 659)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_661 (env : ℕ → ℝ) :
    Annotated.value graph env 661 = Annotated.value graph env 59 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 661 (.mul 59 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_662 (env : ℕ → ℝ) :
    Annotated.value graph env 662 = Annotated.value graph env 62 * Annotated.value graph env 656 := by
  simpa [Instr.value] using Annotated.value_at graph env 662 (.mul 62 656)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_663 (env : ℕ → ℝ) :
    Annotated.value graph env 663 = Annotated.value graph env 661 + Annotated.value graph env 662 := by
  simpa [Instr.value] using Annotated.value_at graph env 663 (.add 661 662)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_664 (env : ℕ → ℝ) :
    Annotated.value graph env 664 = Annotated.value graph env 654 + Annotated.value graph env 660 := by
  simpa [Instr.value] using Annotated.value_at graph env 664 (.add 654 660)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_665 (env : ℕ → ℝ) :
    Annotated.value graph env 665 = Annotated.value graph env 655 + Annotated.value graph env 663 := by
  simpa [Instr.value] using Annotated.value_at graph env 665 (.add 655 663)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_666 (env : ℕ → ℝ) :
    Annotated.value graph env 666 = Annotated.value graph env 522 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 666 (.mul 522 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_667 (env : ℕ → ℝ) :
    Annotated.value graph env 667 = Annotated.value graph env 80 * Annotated.value graph env 666 := by
  simpa [Instr.value] using Annotated.value_at graph env 667 (.mul 80 666)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_668 (env : ℕ → ℝ) :
    Annotated.value graph env 668 = Annotated.value graph env 83 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 668 (.mul 83 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_669 (env : ℕ → ℝ) :
    Annotated.value graph env 669 = -Annotated.value graph env 668 := by
  simpa [Instr.value] using Annotated.value_at graph env 669 (.neg 668)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_670 (env : ℕ → ℝ) :
    Annotated.value graph env 670 = Annotated.value graph env 667 + Annotated.value graph env 669 := by
  simpa [Instr.value] using Annotated.value_at graph env 670 (.add 667 669)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_671 (env : ℕ → ℝ) :
    Annotated.value graph env 671 = Annotated.value graph env 80 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 671 (.mul 80 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_672 (env : ℕ → ℝ) :
    Annotated.value graph env 672 = Annotated.value graph env 83 * Annotated.value graph env 666 := by
  simpa [Instr.value] using Annotated.value_at graph env 672 (.mul 83 666)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_673 (env : ℕ → ℝ) :
    Annotated.value graph env 673 = Annotated.value graph env 671 + Annotated.value graph env 672 := by
  simpa [Instr.value] using Annotated.value_at graph env 673 (.add 671 672)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_674 (env : ℕ → ℝ) :
    Annotated.value graph env 674 = Annotated.value graph env 664 + Annotated.value graph env 670 := by
  simpa [Instr.value] using Annotated.value_at graph env 674 (.add 664 670)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_675 (env : ℕ → ℝ) :
    Annotated.value graph env 675 = Annotated.value graph env 665 + Annotated.value graph env 673 := by
  simpa [Instr.value] using Annotated.value_at graph env 675 (.add 665 673)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_676 (env : ℕ → ℝ) :
    Annotated.value graph env 676 = Annotated.value graph env 534 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 676 (.mul 534 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_677 (env : ℕ → ℝ) :
    Annotated.value graph env 677 = Annotated.value graph env 108 * Annotated.value graph env 676 := by
  simpa [Instr.value] using Annotated.value_at graph env 677 (.mul 108 676)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_678 (env : ℕ → ℝ) :
    Annotated.value graph env 678 = Annotated.value graph env 111 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 678 (.mul 111 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_679 (env : ℕ → ℝ) :
    Annotated.value graph env 679 = -Annotated.value graph env 678 := by
  simpa [Instr.value] using Annotated.value_at graph env 679 (.neg 678)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_680 (env : ℕ → ℝ) :
    Annotated.value graph env 680 = Annotated.value graph env 677 + Annotated.value graph env 679 := by
  simpa [Instr.value] using Annotated.value_at graph env 680 (.add 677 679)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_681 (env : ℕ → ℝ) :
    Annotated.value graph env 681 = Annotated.value graph env 108 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 681 (.mul 108 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_682 (env : ℕ → ℝ) :
    Annotated.value graph env 682 = Annotated.value graph env 111 * Annotated.value graph env 676 := by
  simpa [Instr.value] using Annotated.value_at graph env 682 (.mul 111 676)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_683 (env : ℕ → ℝ) :
    Annotated.value graph env 683 = Annotated.value graph env 681 + Annotated.value graph env 682 := by
  simpa [Instr.value] using Annotated.value_at graph env 683 (.add 681 682)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_684 (env : ℕ → ℝ) :
    Annotated.value graph env 684 = Annotated.value graph env 674 + Annotated.value graph env 680 := by
  simpa [Instr.value] using Annotated.value_at graph env 684 (.add 674 680)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_685 (env : ℕ → ℝ) :
    Annotated.value graph env 685 = Annotated.value graph env 675 + Annotated.value graph env 683 := by
  simpa [Instr.value] using Annotated.value_at graph env 685 (.add 675 683)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_686 (env : ℕ → ℝ) :
    Annotated.value graph env 686 = Annotated.value graph env 547 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 686 (.mul 547 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_687 (env : ℕ → ℝ) :
    Annotated.value graph env 687 = Annotated.value graph env 143 * Annotated.value graph env 686 := by
  simpa [Instr.value] using Annotated.value_at graph env 687 (.mul 143 686)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_688 (env : ℕ → ℝ) :
    Annotated.value graph env 688 = Annotated.value graph env 146 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 688 (.mul 146 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_689 (env : ℕ → ℝ) :
    Annotated.value graph env 689 = -Annotated.value graph env 688 := by
  simpa [Instr.value] using Annotated.value_at graph env 689 (.neg 688)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_690 (env : ℕ → ℝ) :
    Annotated.value graph env 690 = Annotated.value graph env 687 + Annotated.value graph env 689 := by
  simpa [Instr.value] using Annotated.value_at graph env 690 (.add 687 689)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_691 (env : ℕ → ℝ) :
    Annotated.value graph env 691 = Annotated.value graph env 143 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 691 (.mul 143 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_692 (env : ℕ → ℝ) :
    Annotated.value graph env 692 = Annotated.value graph env 146 * Annotated.value graph env 686 := by
  simpa [Instr.value] using Annotated.value_at graph env 692 (.mul 146 686)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_693 (env : ℕ → ℝ) :
    Annotated.value graph env 693 = Annotated.value graph env 691 + Annotated.value graph env 692 := by
  simpa [Instr.value] using Annotated.value_at graph env 693 (.add 691 692)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_694 (env : ℕ → ℝ) :
    Annotated.value graph env 694 = Annotated.value graph env 684 + Annotated.value graph env 690 := by
  simpa [Instr.value] using Annotated.value_at graph env 694 (.add 684 690)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_695 (env : ℕ → ℝ) :
    Annotated.value graph env 695 = Annotated.value graph env 685 + Annotated.value graph env 693 := by
  simpa [Instr.value] using Annotated.value_at graph env 695 (.add 685 693)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_696 (env : ℕ → ℝ) :
    Annotated.value graph env 696 = Annotated.value graph env 560 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 696 (.mul 560 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_697 (env : ℕ → ℝ) :
    Annotated.value graph env 697 = Annotated.value graph env 185 * Annotated.value graph env 696 := by
  simpa [Instr.value] using Annotated.value_at graph env 697 (.mul 185 696)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_698 (env : ℕ → ℝ) :
    Annotated.value graph env 698 = Annotated.value graph env 188 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 698 (.mul 188 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_699 (env : ℕ → ℝ) :
    Annotated.value graph env 699 = -Annotated.value graph env 698 := by
  simpa [Instr.value] using Annotated.value_at graph env 699 (.neg 698)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_700 (env : ℕ → ℝ) :
    Annotated.value graph env 700 = Annotated.value graph env 697 + Annotated.value graph env 699 := by
  simpa [Instr.value] using Annotated.value_at graph env 700 (.add 697 699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_701 (env : ℕ → ℝ) :
    Annotated.value graph env 701 = Annotated.value graph env 185 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 701 (.mul 185 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_702 (env : ℕ → ℝ) :
    Annotated.value graph env 702 = Annotated.value graph env 188 * Annotated.value graph env 696 := by
  simpa [Instr.value] using Annotated.value_at graph env 702 (.mul 188 696)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_703 (env : ℕ → ℝ) :
    Annotated.value graph env 703 = Annotated.value graph env 701 + Annotated.value graph env 702 := by
  simpa [Instr.value] using Annotated.value_at graph env 703 (.add 701 702)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_704 (env : ℕ → ℝ) :
    Annotated.value graph env 704 = Annotated.value graph env 694 + Annotated.value graph env 700 := by
  simpa [Instr.value] using Annotated.value_at graph env 704 (.add 694 700)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_705 (env : ℕ → ℝ) :
    Annotated.value graph env 705 = Annotated.value graph env 695 + Annotated.value graph env 703 := by
  simpa [Instr.value] using Annotated.value_at graph env 705 (.add 695 703)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_706 (env : ℕ → ℝ) :
    Annotated.value graph env 706 = Annotated.value graph env 573 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 706 (.mul 573 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_707 (env : ℕ → ℝ) :
    Annotated.value graph env 707 = Annotated.value graph env 234 * Annotated.value graph env 706 := by
  simpa [Instr.value] using Annotated.value_at graph env 707 (.mul 234 706)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_708 (env : ℕ → ℝ) :
    Annotated.value graph env 708 = Annotated.value graph env 237 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 708 (.mul 237 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_709 (env : ℕ → ℝ) :
    Annotated.value graph env 709 = -Annotated.value graph env 708 := by
  simpa [Instr.value] using Annotated.value_at graph env 709 (.neg 708)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_710 (env : ℕ → ℝ) :
    Annotated.value graph env 710 = Annotated.value graph env 707 + Annotated.value graph env 709 := by
  simpa [Instr.value] using Annotated.value_at graph env 710 (.add 707 709)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_711 (env : ℕ → ℝ) :
    Annotated.value graph env 711 = Annotated.value graph env 234 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 711 (.mul 234 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_712 (env : ℕ → ℝ) :
    Annotated.value graph env 712 = Annotated.value graph env 237 * Annotated.value graph env 706 := by
  simpa [Instr.value] using Annotated.value_at graph env 712 (.mul 237 706)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_713 (env : ℕ → ℝ) :
    Annotated.value graph env 713 = Annotated.value graph env 711 + Annotated.value graph env 712 := by
  simpa [Instr.value] using Annotated.value_at graph env 713 (.add 711 712)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_714 (env : ℕ → ℝ) :
    Annotated.value graph env 714 = Annotated.value graph env 704 + Annotated.value graph env 710 := by
  simpa [Instr.value] using Annotated.value_at graph env 714 (.add 704 710)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_715 (env : ℕ → ℝ) :
    Annotated.value graph env 715 = Annotated.value graph env 705 + Annotated.value graph env 713 := by
  simpa [Instr.value] using Annotated.value_at graph env 715 (.add 705 713)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_716 (env : ℕ → ℝ) :
    Annotated.value graph env 716 = Annotated.value graph env 586 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 716 (.mul 586 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_717 (env : ℕ → ℝ) :
    Annotated.value graph env 717 = Annotated.value graph env 290 * Annotated.value graph env 716 := by
  simpa [Instr.value] using Annotated.value_at graph env 717 (.mul 290 716)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_718 (env : ℕ → ℝ) :
    Annotated.value graph env 718 = Annotated.value graph env 293 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 718 (.mul 293 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_719 (env : ℕ → ℝ) :
    Annotated.value graph env 719 = -Annotated.value graph env 718 := by
  simpa [Instr.value] using Annotated.value_at graph env 719 (.neg 718)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_720 (env : ℕ → ℝ) :
    Annotated.value graph env 720 = Annotated.value graph env 717 + Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 720 (.add 717 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_721 (env : ℕ → ℝ) :
    Annotated.value graph env 721 = Annotated.value graph env 290 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 721 (.mul 290 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_722 (env : ℕ → ℝ) :
    Annotated.value graph env 722 = Annotated.value graph env 293 * Annotated.value graph env 716 := by
  simpa [Instr.value] using Annotated.value_at graph env 722 (.mul 293 716)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_723 (env : ℕ → ℝ) :
    Annotated.value graph env 723 = Annotated.value graph env 721 + Annotated.value graph env 722 := by
  simpa [Instr.value] using Annotated.value_at graph env 723 (.add 721 722)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_724 (env : ℕ → ℝ) :
    Annotated.value graph env 724 = Annotated.value graph env 714 + Annotated.value graph env 720 := by
  simpa [Instr.value] using Annotated.value_at graph env 724 (.add 714 720)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_725 (env : ℕ → ℝ) :
    Annotated.value graph env 725 = Annotated.value graph env 715 + Annotated.value graph env 723 := by
  simpa [Instr.value] using Annotated.value_at graph env 725 (.add 715 723)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_726 (env : ℕ → ℝ) :
    Annotated.value graph env 726 = Annotated.value graph env 599 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 726 (.mul 599 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_727 (env : ℕ → ℝ) :
    Annotated.value graph env 727 = Annotated.value graph env 353 * Annotated.value graph env 726 := by
  simpa [Instr.value] using Annotated.value_at graph env 727 (.mul 353 726)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_728 (env : ℕ → ℝ) :
    Annotated.value graph env 728 = Annotated.value graph env 356 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 728 (.mul 356 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_729 (env : ℕ → ℝ) :
    Annotated.value graph env 729 = -Annotated.value graph env 728 := by
  simpa [Instr.value] using Annotated.value_at graph env 729 (.neg 728)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_730 (env : ℕ → ℝ) :
    Annotated.value graph env 730 = Annotated.value graph env 727 + Annotated.value graph env 729 := by
  simpa [Instr.value] using Annotated.value_at graph env 730 (.add 727 729)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_731 (env : ℕ → ℝ) :
    Annotated.value graph env 731 = Annotated.value graph env 353 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 731 (.mul 353 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_732 (env : ℕ → ℝ) :
    Annotated.value graph env 732 = Annotated.value graph env 356 * Annotated.value graph env 726 := by
  simpa [Instr.value] using Annotated.value_at graph env 732 (.mul 356 726)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_733 (env : ℕ → ℝ) :
    Annotated.value graph env 733 = Annotated.value graph env 731 + Annotated.value graph env 732 := by
  simpa [Instr.value] using Annotated.value_at graph env 733 (.add 731 732)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_734 (env : ℕ → ℝ) :
    Annotated.value graph env 734 = Annotated.value graph env 724 + Annotated.value graph env 730 := by
  simpa [Instr.value] using Annotated.value_at graph env 734 (.add 724 730)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_735 (env : ℕ → ℝ) :
    Annotated.value graph env 735 = Annotated.value graph env 725 + Annotated.value graph env 733 := by
  simpa [Instr.value] using Annotated.value_at graph env 735 (.add 725 733)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_736 (env : ℕ → ℝ) :
    Annotated.value graph env 736 = Annotated.value graph env 612 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 736 (.mul 612 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_737 (env : ℕ → ℝ) :
    Annotated.value graph env 737 = Annotated.value graph env 423 * Annotated.value graph env 736 := by
  simpa [Instr.value] using Annotated.value_at graph env 737 (.mul 423 736)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_738 (env : ℕ → ℝ) :
    Annotated.value graph env 738 = Annotated.value graph env 426 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 738 (.mul 426 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_739 (env : ℕ → ℝ) :
    Annotated.value graph env 739 = -Annotated.value graph env 738 := by
  simpa [Instr.value] using Annotated.value_at graph env 739 (.neg 738)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_740 (env : ℕ → ℝ) :
    Annotated.value graph env 740 = Annotated.value graph env 737 + Annotated.value graph env 739 := by
  simpa [Instr.value] using Annotated.value_at graph env 740 (.add 737 739)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_741 (env : ℕ → ℝ) :
    Annotated.value graph env 741 = Annotated.value graph env 423 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 741 (.mul 423 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_742 (env : ℕ → ℝ) :
    Annotated.value graph env 742 = Annotated.value graph env 426 * Annotated.value graph env 736 := by
  simpa [Instr.value] using Annotated.value_at graph env 742 (.mul 426 736)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_743 (env : ℕ → ℝ) :
    Annotated.value graph env 743 = Annotated.value graph env 741 + Annotated.value graph env 742 := by
  simpa [Instr.value] using Annotated.value_at graph env 743 (.add 741 742)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_744 (env : ℕ → ℝ) :
    Annotated.value graph env 744 = Annotated.value graph env 734 + Annotated.value graph env 740 := by
  simpa [Instr.value] using Annotated.value_at graph env 744 (.add 734 740)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_745 (env : ℕ → ℝ) :
    Annotated.value graph env 745 = Annotated.value graph env 735 + Annotated.value graph env 743 := by
  simpa [Instr.value] using Annotated.value_at graph env 745 (.add 735 743)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_746 (env : ℕ → ℝ) :
    Annotated.value graph env 746 = Annotated.value graph env 625 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 746 (.mul 625 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_747 (env : ℕ → ℝ) :
    Annotated.value graph env 747 = Annotated.value graph env 500 * Annotated.value graph env 746 := by
  simpa [Instr.value] using Annotated.value_at graph env 747 (.mul 500 746)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_748 (env : ℕ → ℝ) :
    Annotated.value graph env 748 = Annotated.value graph env 503 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 748 (.mul 503 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_749 (env : ℕ → ℝ) :
    Annotated.value graph env 749 = -Annotated.value graph env 748 := by
  simpa [Instr.value] using Annotated.value_at graph env 749 (.neg 748)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_750 (env : ℕ → ℝ) :
    Annotated.value graph env 750 = Annotated.value graph env 747 + Annotated.value graph env 749 := by
  simpa [Instr.value] using Annotated.value_at graph env 750 (.add 747 749)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_751 (env : ℕ → ℝ) :
    Annotated.value graph env 751 = Annotated.value graph env 500 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 751 (.mul 500 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_752 (env : ℕ → ℝ) :
    Annotated.value graph env 752 = Annotated.value graph env 503 * Annotated.value graph env 746 := by
  simpa [Instr.value] using Annotated.value_at graph env 752 (.mul 503 746)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_753 (env : ℕ → ℝ) :
    Annotated.value graph env 753 = Annotated.value graph env 751 + Annotated.value graph env 752 := by
  simpa [Instr.value] using Annotated.value_at graph env 753 (.add 751 752)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_754 (env : ℕ → ℝ) :
    Annotated.value graph env 754 = Annotated.value graph env 744 + Annotated.value graph env 750 := by
  simpa [Instr.value] using Annotated.value_at graph env 754 (.add 744 750)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_755 (env : ℕ → ℝ) :
    Annotated.value graph env 755 = Annotated.value graph env 745 + Annotated.value graph env 753 := by
  simpa [Instr.value] using Annotated.value_at graph env 755 (.add 745 753)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_756 (env : ℕ → ℝ) :
    Annotated.value graph env 756 = env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 756 (.input 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_757 (env : ℕ → ℝ) :
    Annotated.value graph env 757 = Annotated.value graph env 754 + Annotated.value graph env 756 := by
  simpa [Instr.value] using Annotated.value_at graph env 757 (.add 754 756)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_758 (env : ℕ → ℝ) :
    Annotated.value graph env 758 = env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 758 (.input 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_759 (env : ℕ → ℝ) :
    Annotated.value graph env 759 = Annotated.value graph env 755 + Annotated.value graph env 758 := by
  simpa [Instr.value] using Annotated.value_at graph env 759 (.add 755 758)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_760 (env : ℕ → ℝ) :
    Annotated.value graph env 760 = Annotated.value graph env 3 * Annotated.value graph env 641 := by
  simpa [Instr.value] using Annotated.value_at graph env 760 (.mul 3 641)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_761 (env : ℕ → ℝ) :
    Annotated.value graph env 761 = Annotated.value graph env 760 + Annotated.value graph env 639 := by
  simpa [Instr.value] using Annotated.value_at graph env 761 (.add 760 639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_762 (env : ℕ → ℝ) :
    Annotated.value graph env 762 = Annotated.value graph env 4 * Annotated.value graph env 641 := by
  simpa [Instr.value] using Annotated.value_at graph env 762 (.mul 4 641)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_763 (env : ℕ → ℝ) :
    Annotated.value graph env 763 = Annotated.value graph env 641 + Annotated.value graph env 762 := by
  simpa [Instr.value] using Annotated.value_at graph env 763 (.add 641 762)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_764 (env : ℕ → ℝ) :
    Annotated.value graph env 764 = Annotated.value graph env 4 + Annotated.value graph env 761 := by
  simpa [Instr.value] using Annotated.value_at graph env 764 (.add 4 761)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_765 (env : ℕ → ℝ) :
    Annotated.value graph env 765 = Annotated.value graph env 4 + Annotated.value graph env 763 := by
  simpa [Instr.value] using Annotated.value_at graph env 765 (.add 4 763)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_766 (env : ℕ → ℝ) :
    Annotated.value graph env 766 = Annotated.value graph env 3 * Annotated.value graph env 646 := by
  simpa [Instr.value] using Annotated.value_at graph env 766 (.mul 3 646)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_767 (env : ℕ → ℝ) :
    Annotated.value graph env 767 = Annotated.value graph env 766 + Annotated.value graph env 639 := by
  simpa [Instr.value] using Annotated.value_at graph env 767 (.add 766 639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_768 (env : ℕ → ℝ) :
    Annotated.value graph env 768 = Annotated.value graph env 4 * Annotated.value graph env 646 := by
  simpa [Instr.value] using Annotated.value_at graph env 768 (.mul 4 646)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_769 (env : ℕ → ℝ) :
    Annotated.value graph env 769 = Annotated.value graph env 641 + Annotated.value graph env 768 := by
  simpa [Instr.value] using Annotated.value_at graph env 769 (.add 641 768)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_770 (env : ℕ → ℝ) :
    Annotated.value graph env 770 = Annotated.value graph env 764 + Annotated.value graph env 767 := by
  simpa [Instr.value] using Annotated.value_at graph env 770 (.add 764 767)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_771 (env : ℕ → ℝ) :
    Annotated.value graph env 771 = Annotated.value graph env 765 + Annotated.value graph env 769 := by
  simpa [Instr.value] using Annotated.value_at graph env 771 (.add 765 769)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_772 (env : ℕ → ℝ) :
    Annotated.value graph env 772 = Annotated.value graph env 509 * Annotated.value graph env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 772 (.mul 509 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_773 (env : ℕ → ℝ) :
    Annotated.value graph env 773 = Annotated.value graph env 52 * Annotated.value graph env 772 := by
  simpa [Instr.value] using Annotated.value_at graph env 773 (.mul 52 772)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_774 (env : ℕ → ℝ) :
    Annotated.value graph env 774 = Annotated.value graph env 55 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 774 (.mul 55 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_775 (env : ℕ → ℝ) :
    Annotated.value graph env 775 = -Annotated.value graph env 774 := by
  simpa [Instr.value] using Annotated.value_at graph env 775 (.neg 774)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_776 (env : ℕ → ℝ) :
    Annotated.value graph env 776 = Annotated.value graph env 773 + Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 776 (.add 773 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_777 (env : ℕ → ℝ) :
    Annotated.value graph env 777 = Annotated.value graph env 52 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 777 (.mul 52 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_778 (env : ℕ → ℝ) :
    Annotated.value graph env 778 = Annotated.value graph env 55 * Annotated.value graph env 772 := by
  simpa [Instr.value] using Annotated.value_at graph env 778 (.mul 55 772)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_779 (env : ℕ → ℝ) :
    Annotated.value graph env 779 = Annotated.value graph env 777 + Annotated.value graph env 778 := by
  simpa [Instr.value] using Annotated.value_at graph env 779 (.add 777 778)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_780 (env : ℕ → ℝ) :
    Annotated.value graph env 780 = Annotated.value graph env 770 + Annotated.value graph env 776 := by
  simpa [Instr.value] using Annotated.value_at graph env 780 (.add 770 776)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_781 (env : ℕ → ℝ) :
    Annotated.value graph env 781 = Annotated.value graph env 771 + Annotated.value graph env 779 := by
  simpa [Instr.value] using Annotated.value_at graph env 781 (.add 771 779)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_782 (env : ℕ → ℝ) :
    Annotated.value graph env 782 = (6 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 782 (.integer 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_783 (env : ℕ → ℝ) :
    Annotated.value graph env 783 = Annotated.value graph env 522 * Annotated.value graph env 782 := by
  simpa [Instr.value] using Annotated.value_at graph env 783 (.mul 522 782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_784 (env : ℕ → ℝ) :
    Annotated.value graph env 784 = Annotated.value graph env 73 * Annotated.value graph env 783 := by
  simpa [Instr.value] using Annotated.value_at graph env 784 (.mul 73 783)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_785 (env : ℕ → ℝ) :
    Annotated.value graph env 785 = Annotated.value graph env 76 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 785 (.mul 76 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_786 (env : ℕ → ℝ) :
    Annotated.value graph env 786 = -Annotated.value graph env 785 := by
  simpa [Instr.value] using Annotated.value_at graph env 786 (.neg 785)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_787 (env : ℕ → ℝ) :
    Annotated.value graph env 787 = Annotated.value graph env 784 + Annotated.value graph env 786 := by
  simpa [Instr.value] using Annotated.value_at graph env 787 (.add 784 786)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_788 (env : ℕ → ℝ) :
    Annotated.value graph env 788 = Annotated.value graph env 73 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 788 (.mul 73 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_789 (env : ℕ → ℝ) :
    Annotated.value graph env 789 = Annotated.value graph env 76 * Annotated.value graph env 783 := by
  simpa [Instr.value] using Annotated.value_at graph env 789 (.mul 76 783)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_790 (env : ℕ → ℝ) :
    Annotated.value graph env 790 = Annotated.value graph env 788 + Annotated.value graph env 789 := by
  simpa [Instr.value] using Annotated.value_at graph env 790 (.add 788 789)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_791 (env : ℕ → ℝ) :
    Annotated.value graph env 791 = Annotated.value graph env 780 + Annotated.value graph env 787 := by
  simpa [Instr.value] using Annotated.value_at graph env 791 (.add 780 787)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_792 (env : ℕ → ℝ) :
    Annotated.value graph env 792 = Annotated.value graph env 781 + Annotated.value graph env 790 := by
  simpa [Instr.value] using Annotated.value_at graph env 792 (.add 781 790)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_793 (env : ℕ → ℝ) :
    Annotated.value graph env 793 = (10 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 793 (.integer 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_794 (env : ℕ → ℝ) :
    Annotated.value graph env 794 = Annotated.value graph env 534 * Annotated.value graph env 793 := by
  simpa [Instr.value] using Annotated.value_at graph env 794 (.mul 534 793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_795 (env : ℕ → ℝ) :
    Annotated.value graph env 795 = Annotated.value graph env 101 * Annotated.value graph env 794 := by
  simpa [Instr.value] using Annotated.value_at graph env 795 (.mul 101 794)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_796 (env : ℕ → ℝ) :
    Annotated.value graph env 796 = Annotated.value graph env 104 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 796 (.mul 104 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_797 (env : ℕ → ℝ) :
    Annotated.value graph env 797 = -Annotated.value graph env 796 := by
  simpa [Instr.value] using Annotated.value_at graph env 797 (.neg 796)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_798 (env : ℕ → ℝ) :
    Annotated.value graph env 798 = Annotated.value graph env 795 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 798 (.add 795 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_799 (env : ℕ → ℝ) :
    Annotated.value graph env 799 = Annotated.value graph env 101 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 799 (.mul 101 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_800 (env : ℕ → ℝ) :
    Annotated.value graph env 800 = Annotated.value graph env 104 * Annotated.value graph env 794 := by
  simpa [Instr.value] using Annotated.value_at graph env 800 (.mul 104 794)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_801 (env : ℕ → ℝ) :
    Annotated.value graph env 801 = Annotated.value graph env 799 + Annotated.value graph env 800 := by
  simpa [Instr.value] using Annotated.value_at graph env 801 (.add 799 800)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_802 (env : ℕ → ℝ) :
    Annotated.value graph env 802 = Annotated.value graph env 791 + Annotated.value graph env 798 := by
  simpa [Instr.value] using Annotated.value_at graph env 802 (.add 791 798)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_803 (env : ℕ → ℝ) :
    Annotated.value graph env 803 = Annotated.value graph env 792 + Annotated.value graph env 801 := by
  simpa [Instr.value] using Annotated.value_at graph env 803 (.add 792 801)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_804 (env : ℕ → ℝ) :
    Annotated.value graph env 804 = (15 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 804 (.integer 15)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_805 (env : ℕ → ℝ) :
    Annotated.value graph env 805 = Annotated.value graph env 547 * Annotated.value graph env 804 := by
  simpa [Instr.value] using Annotated.value_at graph env 805 (.mul 547 804)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_806 (env : ℕ → ℝ) :
    Annotated.value graph env 806 = Annotated.value graph env 136 * Annotated.value graph env 805 := by
  simpa [Instr.value] using Annotated.value_at graph env 806 (.mul 136 805)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_807 (env : ℕ → ℝ) :
    Annotated.value graph env 807 = Annotated.value graph env 139 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 807 (.mul 139 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_808 (env : ℕ → ℝ) :
    Annotated.value graph env 808 = -Annotated.value graph env 807 := by
  simpa [Instr.value] using Annotated.value_at graph env 808 (.neg 807)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_809 (env : ℕ → ℝ) :
    Annotated.value graph env 809 = Annotated.value graph env 806 + Annotated.value graph env 808 := by
  simpa [Instr.value] using Annotated.value_at graph env 809 (.add 806 808)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_810 (env : ℕ → ℝ) :
    Annotated.value graph env 810 = Annotated.value graph env 136 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 810 (.mul 136 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_811 (env : ℕ → ℝ) :
    Annotated.value graph env 811 = Annotated.value graph env 139 * Annotated.value graph env 805 := by
  simpa [Instr.value] using Annotated.value_at graph env 811 (.mul 139 805)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_812 (env : ℕ → ℝ) :
    Annotated.value graph env 812 = Annotated.value graph env 810 + Annotated.value graph env 811 := by
  simpa [Instr.value] using Annotated.value_at graph env 812 (.add 810 811)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_813 (env : ℕ → ℝ) :
    Annotated.value graph env 813 = Annotated.value graph env 802 + Annotated.value graph env 809 := by
  simpa [Instr.value] using Annotated.value_at graph env 813 (.add 802 809)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_814 (env : ℕ → ℝ) :
    Annotated.value graph env 814 = Annotated.value graph env 803 + Annotated.value graph env 812 := by
  simpa [Instr.value] using Annotated.value_at graph env 814 (.add 803 812)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_815 (env : ℕ → ℝ) :
    Annotated.value graph env 815 = (21 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 815 (.integer 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_816 (env : ℕ → ℝ) :
    Annotated.value graph env 816 = Annotated.value graph env 560 * Annotated.value graph env 815 := by
  simpa [Instr.value] using Annotated.value_at graph env 816 (.mul 560 815)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_817 (env : ℕ → ℝ) :
    Annotated.value graph env 817 = Annotated.value graph env 178 * Annotated.value graph env 816 := by
  simpa [Instr.value] using Annotated.value_at graph env 817 (.mul 178 816)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_818 (env : ℕ → ℝ) :
    Annotated.value graph env 818 = Annotated.value graph env 181 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 818 (.mul 181 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_819 (env : ℕ → ℝ) :
    Annotated.value graph env 819 = -Annotated.value graph env 818 := by
  simpa [Instr.value] using Annotated.value_at graph env 819 (.neg 818)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_820 (env : ℕ → ℝ) :
    Annotated.value graph env 820 = Annotated.value graph env 817 + Annotated.value graph env 819 := by
  simpa [Instr.value] using Annotated.value_at graph env 820 (.add 817 819)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_821 (env : ℕ → ℝ) :
    Annotated.value graph env 821 = Annotated.value graph env 178 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 821 (.mul 178 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_822 (env : ℕ → ℝ) :
    Annotated.value graph env 822 = Annotated.value graph env 181 * Annotated.value graph env 816 := by
  simpa [Instr.value] using Annotated.value_at graph env 822 (.mul 181 816)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_823 (env : ℕ → ℝ) :
    Annotated.value graph env 823 = Annotated.value graph env 821 + Annotated.value graph env 822 := by
  simpa [Instr.value] using Annotated.value_at graph env 823 (.add 821 822)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_824 (env : ℕ → ℝ) :
    Annotated.value graph env 824 = Annotated.value graph env 813 + Annotated.value graph env 820 := by
  simpa [Instr.value] using Annotated.value_at graph env 824 (.add 813 820)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_825 (env : ℕ → ℝ) :
    Annotated.value graph env 825 = Annotated.value graph env 814 + Annotated.value graph env 823 := by
  simpa [Instr.value] using Annotated.value_at graph env 825 (.add 814 823)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_826 (env : ℕ → ℝ) :
    Annotated.value graph env 826 = (28 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 826 (.integer 28)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_827 (env : ℕ → ℝ) :
    Annotated.value graph env 827 = Annotated.value graph env 573 * Annotated.value graph env 826 := by
  simpa [Instr.value] using Annotated.value_at graph env 827 (.mul 573 826)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_828 (env : ℕ → ℝ) :
    Annotated.value graph env 828 = Annotated.value graph env 227 * Annotated.value graph env 827 := by
  simpa [Instr.value] using Annotated.value_at graph env 828 (.mul 227 827)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_829 (env : ℕ → ℝ) :
    Annotated.value graph env 829 = Annotated.value graph env 230 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 829 (.mul 230 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_830 (env : ℕ → ℝ) :
    Annotated.value graph env 830 = -Annotated.value graph env 829 := by
  simpa [Instr.value] using Annotated.value_at graph env 830 (.neg 829)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_831 (env : ℕ → ℝ) :
    Annotated.value graph env 831 = Annotated.value graph env 828 + Annotated.value graph env 830 := by
  simpa [Instr.value] using Annotated.value_at graph env 831 (.add 828 830)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_832 (env : ℕ → ℝ) :
    Annotated.value graph env 832 = Annotated.value graph env 227 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 832 (.mul 227 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_833 (env : ℕ → ℝ) :
    Annotated.value graph env 833 = Annotated.value graph env 230 * Annotated.value graph env 827 := by
  simpa [Instr.value] using Annotated.value_at graph env 833 (.mul 230 827)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_834 (env : ℕ → ℝ) :
    Annotated.value graph env 834 = Annotated.value graph env 832 + Annotated.value graph env 833 := by
  simpa [Instr.value] using Annotated.value_at graph env 834 (.add 832 833)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_835 (env : ℕ → ℝ) :
    Annotated.value graph env 835 = Annotated.value graph env 824 + Annotated.value graph env 831 := by
  simpa [Instr.value] using Annotated.value_at graph env 835 (.add 824 831)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_836 (env : ℕ → ℝ) :
    Annotated.value graph env 836 = Annotated.value graph env 825 + Annotated.value graph env 834 := by
  simpa [Instr.value] using Annotated.value_at graph env 836 (.add 825 834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_837 (env : ℕ → ℝ) :
    Annotated.value graph env 837 = (36 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 837 (.integer 36)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_838 (env : ℕ → ℝ) :
    Annotated.value graph env 838 = Annotated.value graph env 586 * Annotated.value graph env 837 := by
  simpa [Instr.value] using Annotated.value_at graph env 838 (.mul 586 837)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_839 (env : ℕ → ℝ) :
    Annotated.value graph env 839 = Annotated.value graph env 283 * Annotated.value graph env 838 := by
  simpa [Instr.value] using Annotated.value_at graph env 839 (.mul 283 838)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_840 (env : ℕ → ℝ) :
    Annotated.value graph env 840 = Annotated.value graph env 286 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 840 (.mul 286 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_841 (env : ℕ → ℝ) :
    Annotated.value graph env 841 = -Annotated.value graph env 840 := by
  simpa [Instr.value] using Annotated.value_at graph env 841 (.neg 840)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_842 (env : ℕ → ℝ) :
    Annotated.value graph env 842 = Annotated.value graph env 839 + Annotated.value graph env 841 := by
  simpa [Instr.value] using Annotated.value_at graph env 842 (.add 839 841)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_843 (env : ℕ → ℝ) :
    Annotated.value graph env 843 = Annotated.value graph env 283 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 843 (.mul 283 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_844 (env : ℕ → ℝ) :
    Annotated.value graph env 844 = Annotated.value graph env 286 * Annotated.value graph env 838 := by
  simpa [Instr.value] using Annotated.value_at graph env 844 (.mul 286 838)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_845 (env : ℕ → ℝ) :
    Annotated.value graph env 845 = Annotated.value graph env 843 + Annotated.value graph env 844 := by
  simpa [Instr.value] using Annotated.value_at graph env 845 (.add 843 844)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_846 (env : ℕ → ℝ) :
    Annotated.value graph env 846 = Annotated.value graph env 835 + Annotated.value graph env 842 := by
  simpa [Instr.value] using Annotated.value_at graph env 846 (.add 835 842)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_847 (env : ℕ → ℝ) :
    Annotated.value graph env 847 = Annotated.value graph env 836 + Annotated.value graph env 845 := by
  simpa [Instr.value] using Annotated.value_at graph env 847 (.add 836 845)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_848 (env : ℕ → ℝ) :
    Annotated.value graph env 848 = (45 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 848 (.integer 45)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_849 (env : ℕ → ℝ) :
    Annotated.value graph env 849 = Annotated.value graph env 599 * Annotated.value graph env 848 := by
  simpa [Instr.value] using Annotated.value_at graph env 849 (.mul 599 848)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_850 (env : ℕ → ℝ) :
    Annotated.value graph env 850 = Annotated.value graph env 346 * Annotated.value graph env 849 := by
  simpa [Instr.value] using Annotated.value_at graph env 850 (.mul 346 849)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_851 (env : ℕ → ℝ) :
    Annotated.value graph env 851 = Annotated.value graph env 349 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 851 (.mul 349 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_852 (env : ℕ → ℝ) :
    Annotated.value graph env 852 = -Annotated.value graph env 851 := by
  simpa [Instr.value] using Annotated.value_at graph env 852 (.neg 851)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_853 (env : ℕ → ℝ) :
    Annotated.value graph env 853 = Annotated.value graph env 850 + Annotated.value graph env 852 := by
  simpa [Instr.value] using Annotated.value_at graph env 853 (.add 850 852)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_854 (env : ℕ → ℝ) :
    Annotated.value graph env 854 = Annotated.value graph env 346 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 854 (.mul 346 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_855 (env : ℕ → ℝ) :
    Annotated.value graph env 855 = Annotated.value graph env 349 * Annotated.value graph env 849 := by
  simpa [Instr.value] using Annotated.value_at graph env 855 (.mul 349 849)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_856 (env : ℕ → ℝ) :
    Annotated.value graph env 856 = Annotated.value graph env 854 + Annotated.value graph env 855 := by
  simpa [Instr.value] using Annotated.value_at graph env 856 (.add 854 855)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_857 (env : ℕ → ℝ) :
    Annotated.value graph env 857 = Annotated.value graph env 846 + Annotated.value graph env 853 := by
  simpa [Instr.value] using Annotated.value_at graph env 857 (.add 846 853)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_858 (env : ℕ → ℝ) :
    Annotated.value graph env 858 = Annotated.value graph env 847 + Annotated.value graph env 856 := by
  simpa [Instr.value] using Annotated.value_at graph env 858 (.add 847 856)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_859 (env : ℕ → ℝ) :
    Annotated.value graph env 859 = (55 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 859 (.integer 55)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_860 (env : ℕ → ℝ) :
    Annotated.value graph env 860 = Annotated.value graph env 612 * Annotated.value graph env 859 := by
  simpa [Instr.value] using Annotated.value_at graph env 860 (.mul 612 859)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_861 (env : ℕ → ℝ) :
    Annotated.value graph env 861 = Annotated.value graph env 416 * Annotated.value graph env 860 := by
  simpa [Instr.value] using Annotated.value_at graph env 861 (.mul 416 860)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_862 (env : ℕ → ℝ) :
    Annotated.value graph env 862 = Annotated.value graph env 419 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 862 (.mul 419 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_863 (env : ℕ → ℝ) :
    Annotated.value graph env 863 = -Annotated.value graph env 862 := by
  simpa [Instr.value] using Annotated.value_at graph env 863 (.neg 862)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_864 (env : ℕ → ℝ) :
    Annotated.value graph env 864 = Annotated.value graph env 861 + Annotated.value graph env 863 := by
  simpa [Instr.value] using Annotated.value_at graph env 864 (.add 861 863)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_865 (env : ℕ → ℝ) :
    Annotated.value graph env 865 = Annotated.value graph env 416 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 865 (.mul 416 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_866 (env : ℕ → ℝ) :
    Annotated.value graph env 866 = Annotated.value graph env 419 * Annotated.value graph env 860 := by
  simpa [Instr.value] using Annotated.value_at graph env 866 (.mul 419 860)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_867 (env : ℕ → ℝ) :
    Annotated.value graph env 867 = Annotated.value graph env 865 + Annotated.value graph env 866 := by
  simpa [Instr.value] using Annotated.value_at graph env 867 (.add 865 866)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_868 (env : ℕ → ℝ) :
    Annotated.value graph env 868 = Annotated.value graph env 857 + Annotated.value graph env 864 := by
  simpa [Instr.value] using Annotated.value_at graph env 868 (.add 857 864)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_869 (env : ℕ → ℝ) :
    Annotated.value graph env 869 = Annotated.value graph env 858 + Annotated.value graph env 867 := by
  simpa [Instr.value] using Annotated.value_at graph env 869 (.add 858 867)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_870 (env : ℕ → ℝ) :
    Annotated.value graph env 870 = (66 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 870 (.integer 66)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_871 (env : ℕ → ℝ) :
    Annotated.value graph env 871 = Annotated.value graph env 625 * Annotated.value graph env 870 := by
  simpa [Instr.value] using Annotated.value_at graph env 871 (.mul 625 870)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_872 (env : ℕ → ℝ) :
    Annotated.value graph env 872 = Annotated.value graph env 493 * Annotated.value graph env 871 := by
  simpa [Instr.value] using Annotated.value_at graph env 872 (.mul 493 871)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_873 (env : ℕ → ℝ) :
    Annotated.value graph env 873 = Annotated.value graph env 496 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 873 (.mul 496 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_874 (env : ℕ → ℝ) :
    Annotated.value graph env 874 = -Annotated.value graph env 873 := by
  simpa [Instr.value] using Annotated.value_at graph env 874 (.neg 873)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_875 (env : ℕ → ℝ) :
    Annotated.value graph env 875 = Annotated.value graph env 872 + Annotated.value graph env 874 := by
  simpa [Instr.value] using Annotated.value_at graph env 875 (.add 872 874)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_876 (env : ℕ → ℝ) :
    Annotated.value graph env 876 = Annotated.value graph env 493 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 876 (.mul 493 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_877 (env : ℕ → ℝ) :
    Annotated.value graph env 877 = Annotated.value graph env 496 * Annotated.value graph env 871 := by
  simpa [Instr.value] using Annotated.value_at graph env 877 (.mul 496 871)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_878 (env : ℕ → ℝ) :
    Annotated.value graph env 878 = Annotated.value graph env 876 + Annotated.value graph env 877 := by
  simpa [Instr.value] using Annotated.value_at graph env 878 (.add 876 877)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_879 (env : ℕ → ℝ) :
    Annotated.value graph env 879 = Annotated.value graph env 868 + Annotated.value graph env 875 := by
  simpa [Instr.value] using Annotated.value_at graph env 879 (.add 868 875)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_880 (env : ℕ → ℝ) :
    Annotated.value graph env 880 = Annotated.value graph env 869 + Annotated.value graph env 878 := by
  simpa [Instr.value] using Annotated.value_at graph env 880 (.add 869 878)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_881 (env : ℕ → ℝ) :
    Annotated.value graph env 881 = env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 881 (.input 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_882 (env : ℕ → ℝ) :
    Annotated.value graph env 882 = Annotated.value graph env 879 + Annotated.value graph env 881 := by
  simpa [Instr.value] using Annotated.value_at graph env 882 (.add 879 881)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_883 (env : ℕ → ℝ) :
    Annotated.value graph env 883 = env 6 := by
  simpa [Instr.value] using Annotated.value_at graph env 883 (.input 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_884 (env : ℕ → ℝ) :
    Annotated.value graph env 884 = Annotated.value graph env 880 + Annotated.value graph env 883 := by
  simpa [Instr.value] using Annotated.value_at graph env 884 (.add 880 883)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_885 (env : ℕ → ℝ) :
    Annotated.value graph env 885 = Annotated.value graph env 4 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 885 (.mul 4 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_886 (env : ℕ → ℝ) :
    Annotated.value graph env 886 = Annotated.value graph env 3 * Annotated.value graph env 885 := by
  simpa [Instr.value] using Annotated.value_at graph env 886 (.mul 3 885)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_887 (env : ℕ → ℝ) :
    Annotated.value graph env 887 = Annotated.value graph env 886 + Annotated.value graph env 639 := by
  simpa [Instr.value] using Annotated.value_at graph env 887 (.add 886 639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_888 (env : ℕ → ℝ) :
    Annotated.value graph env 888 = Annotated.value graph env 4 * Annotated.value graph env 885 := by
  simpa [Instr.value] using Annotated.value_at graph env 888 (.mul 4 885)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_889 (env : ℕ → ℝ) :
    Annotated.value graph env 889 = Annotated.value graph env 641 + Annotated.value graph env 888 := by
  simpa [Instr.value] using Annotated.value_at graph env 889 (.add 641 888)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_890 (env : ℕ → ℝ) :
    Annotated.value graph env 890 = Annotated.value graph env 4 + Annotated.value graph env 887 := by
  simpa [Instr.value] using Annotated.value_at graph env 890 (.add 4 887)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_891 (env : ℕ → ℝ) :
    Annotated.value graph env 891 = Annotated.value graph env 4 + Annotated.value graph env 889 := by
  simpa [Instr.value] using Annotated.value_at graph env 891 (.add 4 889)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_892 (env : ℕ → ℝ) :
    Annotated.value graph env 892 = Annotated.value graph env 14 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 892 (.mul 14 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_893 (env : ℕ → ℝ) :
    Annotated.value graph env 893 = Annotated.value graph env 45 * Annotated.value graph env 892 := by
  simpa [Instr.value] using Annotated.value_at graph env 893 (.mul 45 892)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_894 (env : ℕ → ℝ) :
    Annotated.value graph env 894 = Annotated.value graph env 893 + Annotated.value graph env 649 := by
  simpa [Instr.value] using Annotated.value_at graph env 894 (.add 893 649)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_895 (env : ℕ → ℝ) :
    Annotated.value graph env 895 = Annotated.value graph env 48 * Annotated.value graph env 892 := by
  simpa [Instr.value] using Annotated.value_at graph env 895 (.mul 48 892)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_896 (env : ℕ → ℝ) :
    Annotated.value graph env 896 = Annotated.value graph env 651 + Annotated.value graph env 895 := by
  simpa [Instr.value] using Annotated.value_at graph env 896 (.add 651 895)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_897 (env : ℕ → ℝ) :
    Annotated.value graph env 897 = Annotated.value graph env 890 + Annotated.value graph env 894 := by
  simpa [Instr.value] using Annotated.value_at graph env 897 (.add 890 894)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_898 (env : ℕ → ℝ) :
    Annotated.value graph env 898 = Annotated.value graph env 891 + Annotated.value graph env 896 := by
  simpa [Instr.value] using Annotated.value_at graph env 898 (.add 891 896)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_899 (env : ℕ → ℝ) :
    Annotated.value graph env 899 = Annotated.value graph env 514 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 899 (.mul 514 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_900 (env : ℕ → ℝ) :
    Annotated.value graph env 900 = Annotated.value graph env 59 * Annotated.value graph env 899 := by
  simpa [Instr.value] using Annotated.value_at graph env 900 (.mul 59 899)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_901 (env : ℕ → ℝ) :
    Annotated.value graph env 901 = Annotated.value graph env 900 + Annotated.value graph env 659 := by
  simpa [Instr.value] using Annotated.value_at graph env 901 (.add 900 659)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_902 (env : ℕ → ℝ) :
    Annotated.value graph env 902 = Annotated.value graph env 62 * Annotated.value graph env 899 := by
  simpa [Instr.value] using Annotated.value_at graph env 902 (.mul 62 899)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_903 (env : ℕ → ℝ) :
    Annotated.value graph env 903 = Annotated.value graph env 661 + Annotated.value graph env 902 := by
  simpa [Instr.value] using Annotated.value_at graph env 903 (.add 661 902)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_904 (env : ℕ → ℝ) :
    Annotated.value graph env 904 = Annotated.value graph env 897 + Annotated.value graph env 901 := by
  simpa [Instr.value] using Annotated.value_at graph env 904 (.add 897 901)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_905 (env : ℕ → ℝ) :
    Annotated.value graph env 905 = Annotated.value graph env 898 + Annotated.value graph env 903 := by
  simpa [Instr.value] using Annotated.value_at graph env 905 (.add 898 903)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_906 (env : ℕ → ℝ) :
    Annotated.value graph env 906 = Annotated.value graph env 527 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 906 (.mul 527 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_907 (env : ℕ → ℝ) :
    Annotated.value graph env 907 = Annotated.value graph env 80 * Annotated.value graph env 906 := by
  simpa [Instr.value] using Annotated.value_at graph env 907 (.mul 80 906)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_908 (env : ℕ → ℝ) :
    Annotated.value graph env 908 = Annotated.value graph env 907 + Annotated.value graph env 669 := by
  simpa [Instr.value] using Annotated.value_at graph env 908 (.add 907 669)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_909 (env : ℕ → ℝ) :
    Annotated.value graph env 909 = Annotated.value graph env 83 * Annotated.value graph env 906 := by
  simpa [Instr.value] using Annotated.value_at graph env 909 (.mul 83 906)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_910 (env : ℕ → ℝ) :
    Annotated.value graph env 910 = Annotated.value graph env 671 + Annotated.value graph env 909 := by
  simpa [Instr.value] using Annotated.value_at graph env 910 (.add 671 909)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_911 (env : ℕ → ℝ) :
    Annotated.value graph env 911 = Annotated.value graph env 904 + Annotated.value graph env 908 := by
  simpa [Instr.value] using Annotated.value_at graph env 911 (.add 904 908)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_912 (env : ℕ → ℝ) :
    Annotated.value graph env 912 = Annotated.value graph env 905 + Annotated.value graph env 910 := by
  simpa [Instr.value] using Annotated.value_at graph env 912 (.add 905 910)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_913 (env : ℕ → ℝ) :
    Annotated.value graph env 913 = Annotated.value graph env 539 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 913 (.mul 539 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_914 (env : ℕ → ℝ) :
    Annotated.value graph env 914 = Annotated.value graph env 108 * Annotated.value graph env 913 := by
  simpa [Instr.value] using Annotated.value_at graph env 914 (.mul 108 913)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_915 (env : ℕ → ℝ) :
    Annotated.value graph env 915 = Annotated.value graph env 914 + Annotated.value graph env 679 := by
  simpa [Instr.value] using Annotated.value_at graph env 915 (.add 914 679)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_916 (env : ℕ → ℝ) :
    Annotated.value graph env 916 = Annotated.value graph env 111 * Annotated.value graph env 913 := by
  simpa [Instr.value] using Annotated.value_at graph env 916 (.mul 111 913)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_917 (env : ℕ → ℝ) :
    Annotated.value graph env 917 = Annotated.value graph env 681 + Annotated.value graph env 916 := by
  simpa [Instr.value] using Annotated.value_at graph env 917 (.add 681 916)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_918 (env : ℕ → ℝ) :
    Annotated.value graph env 918 = Annotated.value graph env 911 + Annotated.value graph env 915 := by
  simpa [Instr.value] using Annotated.value_at graph env 918 (.add 911 915)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_919 (env : ℕ → ℝ) :
    Annotated.value graph env 919 = Annotated.value graph env 912 + Annotated.value graph env 917 := by
  simpa [Instr.value] using Annotated.value_at graph env 919 (.add 912 917)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_920 (env : ℕ → ℝ) :
    Annotated.value graph env 920 = Annotated.value graph env 552 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 920 (.mul 552 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_921 (env : ℕ → ℝ) :
    Annotated.value graph env 921 = Annotated.value graph env 143 * Annotated.value graph env 920 := by
  simpa [Instr.value] using Annotated.value_at graph env 921 (.mul 143 920)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_922 (env : ℕ → ℝ) :
    Annotated.value graph env 922 = Annotated.value graph env 921 + Annotated.value graph env 689 := by
  simpa [Instr.value] using Annotated.value_at graph env 922 (.add 921 689)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_923 (env : ℕ → ℝ) :
    Annotated.value graph env 923 = Annotated.value graph env 146 * Annotated.value graph env 920 := by
  simpa [Instr.value] using Annotated.value_at graph env 923 (.mul 146 920)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_924 (env : ℕ → ℝ) :
    Annotated.value graph env 924 = Annotated.value graph env 691 + Annotated.value graph env 923 := by
  simpa [Instr.value] using Annotated.value_at graph env 924 (.add 691 923)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_925 (env : ℕ → ℝ) :
    Annotated.value graph env 925 = Annotated.value graph env 918 + Annotated.value graph env 922 := by
  simpa [Instr.value] using Annotated.value_at graph env 925 (.add 918 922)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_926 (env : ℕ → ℝ) :
    Annotated.value graph env 926 = Annotated.value graph env 919 + Annotated.value graph env 924 := by
  simpa [Instr.value] using Annotated.value_at graph env 926 (.add 919 924)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_927 (env : ℕ → ℝ) :
    Annotated.value graph env 927 = Annotated.value graph env 565 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 927 (.mul 565 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_928 (env : ℕ → ℝ) :
    Annotated.value graph env 928 = Annotated.value graph env 185 * Annotated.value graph env 927 := by
  simpa [Instr.value] using Annotated.value_at graph env 928 (.mul 185 927)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_929 (env : ℕ → ℝ) :
    Annotated.value graph env 929 = Annotated.value graph env 928 + Annotated.value graph env 699 := by
  simpa [Instr.value] using Annotated.value_at graph env 929 (.add 928 699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_930 (env : ℕ → ℝ) :
    Annotated.value graph env 930 = Annotated.value graph env 188 * Annotated.value graph env 927 := by
  simpa [Instr.value] using Annotated.value_at graph env 930 (.mul 188 927)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_931 (env : ℕ → ℝ) :
    Annotated.value graph env 931 = Annotated.value graph env 701 + Annotated.value graph env 930 := by
  simpa [Instr.value] using Annotated.value_at graph env 931 (.add 701 930)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_932 (env : ℕ → ℝ) :
    Annotated.value graph env 932 = Annotated.value graph env 925 + Annotated.value graph env 929 := by
  simpa [Instr.value] using Annotated.value_at graph env 932 (.add 925 929)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_933 (env : ℕ → ℝ) :
    Annotated.value graph env 933 = Annotated.value graph env 926 + Annotated.value graph env 931 := by
  simpa [Instr.value] using Annotated.value_at graph env 933 (.add 926 931)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_934 (env : ℕ → ℝ) :
    Annotated.value graph env 934 = Annotated.value graph env 578 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 934 (.mul 578 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_935 (env : ℕ → ℝ) :
    Annotated.value graph env 935 = Annotated.value graph env 234 * Annotated.value graph env 934 := by
  simpa [Instr.value] using Annotated.value_at graph env 935 (.mul 234 934)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_936 (env : ℕ → ℝ) :
    Annotated.value graph env 936 = Annotated.value graph env 935 + Annotated.value graph env 709 := by
  simpa [Instr.value] using Annotated.value_at graph env 936 (.add 935 709)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_937 (env : ℕ → ℝ) :
    Annotated.value graph env 937 = Annotated.value graph env 237 * Annotated.value graph env 934 := by
  simpa [Instr.value] using Annotated.value_at graph env 937 (.mul 237 934)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_938 (env : ℕ → ℝ) :
    Annotated.value graph env 938 = Annotated.value graph env 711 + Annotated.value graph env 937 := by
  simpa [Instr.value] using Annotated.value_at graph env 938 (.add 711 937)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_939 (env : ℕ → ℝ) :
    Annotated.value graph env 939 = Annotated.value graph env 932 + Annotated.value graph env 936 := by
  simpa [Instr.value] using Annotated.value_at graph env 939 (.add 932 936)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_940 (env : ℕ → ℝ) :
    Annotated.value graph env 940 = Annotated.value graph env 933 + Annotated.value graph env 938 := by
  simpa [Instr.value] using Annotated.value_at graph env 940 (.add 933 938)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_941 (env : ℕ → ℝ) :
    Annotated.value graph env 941 = Annotated.value graph env 591 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 941 (.mul 591 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_942 (env : ℕ → ℝ) :
    Annotated.value graph env 942 = Annotated.value graph env 290 * Annotated.value graph env 941 := by
  simpa [Instr.value] using Annotated.value_at graph env 942 (.mul 290 941)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_943 (env : ℕ → ℝ) :
    Annotated.value graph env 943 = Annotated.value graph env 942 + Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 943 (.add 942 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_944 (env : ℕ → ℝ) :
    Annotated.value graph env 944 = Annotated.value graph env 293 * Annotated.value graph env 941 := by
  simpa [Instr.value] using Annotated.value_at graph env 944 (.mul 293 941)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_945 (env : ℕ → ℝ) :
    Annotated.value graph env 945 = Annotated.value graph env 721 + Annotated.value graph env 944 := by
  simpa [Instr.value] using Annotated.value_at graph env 945 (.add 721 944)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_946 (env : ℕ → ℝ) :
    Annotated.value graph env 946 = Annotated.value graph env 939 + Annotated.value graph env 943 := by
  simpa [Instr.value] using Annotated.value_at graph env 946 (.add 939 943)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_947 (env : ℕ → ℝ) :
    Annotated.value graph env 947 = Annotated.value graph env 940 + Annotated.value graph env 945 := by
  simpa [Instr.value] using Annotated.value_at graph env 947 (.add 940 945)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_948 (env : ℕ → ℝ) :
    Annotated.value graph env 948 = Annotated.value graph env 604 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 948 (.mul 604 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_949 (env : ℕ → ℝ) :
    Annotated.value graph env 949 = Annotated.value graph env 353 * Annotated.value graph env 948 := by
  simpa [Instr.value] using Annotated.value_at graph env 949 (.mul 353 948)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_950 (env : ℕ → ℝ) :
    Annotated.value graph env 950 = Annotated.value graph env 949 + Annotated.value graph env 729 := by
  simpa [Instr.value] using Annotated.value_at graph env 950 (.add 949 729)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_951 (env : ℕ → ℝ) :
    Annotated.value graph env 951 = Annotated.value graph env 356 * Annotated.value graph env 948 := by
  simpa [Instr.value] using Annotated.value_at graph env 951 (.mul 356 948)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_952 (env : ℕ → ℝ) :
    Annotated.value graph env 952 = Annotated.value graph env 731 + Annotated.value graph env 951 := by
  simpa [Instr.value] using Annotated.value_at graph env 952 (.add 731 951)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_953 (env : ℕ → ℝ) :
    Annotated.value graph env 953 = Annotated.value graph env 946 + Annotated.value graph env 950 := by
  simpa [Instr.value] using Annotated.value_at graph env 953 (.add 946 950)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_954 (env : ℕ → ℝ) :
    Annotated.value graph env 954 = Annotated.value graph env 947 + Annotated.value graph env 952 := by
  simpa [Instr.value] using Annotated.value_at graph env 954 (.add 947 952)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_955 (env : ℕ → ℝ) :
    Annotated.value graph env 955 = Annotated.value graph env 617 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 955 (.mul 617 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_956 (env : ℕ → ℝ) :
    Annotated.value graph env 956 = Annotated.value graph env 423 * Annotated.value graph env 955 := by
  simpa [Instr.value] using Annotated.value_at graph env 956 (.mul 423 955)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_957 (env : ℕ → ℝ) :
    Annotated.value graph env 957 = Annotated.value graph env 956 + Annotated.value graph env 739 := by
  simpa [Instr.value] using Annotated.value_at graph env 957 (.add 956 739)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_958 (env : ℕ → ℝ) :
    Annotated.value graph env 958 = Annotated.value graph env 426 * Annotated.value graph env 955 := by
  simpa [Instr.value] using Annotated.value_at graph env 958 (.mul 426 955)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_959 (env : ℕ → ℝ) :
    Annotated.value graph env 959 = Annotated.value graph env 741 + Annotated.value graph env 958 := by
  simpa [Instr.value] using Annotated.value_at graph env 959 (.add 741 958)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_960 (env : ℕ → ℝ) :
    Annotated.value graph env 960 = Annotated.value graph env 953 + Annotated.value graph env 957 := by
  simpa [Instr.value] using Annotated.value_at graph env 960 (.add 953 957)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_961 (env : ℕ → ℝ) :
    Annotated.value graph env 961 = Annotated.value graph env 954 + Annotated.value graph env 959 := by
  simpa [Instr.value] using Annotated.value_at graph env 961 (.add 954 959)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_962 (env : ℕ → ℝ) :
    Annotated.value graph env 962 = Annotated.value graph env 630 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 962 (.mul 630 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_963 (env : ℕ → ℝ) :
    Annotated.value graph env 963 = Annotated.value graph env 500 * Annotated.value graph env 962 := by
  simpa [Instr.value] using Annotated.value_at graph env 963 (.mul 500 962)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_964 (env : ℕ → ℝ) :
    Annotated.value graph env 964 = Annotated.value graph env 963 + Annotated.value graph env 749 := by
  simpa [Instr.value] using Annotated.value_at graph env 964 (.add 963 749)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_965 (env : ℕ → ℝ) :
    Annotated.value graph env 965 = Annotated.value graph env 503 * Annotated.value graph env 962 := by
  simpa [Instr.value] using Annotated.value_at graph env 965 (.mul 503 962)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_966 (env : ℕ → ℝ) :
    Annotated.value graph env 966 = Annotated.value graph env 751 + Annotated.value graph env 965 := by
  simpa [Instr.value] using Annotated.value_at graph env 966 (.add 751 965)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_967 (env : ℕ → ℝ) :
    Annotated.value graph env 967 = Annotated.value graph env 960 + Annotated.value graph env 964 := by
  simpa [Instr.value] using Annotated.value_at graph env 967 (.add 960 964)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_968 (env : ℕ → ℝ) :
    Annotated.value graph env 968 = Annotated.value graph env 961 + Annotated.value graph env 966 := by
  simpa [Instr.value] using Annotated.value_at graph env 968 (.add 961 966)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_969 (env : ℕ → ℝ) :
    Annotated.value graph env 969 = env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 969 (.input 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_970 (env : ℕ → ℝ) :
    Annotated.value graph env 970 = Annotated.value graph env 967 + Annotated.value graph env 969 := by
  simpa [Instr.value] using Annotated.value_at graph env 970 (.add 967 969)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_971 (env : ℕ → ℝ) :
    Annotated.value graph env 971 = env 8 := by
  simpa [Instr.value] using Annotated.value_at graph env 971 (.input 8)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_972 (env : ℕ → ℝ) :
    Annotated.value graph env 972 = Annotated.value graph env 968 + Annotated.value graph env 971 := by
  simpa [Instr.value] using Annotated.value_at graph env 972 (.add 968 971)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_973 (env : ℕ → ℝ) :
    Annotated.value graph env 973 = Annotated.value graph env 505 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 973 (.mul 505 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_974 (env : ℕ → ℝ) :
    Annotated.value graph env 974 = Annotated.value graph env 3 * Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 974 (.mul 3 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_975 (env : ℕ → ℝ) :
    Annotated.value graph env 975 = Annotated.value graph env 974 + Annotated.value graph env 639 := by
  simpa [Instr.value] using Annotated.value_at graph env 975 (.add 974 639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_976 (env : ℕ → ℝ) :
    Annotated.value graph env 976 = Annotated.value graph env 4 * Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 976 (.mul 4 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_977 (env : ℕ → ℝ) :
    Annotated.value graph env 977 = Annotated.value graph env 641 + Annotated.value graph env 976 := by
  simpa [Instr.value] using Annotated.value_at graph env 977 (.add 641 976)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_978 (env : ℕ → ℝ) :
    Annotated.value graph env 978 = Annotated.value graph env 764 + Annotated.value graph env 975 := by
  simpa [Instr.value] using Annotated.value_at graph env 978 (.add 764 975)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_979 (env : ℕ → ℝ) :
    Annotated.value graph env 979 = Annotated.value graph env 765 + Annotated.value graph env 977 := by
  simpa [Instr.value] using Annotated.value_at graph env 979 (.add 765 977)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_980 (env : ℕ → ℝ) :
    Annotated.value graph env 980 = Annotated.value graph env 509 * Annotated.value graph env 782 := by
  simpa [Instr.value] using Annotated.value_at graph env 980 (.mul 509 782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_981 (env : ℕ → ℝ) :
    Annotated.value graph env 981 = Annotated.value graph env 45 * Annotated.value graph env 980 := by
  simpa [Instr.value] using Annotated.value_at graph env 981 (.mul 45 980)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_982 (env : ℕ → ℝ) :
    Annotated.value graph env 982 = Annotated.value graph env 981 + Annotated.value graph env 649 := by
  simpa [Instr.value] using Annotated.value_at graph env 982 (.add 981 649)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_983 (env : ℕ → ℝ) :
    Annotated.value graph env 983 = Annotated.value graph env 48 * Annotated.value graph env 980 := by
  simpa [Instr.value] using Annotated.value_at graph env 983 (.mul 48 980)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_984 (env : ℕ → ℝ) :
    Annotated.value graph env 984 = Annotated.value graph env 651 + Annotated.value graph env 983 := by
  simpa [Instr.value] using Annotated.value_at graph env 984 (.add 651 983)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_985 (env : ℕ → ℝ) :
    Annotated.value graph env 985 = Annotated.value graph env 978 + Annotated.value graph env 982 := by
  simpa [Instr.value] using Annotated.value_at graph env 985 (.add 978 982)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_986 (env : ℕ → ℝ) :
    Annotated.value graph env 986 = Annotated.value graph env 979 + Annotated.value graph env 984 := by
  simpa [Instr.value] using Annotated.value_at graph env 986 (.add 979 984)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_987 (env : ℕ → ℝ) :
    Annotated.value graph env 987 = (30 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 987 (.integer 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_988 (env : ℕ → ℝ) :
    Annotated.value graph env 988 = Annotated.value graph env 522 * Annotated.value graph env 987 := by
  simpa [Instr.value] using Annotated.value_at graph env 988 (.mul 522 987)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_989 (env : ℕ → ℝ) :
    Annotated.value graph env 989 = Annotated.value graph env 66 * Annotated.value graph env 988 := by
  simpa [Instr.value] using Annotated.value_at graph env 989 (.mul 66 988)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_990 (env : ℕ → ℝ) :
    Annotated.value graph env 990 = Annotated.value graph env 69 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 990 (.mul 69 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_991 (env : ℕ → ℝ) :
    Annotated.value graph env 991 = -Annotated.value graph env 990 := by
  simpa [Instr.value] using Annotated.value_at graph env 991 (.neg 990)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_992 (env : ℕ → ℝ) :
    Annotated.value graph env 992 = Annotated.value graph env 989 + Annotated.value graph env 991 := by
  simpa [Instr.value] using Annotated.value_at graph env 992 (.add 989 991)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_993 (env : ℕ → ℝ) :
    Annotated.value graph env 993 = Annotated.value graph env 66 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 993 (.mul 66 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_994 (env : ℕ → ℝ) :
    Annotated.value graph env 994 = Annotated.value graph env 69 * Annotated.value graph env 988 := by
  simpa [Instr.value] using Annotated.value_at graph env 994 (.mul 69 988)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_995 (env : ℕ → ℝ) :
    Annotated.value graph env 995 = Annotated.value graph env 993 + Annotated.value graph env 994 := by
  simpa [Instr.value] using Annotated.value_at graph env 995 (.add 993 994)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_996 (env : ℕ → ℝ) :
    Annotated.value graph env 996 = Annotated.value graph env 985 + Annotated.value graph env 992 := by
  simpa [Instr.value] using Annotated.value_at graph env 996 (.add 985 992)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_997 (env : ℕ → ℝ) :
    Annotated.value graph env 997 = Annotated.value graph env 986 + Annotated.value graph env 995 := by
  simpa [Instr.value] using Annotated.value_at graph env 997 (.add 986 995)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_998 (env : ℕ → ℝ) :
    Annotated.value graph env 998 = (90 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 998 (.integer 90)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_999 (env : ℕ → ℝ) :
    Annotated.value graph env 999 = Annotated.value graph env 534 * Annotated.value graph env 998 := by
  simpa [Instr.value] using Annotated.value_at graph env 999 (.mul 534 998)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1000 (env : ℕ → ℝ) :
    Annotated.value graph env 1000 = Annotated.value graph env 94 * Annotated.value graph env 999 := by
  simpa [Instr.value] using Annotated.value_at graph env 1000 (.mul 94 999)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1001 (env : ℕ → ℝ) :
    Annotated.value graph env 1001 = Annotated.value graph env 97 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1001 (.mul 97 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1002 (env : ℕ → ℝ) :
    Annotated.value graph env 1002 = -Annotated.value graph env 1001 := by
  simpa [Instr.value] using Annotated.value_at graph env 1002 (.neg 1001)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1003 (env : ℕ → ℝ) :
    Annotated.value graph env 1003 = Annotated.value graph env 1000 + Annotated.value graph env 1002 := by
  simpa [Instr.value] using Annotated.value_at graph env 1003 (.add 1000 1002)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1004 (env : ℕ → ℝ) :
    Annotated.value graph env 1004 = Annotated.value graph env 94 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1004 (.mul 94 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1005 (env : ℕ → ℝ) :
    Annotated.value graph env 1005 = Annotated.value graph env 97 * Annotated.value graph env 999 := by
  simpa [Instr.value] using Annotated.value_at graph env 1005 (.mul 97 999)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1006 (env : ℕ → ℝ) :
    Annotated.value graph env 1006 = Annotated.value graph env 1004 + Annotated.value graph env 1005 := by
  simpa [Instr.value] using Annotated.value_at graph env 1006 (.add 1004 1005)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1007 (env : ℕ → ℝ) :
    Annotated.value graph env 1007 = Annotated.value graph env 996 + Annotated.value graph env 1003 := by
  simpa [Instr.value] using Annotated.value_at graph env 1007 (.add 996 1003)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1008 (env : ℕ → ℝ) :
    Annotated.value graph env 1008 = Annotated.value graph env 997 + Annotated.value graph env 1006 := by
  simpa [Instr.value] using Annotated.value_at graph env 1008 (.add 997 1006)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1009 (env : ℕ → ℝ) :
    Annotated.value graph env 1009 = (210 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1009 (.integer 210)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1010 (env : ℕ → ℝ) :
    Annotated.value graph env 1010 = Annotated.value graph env 547 * Annotated.value graph env 1009 := by
  simpa [Instr.value] using Annotated.value_at graph env 1010 (.mul 547 1009)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1011 (env : ℕ → ℝ) :
    Annotated.value graph env 1011 = Annotated.value graph env 129 * Annotated.value graph env 1010 := by
  simpa [Instr.value] using Annotated.value_at graph env 1011 (.mul 129 1010)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1012 (env : ℕ → ℝ) :
    Annotated.value graph env 1012 = Annotated.value graph env 132 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1012 (.mul 132 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1013 (env : ℕ → ℝ) :
    Annotated.value graph env 1013 = -Annotated.value graph env 1012 := by
  simpa [Instr.value] using Annotated.value_at graph env 1013 (.neg 1012)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1014 (env : ℕ → ℝ) :
    Annotated.value graph env 1014 = Annotated.value graph env 1011 + Annotated.value graph env 1013 := by
  simpa [Instr.value] using Annotated.value_at graph env 1014 (.add 1011 1013)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1015 (env : ℕ → ℝ) :
    Annotated.value graph env 1015 = Annotated.value graph env 129 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1015 (.mul 129 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1016 (env : ℕ → ℝ) :
    Annotated.value graph env 1016 = Annotated.value graph env 132 * Annotated.value graph env 1010 := by
  simpa [Instr.value] using Annotated.value_at graph env 1016 (.mul 132 1010)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1017 (env : ℕ → ℝ) :
    Annotated.value graph env 1017 = Annotated.value graph env 1015 + Annotated.value graph env 1016 := by
  simpa [Instr.value] using Annotated.value_at graph env 1017 (.add 1015 1016)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1018 (env : ℕ → ℝ) :
    Annotated.value graph env 1018 = Annotated.value graph env 1007 + Annotated.value graph env 1014 := by
  simpa [Instr.value] using Annotated.value_at graph env 1018 (.add 1007 1014)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1019 (env : ℕ → ℝ) :
    Annotated.value graph env 1019 = Annotated.value graph env 1008 + Annotated.value graph env 1017 := by
  simpa [Instr.value] using Annotated.value_at graph env 1019 (.add 1008 1017)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1020 (env : ℕ → ℝ) :
    Annotated.value graph env 1020 = (420 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1020 (.integer 420)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1021 (env : ℕ → ℝ) :
    Annotated.value graph env 1021 = Annotated.value graph env 560 * Annotated.value graph env 1020 := by
  simpa [Instr.value] using Annotated.value_at graph env 1021 (.mul 560 1020)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1022 (env : ℕ → ℝ) :
    Annotated.value graph env 1022 = Annotated.value graph env 171 * Annotated.value graph env 1021 := by
  simpa [Instr.value] using Annotated.value_at graph env 1022 (.mul 171 1021)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1023 (env : ℕ → ℝ) :
    Annotated.value graph env 1023 = Annotated.value graph env 174 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1023 (.mul 174 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1024 (env : ℕ → ℝ) :
    Annotated.value graph env 1024 = -Annotated.value graph env 1023 := by
  simpa [Instr.value] using Annotated.value_at graph env 1024 (.neg 1023)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1025 (env : ℕ → ℝ) :
    Annotated.value graph env 1025 = Annotated.value graph env 1022 + Annotated.value graph env 1024 := by
  simpa [Instr.value] using Annotated.value_at graph env 1025 (.add 1022 1024)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1026 (env : ℕ → ℝ) :
    Annotated.value graph env 1026 = Annotated.value graph env 171 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1026 (.mul 171 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1027 (env : ℕ → ℝ) :
    Annotated.value graph env 1027 = Annotated.value graph env 174 * Annotated.value graph env 1021 := by
  simpa [Instr.value] using Annotated.value_at graph env 1027 (.mul 174 1021)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1028 (env : ℕ → ℝ) :
    Annotated.value graph env 1028 = Annotated.value graph env 1026 + Annotated.value graph env 1027 := by
  simpa [Instr.value] using Annotated.value_at graph env 1028 (.add 1026 1027)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1029 (env : ℕ → ℝ) :
    Annotated.value graph env 1029 = Annotated.value graph env 1018 + Annotated.value graph env 1025 := by
  simpa [Instr.value] using Annotated.value_at graph env 1029 (.add 1018 1025)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1030 (env : ℕ → ℝ) :
    Annotated.value graph env 1030 = Annotated.value graph env 1019 + Annotated.value graph env 1028 := by
  simpa [Instr.value] using Annotated.value_at graph env 1030 (.add 1019 1028)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1031 (env : ℕ → ℝ) :
    Annotated.value graph env 1031 = (756 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1031 (.integer 756)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1032 (env : ℕ → ℝ) :
    Annotated.value graph env 1032 = Annotated.value graph env 573 * Annotated.value graph env 1031 := by
  simpa [Instr.value] using Annotated.value_at graph env 1032 (.mul 573 1031)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1033 (env : ℕ → ℝ) :
    Annotated.value graph env 1033 = Annotated.value graph env 220 * Annotated.value graph env 1032 := by
  simpa [Instr.value] using Annotated.value_at graph env 1033 (.mul 220 1032)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1034 (env : ℕ → ℝ) :
    Annotated.value graph env 1034 = Annotated.value graph env 223 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1034 (.mul 223 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1035 (env : ℕ → ℝ) :
    Annotated.value graph env 1035 = -Annotated.value graph env 1034 := by
  simpa [Instr.value] using Annotated.value_at graph env 1035 (.neg 1034)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1036 (env : ℕ → ℝ) :
    Annotated.value graph env 1036 = Annotated.value graph env 1033 + Annotated.value graph env 1035 := by
  simpa [Instr.value] using Annotated.value_at graph env 1036 (.add 1033 1035)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1037 (env : ℕ → ℝ) :
    Annotated.value graph env 1037 = Annotated.value graph env 220 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1037 (.mul 220 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1038 (env : ℕ → ℝ) :
    Annotated.value graph env 1038 = Annotated.value graph env 223 * Annotated.value graph env 1032 := by
  simpa [Instr.value] using Annotated.value_at graph env 1038 (.mul 223 1032)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1039 (env : ℕ → ℝ) :
    Annotated.value graph env 1039 = Annotated.value graph env 1037 + Annotated.value graph env 1038 := by
  simpa [Instr.value] using Annotated.value_at graph env 1039 (.add 1037 1038)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1040 (env : ℕ → ℝ) :
    Annotated.value graph env 1040 = Annotated.value graph env 1029 + Annotated.value graph env 1036 := by
  simpa [Instr.value] using Annotated.value_at graph env 1040 (.add 1029 1036)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1041 (env : ℕ → ℝ) :
    Annotated.value graph env 1041 = Annotated.value graph env 1030 + Annotated.value graph env 1039 := by
  simpa [Instr.value] using Annotated.value_at graph env 1041 (.add 1030 1039)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1042 (env : ℕ → ℝ) :
    Annotated.value graph env 1042 = (1260 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1042 (.integer 1260)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1043 (env : ℕ → ℝ) :
    Annotated.value graph env 1043 = Annotated.value graph env 586 * Annotated.value graph env 1042 := by
  simpa [Instr.value] using Annotated.value_at graph env 1043 (.mul 586 1042)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1044 (env : ℕ → ℝ) :
    Annotated.value graph env 1044 = Annotated.value graph env 276 * Annotated.value graph env 1043 := by
  simpa [Instr.value] using Annotated.value_at graph env 1044 (.mul 276 1043)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1045 (env : ℕ → ℝ) :
    Annotated.value graph env 1045 = Annotated.value graph env 279 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1045 (.mul 279 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1046 (env : ℕ → ℝ) :
    Annotated.value graph env 1046 = -Annotated.value graph env 1045 := by
  simpa [Instr.value] using Annotated.value_at graph env 1046 (.neg 1045)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1047 (env : ℕ → ℝ) :
    Annotated.value graph env 1047 = Annotated.value graph env 1044 + Annotated.value graph env 1046 := by
  simpa [Instr.value] using Annotated.value_at graph env 1047 (.add 1044 1046)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1048 (env : ℕ → ℝ) :
    Annotated.value graph env 1048 = Annotated.value graph env 276 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1048 (.mul 276 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1049 (env : ℕ → ℝ) :
    Annotated.value graph env 1049 = Annotated.value graph env 279 * Annotated.value graph env 1043 := by
  simpa [Instr.value] using Annotated.value_at graph env 1049 (.mul 279 1043)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1050 (env : ℕ → ℝ) :
    Annotated.value graph env 1050 = Annotated.value graph env 1048 + Annotated.value graph env 1049 := by
  simpa [Instr.value] using Annotated.value_at graph env 1050 (.add 1048 1049)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1051 (env : ℕ → ℝ) :
    Annotated.value graph env 1051 = Annotated.value graph env 1040 + Annotated.value graph env 1047 := by
  simpa [Instr.value] using Annotated.value_at graph env 1051 (.add 1040 1047)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1052 (env : ℕ → ℝ) :
    Annotated.value graph env 1052 = Annotated.value graph env 1041 + Annotated.value graph env 1050 := by
  simpa [Instr.value] using Annotated.value_at graph env 1052 (.add 1041 1050)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1053 (env : ℕ → ℝ) :
    Annotated.value graph env 1053 = (1980 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1053 (.integer 1980)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1054 (env : ℕ → ℝ) :
    Annotated.value graph env 1054 = Annotated.value graph env 599 * Annotated.value graph env 1053 := by
  simpa [Instr.value] using Annotated.value_at graph env 1054 (.mul 599 1053)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1055 (env : ℕ → ℝ) :
    Annotated.value graph env 1055 = Annotated.value graph env 339 * Annotated.value graph env 1054 := by
  simpa [Instr.value] using Annotated.value_at graph env 1055 (.mul 339 1054)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1056 (env : ℕ → ℝ) :
    Annotated.value graph env 1056 = Annotated.value graph env 342 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1056 (.mul 342 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1057 (env : ℕ → ℝ) :
    Annotated.value graph env 1057 = -Annotated.value graph env 1056 := by
  simpa [Instr.value] using Annotated.value_at graph env 1057 (.neg 1056)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1058 (env : ℕ → ℝ) :
    Annotated.value graph env 1058 = Annotated.value graph env 1055 + Annotated.value graph env 1057 := by
  simpa [Instr.value] using Annotated.value_at graph env 1058 (.add 1055 1057)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1059 (env : ℕ → ℝ) :
    Annotated.value graph env 1059 = Annotated.value graph env 339 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1059 (.mul 339 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1060 (env : ℕ → ℝ) :
    Annotated.value graph env 1060 = Annotated.value graph env 342 * Annotated.value graph env 1054 := by
  simpa [Instr.value] using Annotated.value_at graph env 1060 (.mul 342 1054)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1061 (env : ℕ → ℝ) :
    Annotated.value graph env 1061 = Annotated.value graph env 1059 + Annotated.value graph env 1060 := by
  simpa [Instr.value] using Annotated.value_at graph env 1061 (.add 1059 1060)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1062 (env : ℕ → ℝ) :
    Annotated.value graph env 1062 = Annotated.value graph env 1051 + Annotated.value graph env 1058 := by
  simpa [Instr.value] using Annotated.value_at graph env 1062 (.add 1051 1058)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1063 (env : ℕ → ℝ) :
    Annotated.value graph env 1063 = Annotated.value graph env 1052 + Annotated.value graph env 1061 := by
  simpa [Instr.value] using Annotated.value_at graph env 1063 (.add 1052 1061)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1064 (env : ℕ → ℝ) :
    Annotated.value graph env 1064 = (2970 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1064 (.integer 2970)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1065 (env : ℕ → ℝ) :
    Annotated.value graph env 1065 = Annotated.value graph env 612 * Annotated.value graph env 1064 := by
  simpa [Instr.value] using Annotated.value_at graph env 1065 (.mul 612 1064)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1066 (env : ℕ → ℝ) :
    Annotated.value graph env 1066 = Annotated.value graph env 409 * Annotated.value graph env 1065 := by
  simpa [Instr.value] using Annotated.value_at graph env 1066 (.mul 409 1065)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1067 (env : ℕ → ℝ) :
    Annotated.value graph env 1067 = Annotated.value graph env 412 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1067 (.mul 412 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1068 (env : ℕ → ℝ) :
    Annotated.value graph env 1068 = -Annotated.value graph env 1067 := by
  simpa [Instr.value] using Annotated.value_at graph env 1068 (.neg 1067)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1069 (env : ℕ → ℝ) :
    Annotated.value graph env 1069 = Annotated.value graph env 1066 + Annotated.value graph env 1068 := by
  simpa [Instr.value] using Annotated.value_at graph env 1069 (.add 1066 1068)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1070 (env : ℕ → ℝ) :
    Annotated.value graph env 1070 = Annotated.value graph env 409 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1070 (.mul 409 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1071 (env : ℕ → ℝ) :
    Annotated.value graph env 1071 = Annotated.value graph env 412 * Annotated.value graph env 1065 := by
  simpa [Instr.value] using Annotated.value_at graph env 1071 (.mul 412 1065)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1072 (env : ℕ → ℝ) :
    Annotated.value graph env 1072 = Annotated.value graph env 1070 + Annotated.value graph env 1071 := by
  simpa [Instr.value] using Annotated.value_at graph env 1072 (.add 1070 1071)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1073 (env : ℕ → ℝ) :
    Annotated.value graph env 1073 = Annotated.value graph env 1062 + Annotated.value graph env 1069 := by
  simpa [Instr.value] using Annotated.value_at graph env 1073 (.add 1062 1069)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1074 (env : ℕ → ℝ) :
    Annotated.value graph env 1074 = Annotated.value graph env 1063 + Annotated.value graph env 1072 := by
  simpa [Instr.value] using Annotated.value_at graph env 1074 (.add 1063 1072)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1075 (env : ℕ → ℝ) :
    Annotated.value graph env 1075 = (4290 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1075 (.integer 4290)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1076 (env : ℕ → ℝ) :
    Annotated.value graph env 1076 = Annotated.value graph env 625 * Annotated.value graph env 1075 := by
  simpa [Instr.value] using Annotated.value_at graph env 1076 (.mul 625 1075)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1077 (env : ℕ → ℝ) :
    Annotated.value graph env 1077 = Annotated.value graph env 486 * Annotated.value graph env 1076 := by
  simpa [Instr.value] using Annotated.value_at graph env 1077 (.mul 486 1076)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1078 (env : ℕ → ℝ) :
    Annotated.value graph env 1078 = Annotated.value graph env 489 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1078 (.mul 489 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1079 (env : ℕ → ℝ) :
    Annotated.value graph env 1079 = -Annotated.value graph env 1078 := by
  simpa [Instr.value] using Annotated.value_at graph env 1079 (.neg 1078)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1080 (env : ℕ → ℝ) :
    Annotated.value graph env 1080 = Annotated.value graph env 1077 + Annotated.value graph env 1079 := by
  simpa [Instr.value] using Annotated.value_at graph env 1080 (.add 1077 1079)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1081 (env : ℕ → ℝ) :
    Annotated.value graph env 1081 = Annotated.value graph env 486 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1081 (.mul 486 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1082 (env : ℕ → ℝ) :
    Annotated.value graph env 1082 = Annotated.value graph env 489 * Annotated.value graph env 1076 := by
  simpa [Instr.value] using Annotated.value_at graph env 1082 (.mul 489 1076)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1083 (env : ℕ → ℝ) :
    Annotated.value graph env 1083 = Annotated.value graph env 1081 + Annotated.value graph env 1082 := by
  simpa [Instr.value] using Annotated.value_at graph env 1083 (.add 1081 1082)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1084 (env : ℕ → ℝ) :
    Annotated.value graph env 1084 = Annotated.value graph env 1073 + Annotated.value graph env 1080 := by
  simpa [Instr.value] using Annotated.value_at graph env 1084 (.add 1073 1080)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1085 (env : ℕ → ℝ) :
    Annotated.value graph env 1085 = Annotated.value graph env 1074 + Annotated.value graph env 1083 := by
  simpa [Instr.value] using Annotated.value_at graph env 1085 (.add 1074 1083)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1086 (env : ℕ → ℝ) :
    Annotated.value graph env 1086 = env 9 := by
  simpa [Instr.value] using Annotated.value_at graph env 1086 (.input 9)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1087 (env : ℕ → ℝ) :
    Annotated.value graph env 1087 = Annotated.value graph env 1084 + Annotated.value graph env 1086 := by
  simpa [Instr.value] using Annotated.value_at graph env 1087 (.add 1084 1086)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1088 (env : ℕ → ℝ) :
    Annotated.value graph env 1088 = env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1088 (.input 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1089 (env : ℕ → ℝ) :
    Annotated.value graph env 1089 = Annotated.value graph env 1085 + Annotated.value graph env 1088 := by
  simpa [Instr.value] using Annotated.value_at graph env 1089 (.add 1085 1088)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1090 (env : ℕ → ℝ) :
    Annotated.value graph env 1090 = Annotated.value graph env 3 * Annotated.value graph env 638 := by
  simpa [Instr.value] using Annotated.value_at graph env 1090 (.mul 3 638)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1091 (env : ℕ → ℝ) :
    Annotated.value graph env 1091 = Annotated.value graph env 1090 + Annotated.value graph env 639 := by
  simpa [Instr.value] using Annotated.value_at graph env 1091 (.add 1090 639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1092 (env : ℕ → ℝ) :
    Annotated.value graph env 1092 = Annotated.value graph env 4 * Annotated.value graph env 638 := by
  simpa [Instr.value] using Annotated.value_at graph env 1092 (.mul 4 638)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1093 (env : ℕ → ℝ) :
    Annotated.value graph env 1093 = Annotated.value graph env 641 + Annotated.value graph env 1092 := by
  simpa [Instr.value] using Annotated.value_at graph env 1093 (.add 641 1092)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1094 (env : ℕ → ℝ) :
    Annotated.value graph env 1094 = Annotated.value graph env 4 + Annotated.value graph env 1091 := by
  simpa [Instr.value] using Annotated.value_at graph env 1094 (.add 4 1091)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1095 (env : ℕ → ℝ) :
    Annotated.value graph env 1095 = Annotated.value graph env 4 + Annotated.value graph env 1093 := by
  simpa [Instr.value] using Annotated.value_at graph env 1095 (.add 4 1093)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1096 (env : ℕ → ℝ) :
    Annotated.value graph env 1096 = Annotated.value graph env 3 * Annotated.value graph env 892 := by
  simpa [Instr.value] using Annotated.value_at graph env 1096 (.mul 3 892)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1097 (env : ℕ → ℝ) :
    Annotated.value graph env 1097 = Annotated.value graph env 1096 + Annotated.value graph env 639 := by
  simpa [Instr.value] using Annotated.value_at graph env 1097 (.add 1096 639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1098 (env : ℕ → ℝ) :
    Annotated.value graph env 1098 = Annotated.value graph env 4 * Annotated.value graph env 892 := by
  simpa [Instr.value] using Annotated.value_at graph env 1098 (.mul 4 892)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1099 (env : ℕ → ℝ) :
    Annotated.value graph env 1099 = Annotated.value graph env 641 + Annotated.value graph env 1098 := by
  simpa [Instr.value] using Annotated.value_at graph env 1099 (.add 641 1098)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1100 (env : ℕ → ℝ) :
    Annotated.value graph env 1100 = Annotated.value graph env 1094 + Annotated.value graph env 1097 := by
  simpa [Instr.value] using Annotated.value_at graph env 1100 (.add 1094 1097)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1101 (env : ℕ → ℝ) :
    Annotated.value graph env 1101 = Annotated.value graph env 1095 + Annotated.value graph env 1099 := by
  simpa [Instr.value] using Annotated.value_at graph env 1101 (.add 1095 1099)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1102 (env : ℕ → ℝ) :
    Annotated.value graph env 1102 = Annotated.value graph env 514 * Annotated.value graph env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 1102 (.mul 514 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1103 (env : ℕ → ℝ) :
    Annotated.value graph env 1103 = Annotated.value graph env 52 * Annotated.value graph env 1102 := by
  simpa [Instr.value] using Annotated.value_at graph env 1103 (.mul 52 1102)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1104 (env : ℕ → ℝ) :
    Annotated.value graph env 1104 = Annotated.value graph env 1103 + Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 1104 (.add 1103 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1105 (env : ℕ → ℝ) :
    Annotated.value graph env 1105 = Annotated.value graph env 55 * Annotated.value graph env 1102 := by
  simpa [Instr.value] using Annotated.value_at graph env 1105 (.mul 55 1102)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1106 (env : ℕ → ℝ) :
    Annotated.value graph env 1106 = Annotated.value graph env 777 + Annotated.value graph env 1105 := by
  simpa [Instr.value] using Annotated.value_at graph env 1106 (.add 777 1105)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1107 (env : ℕ → ℝ) :
    Annotated.value graph env 1107 = Annotated.value graph env 1100 + Annotated.value graph env 1104 := by
  simpa [Instr.value] using Annotated.value_at graph env 1107 (.add 1100 1104)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1108 (env : ℕ → ℝ) :
    Annotated.value graph env 1108 = Annotated.value graph env 1101 + Annotated.value graph env 1106 := by
  simpa [Instr.value] using Annotated.value_at graph env 1108 (.add 1101 1106)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1109 (env : ℕ → ℝ) :
    Annotated.value graph env 1109 = Annotated.value graph env 527 * Annotated.value graph env 782 := by
  simpa [Instr.value] using Annotated.value_at graph env 1109 (.mul 527 782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1110 (env : ℕ → ℝ) :
    Annotated.value graph env 1110 = Annotated.value graph env 73 * Annotated.value graph env 1109 := by
  simpa [Instr.value] using Annotated.value_at graph env 1110 (.mul 73 1109)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1111 (env : ℕ → ℝ) :
    Annotated.value graph env 1111 = Annotated.value graph env 1110 + Annotated.value graph env 786 := by
  simpa [Instr.value] using Annotated.value_at graph env 1111 (.add 1110 786)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1112 (env : ℕ → ℝ) :
    Annotated.value graph env 1112 = Annotated.value graph env 76 * Annotated.value graph env 1109 := by
  simpa [Instr.value] using Annotated.value_at graph env 1112 (.mul 76 1109)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1113 (env : ℕ → ℝ) :
    Annotated.value graph env 1113 = Annotated.value graph env 788 + Annotated.value graph env 1112 := by
  simpa [Instr.value] using Annotated.value_at graph env 1113 (.add 788 1112)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1114 (env : ℕ → ℝ) :
    Annotated.value graph env 1114 = Annotated.value graph env 1107 + Annotated.value graph env 1111 := by
  simpa [Instr.value] using Annotated.value_at graph env 1114 (.add 1107 1111)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1115 (env : ℕ → ℝ) :
    Annotated.value graph env 1115 = Annotated.value graph env 1108 + Annotated.value graph env 1113 := by
  simpa [Instr.value] using Annotated.value_at graph env 1115 (.add 1108 1113)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1116 (env : ℕ → ℝ) :
    Annotated.value graph env 1116 = Annotated.value graph env 539 * Annotated.value graph env 793 := by
  simpa [Instr.value] using Annotated.value_at graph env 1116 (.mul 539 793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1117 (env : ℕ → ℝ) :
    Annotated.value graph env 1117 = Annotated.value graph env 101 * Annotated.value graph env 1116 := by
  simpa [Instr.value] using Annotated.value_at graph env 1117 (.mul 101 1116)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1118 (env : ℕ → ℝ) :
    Annotated.value graph env 1118 = Annotated.value graph env 1117 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 1118 (.add 1117 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1119 (env : ℕ → ℝ) :
    Annotated.value graph env 1119 = Annotated.value graph env 104 * Annotated.value graph env 1116 := by
  simpa [Instr.value] using Annotated.value_at graph env 1119 (.mul 104 1116)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1120 (env : ℕ → ℝ) :
    Annotated.value graph env 1120 = Annotated.value graph env 799 + Annotated.value graph env 1119 := by
  simpa [Instr.value] using Annotated.value_at graph env 1120 (.add 799 1119)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1121 (env : ℕ → ℝ) :
    Annotated.value graph env 1121 = Annotated.value graph env 1114 + Annotated.value graph env 1118 := by
  simpa [Instr.value] using Annotated.value_at graph env 1121 (.add 1114 1118)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1122 (env : ℕ → ℝ) :
    Annotated.value graph env 1122 = Annotated.value graph env 1115 + Annotated.value graph env 1120 := by
  simpa [Instr.value] using Annotated.value_at graph env 1122 (.add 1115 1120)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1123 (env : ℕ → ℝ) :
    Annotated.value graph env 1123 = Annotated.value graph env 552 * Annotated.value graph env 804 := by
  simpa [Instr.value] using Annotated.value_at graph env 1123 (.mul 552 804)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1124 (env : ℕ → ℝ) :
    Annotated.value graph env 1124 = Annotated.value graph env 136 * Annotated.value graph env 1123 := by
  simpa [Instr.value] using Annotated.value_at graph env 1124 (.mul 136 1123)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1125 (env : ℕ → ℝ) :
    Annotated.value graph env 1125 = Annotated.value graph env 1124 + Annotated.value graph env 808 := by
  simpa [Instr.value] using Annotated.value_at graph env 1125 (.add 1124 808)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1126 (env : ℕ → ℝ) :
    Annotated.value graph env 1126 = Annotated.value graph env 139 * Annotated.value graph env 1123 := by
  simpa [Instr.value] using Annotated.value_at graph env 1126 (.mul 139 1123)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1127 (env : ℕ → ℝ) :
    Annotated.value graph env 1127 = Annotated.value graph env 810 + Annotated.value graph env 1126 := by
  simpa [Instr.value] using Annotated.value_at graph env 1127 (.add 810 1126)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1128 (env : ℕ → ℝ) :
    Annotated.value graph env 1128 = Annotated.value graph env 1121 + Annotated.value graph env 1125 := by
  simpa [Instr.value] using Annotated.value_at graph env 1128 (.add 1121 1125)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1129 (env : ℕ → ℝ) :
    Annotated.value graph env 1129 = Annotated.value graph env 1122 + Annotated.value graph env 1127 := by
  simpa [Instr.value] using Annotated.value_at graph env 1129 (.add 1122 1127)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1130 (env : ℕ → ℝ) :
    Annotated.value graph env 1130 = Annotated.value graph env 565 * Annotated.value graph env 815 := by
  simpa [Instr.value] using Annotated.value_at graph env 1130 (.mul 565 815)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1131 (env : ℕ → ℝ) :
    Annotated.value graph env 1131 = Annotated.value graph env 178 * Annotated.value graph env 1130 := by
  simpa [Instr.value] using Annotated.value_at graph env 1131 (.mul 178 1130)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1132 (env : ℕ → ℝ) :
    Annotated.value graph env 1132 = Annotated.value graph env 1131 + Annotated.value graph env 819 := by
  simpa [Instr.value] using Annotated.value_at graph env 1132 (.add 1131 819)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1133 (env : ℕ → ℝ) :
    Annotated.value graph env 1133 = Annotated.value graph env 181 * Annotated.value graph env 1130 := by
  simpa [Instr.value] using Annotated.value_at graph env 1133 (.mul 181 1130)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1134 (env : ℕ → ℝ) :
    Annotated.value graph env 1134 = Annotated.value graph env 821 + Annotated.value graph env 1133 := by
  simpa [Instr.value] using Annotated.value_at graph env 1134 (.add 821 1133)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1135 (env : ℕ → ℝ) :
    Annotated.value graph env 1135 = Annotated.value graph env 1128 + Annotated.value graph env 1132 := by
  simpa [Instr.value] using Annotated.value_at graph env 1135 (.add 1128 1132)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1136 (env : ℕ → ℝ) :
    Annotated.value graph env 1136 = Annotated.value graph env 1129 + Annotated.value graph env 1134 := by
  simpa [Instr.value] using Annotated.value_at graph env 1136 (.add 1129 1134)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1137 (env : ℕ → ℝ) :
    Annotated.value graph env 1137 = Annotated.value graph env 578 * Annotated.value graph env 826 := by
  simpa [Instr.value] using Annotated.value_at graph env 1137 (.mul 578 826)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1138 (env : ℕ → ℝ) :
    Annotated.value graph env 1138 = Annotated.value graph env 227 * Annotated.value graph env 1137 := by
  simpa [Instr.value] using Annotated.value_at graph env 1138 (.mul 227 1137)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1139 (env : ℕ → ℝ) :
    Annotated.value graph env 1139 = Annotated.value graph env 1138 + Annotated.value graph env 830 := by
  simpa [Instr.value] using Annotated.value_at graph env 1139 (.add 1138 830)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1140 (env : ℕ → ℝ) :
    Annotated.value graph env 1140 = Annotated.value graph env 230 * Annotated.value graph env 1137 := by
  simpa [Instr.value] using Annotated.value_at graph env 1140 (.mul 230 1137)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1141 (env : ℕ → ℝ) :
    Annotated.value graph env 1141 = Annotated.value graph env 832 + Annotated.value graph env 1140 := by
  simpa [Instr.value] using Annotated.value_at graph env 1141 (.add 832 1140)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1142 (env : ℕ → ℝ) :
    Annotated.value graph env 1142 = Annotated.value graph env 1135 + Annotated.value graph env 1139 := by
  simpa [Instr.value] using Annotated.value_at graph env 1142 (.add 1135 1139)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1143 (env : ℕ → ℝ) :
    Annotated.value graph env 1143 = Annotated.value graph env 1136 + Annotated.value graph env 1141 := by
  simpa [Instr.value] using Annotated.value_at graph env 1143 (.add 1136 1141)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1144 (env : ℕ → ℝ) :
    Annotated.value graph env 1144 = Annotated.value graph env 591 * Annotated.value graph env 837 := by
  simpa [Instr.value] using Annotated.value_at graph env 1144 (.mul 591 837)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1145 (env : ℕ → ℝ) :
    Annotated.value graph env 1145 = Annotated.value graph env 283 * Annotated.value graph env 1144 := by
  simpa [Instr.value] using Annotated.value_at graph env 1145 (.mul 283 1144)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1146 (env : ℕ → ℝ) :
    Annotated.value graph env 1146 = Annotated.value graph env 1145 + Annotated.value graph env 841 := by
  simpa [Instr.value] using Annotated.value_at graph env 1146 (.add 1145 841)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1147 (env : ℕ → ℝ) :
    Annotated.value graph env 1147 = Annotated.value graph env 286 * Annotated.value graph env 1144 := by
  simpa [Instr.value] using Annotated.value_at graph env 1147 (.mul 286 1144)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1148 (env : ℕ → ℝ) :
    Annotated.value graph env 1148 = Annotated.value graph env 843 + Annotated.value graph env 1147 := by
  simpa [Instr.value] using Annotated.value_at graph env 1148 (.add 843 1147)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1149 (env : ℕ → ℝ) :
    Annotated.value graph env 1149 = Annotated.value graph env 1142 + Annotated.value graph env 1146 := by
  simpa [Instr.value] using Annotated.value_at graph env 1149 (.add 1142 1146)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1150 (env : ℕ → ℝ) :
    Annotated.value graph env 1150 = Annotated.value graph env 1143 + Annotated.value graph env 1148 := by
  simpa [Instr.value] using Annotated.value_at graph env 1150 (.add 1143 1148)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1151 (env : ℕ → ℝ) :
    Annotated.value graph env 1151 = Annotated.value graph env 604 * Annotated.value graph env 848 := by
  simpa [Instr.value] using Annotated.value_at graph env 1151 (.mul 604 848)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1152 (env : ℕ → ℝ) :
    Annotated.value graph env 1152 = Annotated.value graph env 346 * Annotated.value graph env 1151 := by
  simpa [Instr.value] using Annotated.value_at graph env 1152 (.mul 346 1151)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1153 (env : ℕ → ℝ) :
    Annotated.value graph env 1153 = Annotated.value graph env 1152 + Annotated.value graph env 852 := by
  simpa [Instr.value] using Annotated.value_at graph env 1153 (.add 1152 852)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1154 (env : ℕ → ℝ) :
    Annotated.value graph env 1154 = Annotated.value graph env 349 * Annotated.value graph env 1151 := by
  simpa [Instr.value] using Annotated.value_at graph env 1154 (.mul 349 1151)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1155 (env : ℕ → ℝ) :
    Annotated.value graph env 1155 = Annotated.value graph env 854 + Annotated.value graph env 1154 := by
  simpa [Instr.value] using Annotated.value_at graph env 1155 (.add 854 1154)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1156 (env : ℕ → ℝ) :
    Annotated.value graph env 1156 = Annotated.value graph env 1149 + Annotated.value graph env 1153 := by
  simpa [Instr.value] using Annotated.value_at graph env 1156 (.add 1149 1153)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1157 (env : ℕ → ℝ) :
    Annotated.value graph env 1157 = Annotated.value graph env 1150 + Annotated.value graph env 1155 := by
  simpa [Instr.value] using Annotated.value_at graph env 1157 (.add 1150 1155)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1158 (env : ℕ → ℝ) :
    Annotated.value graph env 1158 = Annotated.value graph env 617 * Annotated.value graph env 859 := by
  simpa [Instr.value] using Annotated.value_at graph env 1158 (.mul 617 859)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1159 (env : ℕ → ℝ) :
    Annotated.value graph env 1159 = Annotated.value graph env 416 * Annotated.value graph env 1158 := by
  simpa [Instr.value] using Annotated.value_at graph env 1159 (.mul 416 1158)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1160 (env : ℕ → ℝ) :
    Annotated.value graph env 1160 = Annotated.value graph env 1159 + Annotated.value graph env 863 := by
  simpa [Instr.value] using Annotated.value_at graph env 1160 (.add 1159 863)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1161 (env : ℕ → ℝ) :
    Annotated.value graph env 1161 = Annotated.value graph env 419 * Annotated.value graph env 1158 := by
  simpa [Instr.value] using Annotated.value_at graph env 1161 (.mul 419 1158)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1162 (env : ℕ → ℝ) :
    Annotated.value graph env 1162 = Annotated.value graph env 865 + Annotated.value graph env 1161 := by
  simpa [Instr.value] using Annotated.value_at graph env 1162 (.add 865 1161)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1163 (env : ℕ → ℝ) :
    Annotated.value graph env 1163 = Annotated.value graph env 1156 + Annotated.value graph env 1160 := by
  simpa [Instr.value] using Annotated.value_at graph env 1163 (.add 1156 1160)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1164 (env : ℕ → ℝ) :
    Annotated.value graph env 1164 = Annotated.value graph env 1157 + Annotated.value graph env 1162 := by
  simpa [Instr.value] using Annotated.value_at graph env 1164 (.add 1157 1162)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1165 (env : ℕ → ℝ) :
    Annotated.value graph env 1165 = Annotated.value graph env 630 * Annotated.value graph env 870 := by
  simpa [Instr.value] using Annotated.value_at graph env 1165 (.mul 630 870)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1166 (env : ℕ → ℝ) :
    Annotated.value graph env 1166 = Annotated.value graph env 493 * Annotated.value graph env 1165 := by
  simpa [Instr.value] using Annotated.value_at graph env 1166 (.mul 493 1165)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1167 (env : ℕ → ℝ) :
    Annotated.value graph env 1167 = Annotated.value graph env 1166 + Annotated.value graph env 874 := by
  simpa [Instr.value] using Annotated.value_at graph env 1167 (.add 1166 874)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1168 (env : ℕ → ℝ) :
    Annotated.value graph env 1168 = Annotated.value graph env 496 * Annotated.value graph env 1165 := by
  simpa [Instr.value] using Annotated.value_at graph env 1168 (.mul 496 1165)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1169 (env : ℕ → ℝ) :
    Annotated.value graph env 1169 = Annotated.value graph env 876 + Annotated.value graph env 1168 := by
  simpa [Instr.value] using Annotated.value_at graph env 1169 (.add 876 1168)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1170 (env : ℕ → ℝ) :
    Annotated.value graph env 1170 = Annotated.value graph env 1163 + Annotated.value graph env 1167 := by
  simpa [Instr.value] using Annotated.value_at graph env 1170 (.add 1163 1167)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1171 (env : ℕ → ℝ) :
    Annotated.value graph env 1171 = Annotated.value graph env 1164 + Annotated.value graph env 1169 := by
  simpa [Instr.value] using Annotated.value_at graph env 1171 (.add 1164 1169)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1172 (env : ℕ → ℝ) :
    Annotated.value graph env 1172 = env 11 := by
  simpa [Instr.value] using Annotated.value_at graph env 1172 (.input 11)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1173 (env : ℕ → ℝ) :
    Annotated.value graph env 1173 = Annotated.value graph env 1170 + Annotated.value graph env 1172 := by
  simpa [Instr.value] using Annotated.value_at graph env 1173 (.add 1170 1172)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1174 (env : ℕ → ℝ) :
    Annotated.value graph env 1174 = env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1174 (.input 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1175 (env : ℕ → ℝ) :
    Annotated.value graph env 1175 = Annotated.value graph env 1171 + Annotated.value graph env 1174 := by
  simpa [Instr.value] using Annotated.value_at graph env 1175 (.add 1171 1174)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1176 (env : ℕ → ℝ) :
    Annotated.value graph env 1176 = Annotated.value graph env 45 * Annotated.value graph env 885 := by
  simpa [Instr.value] using Annotated.value_at graph env 1176 (.mul 45 885)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1177 (env : ℕ → ℝ) :
    Annotated.value graph env 1177 = Annotated.value graph env 1176 + Annotated.value graph env 649 := by
  simpa [Instr.value] using Annotated.value_at graph env 1177 (.add 1176 649)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1178 (env : ℕ → ℝ) :
    Annotated.value graph env 1178 = Annotated.value graph env 48 * Annotated.value graph env 885 := by
  simpa [Instr.value] using Annotated.value_at graph env 1178 (.mul 48 885)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1179 (env : ℕ → ℝ) :
    Annotated.value graph env 1179 = Annotated.value graph env 651 + Annotated.value graph env 1178 := by
  simpa [Instr.value] using Annotated.value_at graph env 1179 (.add 651 1178)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1180 (env : ℕ → ℝ) :
    Annotated.value graph env 1180 = Annotated.value graph env 890 + Annotated.value graph env 1177 := by
  simpa [Instr.value] using Annotated.value_at graph env 1180 (.add 890 1177)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1181 (env : ℕ → ℝ) :
    Annotated.value graph env 1181 = Annotated.value graph env 891 + Annotated.value graph env 1179 := by
  simpa [Instr.value] using Annotated.value_at graph env 1181 (.add 891 1179)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1182 (env : ℕ → ℝ) :
    Annotated.value graph env 1182 = Annotated.value graph env 519 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1182 (.mul 519 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1183 (env : ℕ → ℝ) :
    Annotated.value graph env 1183 = Annotated.value graph env 59 * Annotated.value graph env 1182 := by
  simpa [Instr.value] using Annotated.value_at graph env 1183 (.mul 59 1182)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1184 (env : ℕ → ℝ) :
    Annotated.value graph env 1184 = Annotated.value graph env 1183 + Annotated.value graph env 659 := by
  simpa [Instr.value] using Annotated.value_at graph env 1184 (.add 1183 659)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1185 (env : ℕ → ℝ) :
    Annotated.value graph env 1185 = Annotated.value graph env 62 * Annotated.value graph env 1182 := by
  simpa [Instr.value] using Annotated.value_at graph env 1185 (.mul 62 1182)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1186 (env : ℕ → ℝ) :
    Annotated.value graph env 1186 = Annotated.value graph env 661 + Annotated.value graph env 1185 := by
  simpa [Instr.value] using Annotated.value_at graph env 1186 (.add 661 1185)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1187 (env : ℕ → ℝ) :
    Annotated.value graph env 1187 = Annotated.value graph env 1180 + Annotated.value graph env 1184 := by
  simpa [Instr.value] using Annotated.value_at graph env 1187 (.add 1180 1184)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1188 (env : ℕ → ℝ) :
    Annotated.value graph env 1188 = Annotated.value graph env 1181 + Annotated.value graph env 1186 := by
  simpa [Instr.value] using Annotated.value_at graph env 1188 (.add 1181 1186)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1189 (env : ℕ → ℝ) :
    Annotated.value graph env 1189 = Annotated.value graph env 531 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1189 (.mul 531 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1190 (env : ℕ → ℝ) :
    Annotated.value graph env 1190 = Annotated.value graph env 80 * Annotated.value graph env 1189 := by
  simpa [Instr.value] using Annotated.value_at graph env 1190 (.mul 80 1189)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1191 (env : ℕ → ℝ) :
    Annotated.value graph env 1191 = Annotated.value graph env 1190 + Annotated.value graph env 669 := by
  simpa [Instr.value] using Annotated.value_at graph env 1191 (.add 1190 669)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1192 (env : ℕ → ℝ) :
    Annotated.value graph env 1192 = Annotated.value graph env 83 * Annotated.value graph env 1189 := by
  simpa [Instr.value] using Annotated.value_at graph env 1192 (.mul 83 1189)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1193 (env : ℕ → ℝ) :
    Annotated.value graph env 1193 = Annotated.value graph env 671 + Annotated.value graph env 1192 := by
  simpa [Instr.value] using Annotated.value_at graph env 1193 (.add 671 1192)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1194 (env : ℕ → ℝ) :
    Annotated.value graph env 1194 = Annotated.value graph env 1187 + Annotated.value graph env 1191 := by
  simpa [Instr.value] using Annotated.value_at graph env 1194 (.add 1187 1191)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1195 (env : ℕ → ℝ) :
    Annotated.value graph env 1195 = Annotated.value graph env 1188 + Annotated.value graph env 1193 := by
  simpa [Instr.value] using Annotated.value_at graph env 1195 (.add 1188 1193)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1196 (env : ℕ → ℝ) :
    Annotated.value graph env 1196 = Annotated.value graph env 544 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1196 (.mul 544 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1197 (env : ℕ → ℝ) :
    Annotated.value graph env 1197 = Annotated.value graph env 108 * Annotated.value graph env 1196 := by
  simpa [Instr.value] using Annotated.value_at graph env 1197 (.mul 108 1196)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1198 (env : ℕ → ℝ) :
    Annotated.value graph env 1198 = Annotated.value graph env 1197 + Annotated.value graph env 679 := by
  simpa [Instr.value] using Annotated.value_at graph env 1198 (.add 1197 679)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1199 (env : ℕ → ℝ) :
    Annotated.value graph env 1199 = Annotated.value graph env 111 * Annotated.value graph env 1196 := by
  simpa [Instr.value] using Annotated.value_at graph env 1199 (.mul 111 1196)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1200 (env : ℕ → ℝ) :
    Annotated.value graph env 1200 = Annotated.value graph env 681 + Annotated.value graph env 1199 := by
  simpa [Instr.value] using Annotated.value_at graph env 1200 (.add 681 1199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1201 (env : ℕ → ℝ) :
    Annotated.value graph env 1201 = Annotated.value graph env 1194 + Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1201 (.add 1194 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1202 (env : ℕ → ℝ) :
    Annotated.value graph env 1202 = Annotated.value graph env 1195 + Annotated.value graph env 1200 := by
  simpa [Instr.value] using Annotated.value_at graph env 1202 (.add 1195 1200)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1203 (env : ℕ → ℝ) :
    Annotated.value graph env 1203 = Annotated.value graph env 557 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1203 (.mul 557 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1204 (env : ℕ → ℝ) :
    Annotated.value graph env 1204 = Annotated.value graph env 143 * Annotated.value graph env 1203 := by
  simpa [Instr.value] using Annotated.value_at graph env 1204 (.mul 143 1203)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1205 (env : ℕ → ℝ) :
    Annotated.value graph env 1205 = Annotated.value graph env 1204 + Annotated.value graph env 689 := by
  simpa [Instr.value] using Annotated.value_at graph env 1205 (.add 1204 689)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1206 (env : ℕ → ℝ) :
    Annotated.value graph env 1206 = Annotated.value graph env 146 * Annotated.value graph env 1203 := by
  simpa [Instr.value] using Annotated.value_at graph env 1206 (.mul 146 1203)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1207 (env : ℕ → ℝ) :
    Annotated.value graph env 1207 = Annotated.value graph env 691 + Annotated.value graph env 1206 := by
  simpa [Instr.value] using Annotated.value_at graph env 1207 (.add 691 1206)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1208 (env : ℕ → ℝ) :
    Annotated.value graph env 1208 = Annotated.value graph env 1201 + Annotated.value graph env 1205 := by
  simpa [Instr.value] using Annotated.value_at graph env 1208 (.add 1201 1205)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1209 (env : ℕ → ℝ) :
    Annotated.value graph env 1209 = Annotated.value graph env 1202 + Annotated.value graph env 1207 := by
  simpa [Instr.value] using Annotated.value_at graph env 1209 (.add 1202 1207)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1210 (env : ℕ → ℝ) :
    Annotated.value graph env 1210 = Annotated.value graph env 570 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1210 (.mul 570 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1211 (env : ℕ → ℝ) :
    Annotated.value graph env 1211 = Annotated.value graph env 185 * Annotated.value graph env 1210 := by
  simpa [Instr.value] using Annotated.value_at graph env 1211 (.mul 185 1210)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1212 (env : ℕ → ℝ) :
    Annotated.value graph env 1212 = Annotated.value graph env 1211 + Annotated.value graph env 699 := by
  simpa [Instr.value] using Annotated.value_at graph env 1212 (.add 1211 699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1213 (env : ℕ → ℝ) :
    Annotated.value graph env 1213 = Annotated.value graph env 188 * Annotated.value graph env 1210 := by
  simpa [Instr.value] using Annotated.value_at graph env 1213 (.mul 188 1210)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1214 (env : ℕ → ℝ) :
    Annotated.value graph env 1214 = Annotated.value graph env 701 + Annotated.value graph env 1213 := by
  simpa [Instr.value] using Annotated.value_at graph env 1214 (.add 701 1213)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1215 (env : ℕ → ℝ) :
    Annotated.value graph env 1215 = Annotated.value graph env 1208 + Annotated.value graph env 1212 := by
  simpa [Instr.value] using Annotated.value_at graph env 1215 (.add 1208 1212)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1216 (env : ℕ → ℝ) :
    Annotated.value graph env 1216 = Annotated.value graph env 1209 + Annotated.value graph env 1214 := by
  simpa [Instr.value] using Annotated.value_at graph env 1216 (.add 1209 1214)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1217 (env : ℕ → ℝ) :
    Annotated.value graph env 1217 = Annotated.value graph env 583 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1217 (.mul 583 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1218 (env : ℕ → ℝ) :
    Annotated.value graph env 1218 = Annotated.value graph env 234 * Annotated.value graph env 1217 := by
  simpa [Instr.value] using Annotated.value_at graph env 1218 (.mul 234 1217)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1219 (env : ℕ → ℝ) :
    Annotated.value graph env 1219 = Annotated.value graph env 1218 + Annotated.value graph env 709 := by
  simpa [Instr.value] using Annotated.value_at graph env 1219 (.add 1218 709)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1220 (env : ℕ → ℝ) :
    Annotated.value graph env 1220 = Annotated.value graph env 237 * Annotated.value graph env 1217 := by
  simpa [Instr.value] using Annotated.value_at graph env 1220 (.mul 237 1217)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1221 (env : ℕ → ℝ) :
    Annotated.value graph env 1221 = Annotated.value graph env 711 + Annotated.value graph env 1220 := by
  simpa [Instr.value] using Annotated.value_at graph env 1221 (.add 711 1220)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1222 (env : ℕ → ℝ) :
    Annotated.value graph env 1222 = Annotated.value graph env 1215 + Annotated.value graph env 1219 := by
  simpa [Instr.value] using Annotated.value_at graph env 1222 (.add 1215 1219)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1223 (env : ℕ → ℝ) :
    Annotated.value graph env 1223 = Annotated.value graph env 1216 + Annotated.value graph env 1221 := by
  simpa [Instr.value] using Annotated.value_at graph env 1223 (.add 1216 1221)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1224 (env : ℕ → ℝ) :
    Annotated.value graph env 1224 = Annotated.value graph env 596 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1224 (.mul 596 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1225 (env : ℕ → ℝ) :
    Annotated.value graph env 1225 = Annotated.value graph env 290 * Annotated.value graph env 1224 := by
  simpa [Instr.value] using Annotated.value_at graph env 1225 (.mul 290 1224)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1226 (env : ℕ → ℝ) :
    Annotated.value graph env 1226 = Annotated.value graph env 1225 + Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 1226 (.add 1225 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1227 (env : ℕ → ℝ) :
    Annotated.value graph env 1227 = Annotated.value graph env 293 * Annotated.value graph env 1224 := by
  simpa [Instr.value] using Annotated.value_at graph env 1227 (.mul 293 1224)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1228 (env : ℕ → ℝ) :
    Annotated.value graph env 1228 = Annotated.value graph env 721 + Annotated.value graph env 1227 := by
  simpa [Instr.value] using Annotated.value_at graph env 1228 (.add 721 1227)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1229 (env : ℕ → ℝ) :
    Annotated.value graph env 1229 = Annotated.value graph env 1222 + Annotated.value graph env 1226 := by
  simpa [Instr.value] using Annotated.value_at graph env 1229 (.add 1222 1226)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1230 (env : ℕ → ℝ) :
    Annotated.value graph env 1230 = Annotated.value graph env 1223 + Annotated.value graph env 1228 := by
  simpa [Instr.value] using Annotated.value_at graph env 1230 (.add 1223 1228)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1231 (env : ℕ → ℝ) :
    Annotated.value graph env 1231 = Annotated.value graph env 609 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1231 (.mul 609 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1232 (env : ℕ → ℝ) :
    Annotated.value graph env 1232 = Annotated.value graph env 353 * Annotated.value graph env 1231 := by
  simpa [Instr.value] using Annotated.value_at graph env 1232 (.mul 353 1231)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1233 (env : ℕ → ℝ) :
    Annotated.value graph env 1233 = Annotated.value graph env 1232 + Annotated.value graph env 729 := by
  simpa [Instr.value] using Annotated.value_at graph env 1233 (.add 1232 729)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1234 (env : ℕ → ℝ) :
    Annotated.value graph env 1234 = Annotated.value graph env 356 * Annotated.value graph env 1231 := by
  simpa [Instr.value] using Annotated.value_at graph env 1234 (.mul 356 1231)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1235 (env : ℕ → ℝ) :
    Annotated.value graph env 1235 = Annotated.value graph env 731 + Annotated.value graph env 1234 := by
  simpa [Instr.value] using Annotated.value_at graph env 1235 (.add 731 1234)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1236 (env : ℕ → ℝ) :
    Annotated.value graph env 1236 = Annotated.value graph env 1229 + Annotated.value graph env 1233 := by
  simpa [Instr.value] using Annotated.value_at graph env 1236 (.add 1229 1233)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1237 (env : ℕ → ℝ) :
    Annotated.value graph env 1237 = Annotated.value graph env 1230 + Annotated.value graph env 1235 := by
  simpa [Instr.value] using Annotated.value_at graph env 1237 (.add 1230 1235)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1238 (env : ℕ → ℝ) :
    Annotated.value graph env 1238 = Annotated.value graph env 622 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1238 (.mul 622 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1239 (env : ℕ → ℝ) :
    Annotated.value graph env 1239 = Annotated.value graph env 423 * Annotated.value graph env 1238 := by
  simpa [Instr.value] using Annotated.value_at graph env 1239 (.mul 423 1238)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1240 (env : ℕ → ℝ) :
    Annotated.value graph env 1240 = Annotated.value graph env 1239 + Annotated.value graph env 739 := by
  simpa [Instr.value] using Annotated.value_at graph env 1240 (.add 1239 739)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1241 (env : ℕ → ℝ) :
    Annotated.value graph env 1241 = Annotated.value graph env 426 * Annotated.value graph env 1238 := by
  simpa [Instr.value] using Annotated.value_at graph env 1241 (.mul 426 1238)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1242 (env : ℕ → ℝ) :
    Annotated.value graph env 1242 = Annotated.value graph env 741 + Annotated.value graph env 1241 := by
  simpa [Instr.value] using Annotated.value_at graph env 1242 (.add 741 1241)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1243 (env : ℕ → ℝ) :
    Annotated.value graph env 1243 = Annotated.value graph env 1236 + Annotated.value graph env 1240 := by
  simpa [Instr.value] using Annotated.value_at graph env 1243 (.add 1236 1240)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1244 (env : ℕ → ℝ) :
    Annotated.value graph env 1244 = Annotated.value graph env 1237 + Annotated.value graph env 1242 := by
  simpa [Instr.value] using Annotated.value_at graph env 1244 (.add 1237 1242)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1245 (env : ℕ → ℝ) :
    Annotated.value graph env 1245 = Annotated.value graph env 635 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1245 (.mul 635 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1246 (env : ℕ → ℝ) :
    Annotated.value graph env 1246 = Annotated.value graph env 500 * Annotated.value graph env 1245 := by
  simpa [Instr.value] using Annotated.value_at graph env 1246 (.mul 500 1245)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1247 (env : ℕ → ℝ) :
    Annotated.value graph env 1247 = Annotated.value graph env 1246 + Annotated.value graph env 749 := by
  simpa [Instr.value] using Annotated.value_at graph env 1247 (.add 1246 749)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1248 (env : ℕ → ℝ) :
    Annotated.value graph env 1248 = Annotated.value graph env 503 * Annotated.value graph env 1245 := by
  simpa [Instr.value] using Annotated.value_at graph env 1248 (.mul 503 1245)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1249 (env : ℕ → ℝ) :
    Annotated.value graph env 1249 = Annotated.value graph env 751 + Annotated.value graph env 1248 := by
  simpa [Instr.value] using Annotated.value_at graph env 1249 (.add 751 1248)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1250 (env : ℕ → ℝ) :
    Annotated.value graph env 1250 = Annotated.value graph env 1243 + Annotated.value graph env 1247 := by
  simpa [Instr.value] using Annotated.value_at graph env 1250 (.add 1243 1247)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1251 (env : ℕ → ℝ) :
    Annotated.value graph env 1251 = Annotated.value graph env 1244 + Annotated.value graph env 1249 := by
  simpa [Instr.value] using Annotated.value_at graph env 1251 (.add 1244 1249)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1252 (env : ℕ → ℝ) :
    Annotated.value graph env 1252 = env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1252 (.input 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1253 (env : ℕ → ℝ) :
    Annotated.value graph env 1253 = Annotated.value graph env 1250 + Annotated.value graph env 1252 := by
  simpa [Instr.value] using Annotated.value_at graph env 1253 (.add 1250 1252)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1254 (env : ℕ → ℝ) :
    Annotated.value graph env 1254 = env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1254 (.input 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1255 (env : ℕ → ℝ) :
    Annotated.value graph env 1255 = Annotated.value graph env 1251 + Annotated.value graph env 1254 := by
  simpa [Instr.value] using Annotated.value_at graph env 1255 (.add 1251 1254)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1256 (env : ℕ → ℝ) :
    Annotated.value graph env 1256 = Annotated.value graph env 882 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1256 (.mul 882 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1257 (env : ℕ → ℝ) :
    Annotated.value graph env 1257 = Annotated.value graph env 884 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1257 (.mul 884 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1258 (env : ℕ → ℝ) :
    Annotated.value graph env 1258 = -Annotated.value graph env 1257 := by
  simpa [Instr.value] using Annotated.value_at graph env 1258 (.neg 1257)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1259 (env : ℕ → ℝ) :
    Annotated.value graph env 1259 = Annotated.value graph env 1256 + Annotated.value graph env 1258 := by
  simpa [Instr.value] using Annotated.value_at graph env 1259 (.add 1256 1258)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1260 (env : ℕ → ℝ) :
    Annotated.value graph env 1260 = Annotated.value graph env 882 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1260 (.mul 882 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1261 (env : ℕ → ℝ) :
    Annotated.value graph env 1261 = Annotated.value graph env 884 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1261 (.mul 884 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1262 (env : ℕ → ℝ) :
    Annotated.value graph env 1262 = Annotated.value graph env 1260 + Annotated.value graph env 1261 := by
  simpa [Instr.value] using Annotated.value_at graph env 1262 (.add 1260 1261)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1263 (env : ℕ → ℝ) :
    Annotated.value graph env 1263 = Annotated.value graph env 882 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1263 (.mul 882 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1264 (env : ℕ → ℝ) :
    Annotated.value graph env 1264 = Annotated.value graph env 884 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1264 (.mul 884 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1265 (env : ℕ → ℝ) :
    Annotated.value graph env 1265 = -Annotated.value graph env 1264 := by
  simpa [Instr.value] using Annotated.value_at graph env 1265 (.neg 1264)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1266 (env : ℕ → ℝ) :
    Annotated.value graph env 1266 = Annotated.value graph env 1263 + Annotated.value graph env 1265 := by
  simpa [Instr.value] using Annotated.value_at graph env 1266 (.add 1263 1265)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1267 (env : ℕ → ℝ) :
    Annotated.value graph env 1267 = Annotated.value graph env 882 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1267 (.mul 882 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1268 (env : ℕ → ℝ) :
    Annotated.value graph env 1268 = Annotated.value graph env 884 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1268 (.mul 884 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1269 (env : ℕ → ℝ) :
    Annotated.value graph env 1269 = Annotated.value graph env 1267 + Annotated.value graph env 1268 := by
  simpa [Instr.value] using Annotated.value_at graph env 1269 (.add 1267 1268)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1270 (env : ℕ → ℝ) :
    Annotated.value graph env 1270 = Annotated.value graph env 1266 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 1270 (.mul 1266 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1271 (env : ℕ → ℝ) :
    Annotated.value graph env 1271 = Annotated.value graph env 1269 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1271 (.mul 1269 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1272 (env : ℕ → ℝ) :
    Annotated.value graph env 1272 = -Annotated.value graph env 1271 := by
  simpa [Instr.value] using Annotated.value_at graph env 1272 (.neg 1271)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1273 (env : ℕ → ℝ) :
    Annotated.value graph env 1273 = Annotated.value graph env 1270 + Annotated.value graph env 1272 := by
  simpa [Instr.value] using Annotated.value_at graph env 1273 (.add 1270 1272)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1274 (env : ℕ → ℝ) :
    Annotated.value graph env 1274 = Annotated.value graph env 1266 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1274 (.mul 1266 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1275 (env : ℕ → ℝ) :
    Annotated.value graph env 1275 = Annotated.value graph env 1269 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 1275 (.mul 1269 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1276 (env : ℕ → ℝ) :
    Annotated.value graph env 1276 = Annotated.value graph env 1274 + Annotated.value graph env 1275 := by
  simpa [Instr.value] using Annotated.value_at graph env 1276 (.add 1274 1275)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1277 (env : ℕ → ℝ) :
    Annotated.value graph env 1277 = Annotated.value graph env 1087 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1277 (.mul 1087 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1278 (env : ℕ → ℝ) :
    Annotated.value graph env 1278 = Annotated.value graph env 1089 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1278 (.mul 1089 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1279 (env : ℕ → ℝ) :
    Annotated.value graph env 1279 = -Annotated.value graph env 1278 := by
  simpa [Instr.value] using Annotated.value_at graph env 1279 (.neg 1278)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1280 (env : ℕ → ℝ) :
    Annotated.value graph env 1280 = Annotated.value graph env 1277 + Annotated.value graph env 1279 := by
  simpa [Instr.value] using Annotated.value_at graph env 1280 (.add 1277 1279)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1281 (env : ℕ → ℝ) :
    Annotated.value graph env 1281 = Annotated.value graph env 1087 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1281 (.mul 1087 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1282 (env : ℕ → ℝ) :
    Annotated.value graph env 1282 = Annotated.value graph env 1089 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1282 (.mul 1089 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1283 (env : ℕ → ℝ) :
    Annotated.value graph env 1283 = Annotated.value graph env 1281 + Annotated.value graph env 1282 := by
  simpa [Instr.value] using Annotated.value_at graph env 1283 (.add 1281 1282)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1284 (env : ℕ → ℝ) :
    Annotated.value graph env 1284 = Annotated.value graph env 1280 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1284 (.mul 1280 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1285 (env : ℕ → ℝ) :
    Annotated.value graph env 1285 = Annotated.value graph env 1283 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1285 (.mul 1283 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1286 (env : ℕ → ℝ) :
    Annotated.value graph env 1286 = -Annotated.value graph env 1285 := by
  simpa [Instr.value] using Annotated.value_at graph env 1286 (.neg 1285)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1287 (env : ℕ → ℝ) :
    Annotated.value graph env 1287 = Annotated.value graph env 1284 + Annotated.value graph env 1286 := by
  simpa [Instr.value] using Annotated.value_at graph env 1287 (.add 1284 1286)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1288 (env : ℕ → ℝ) :
    Annotated.value graph env 1288 = Annotated.value graph env 1280 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1288 (.mul 1280 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1289 (env : ℕ → ℝ) :
    Annotated.value graph env 1289 = Annotated.value graph env 1283 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1289 (.mul 1283 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1290 (env : ℕ → ℝ) :
    Annotated.value graph env 1290 = Annotated.value graph env 1288 + Annotated.value graph env 1289 := by
  simpa [Instr.value] using Annotated.value_at graph env 1290 (.add 1288 1289)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1291 (env : ℕ → ℝ) :
    Annotated.value graph env 1291 = Annotated.value graph env 1280 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1291 (.mul 1280 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1292 (env : ℕ → ℝ) :
    Annotated.value graph env 1292 = Annotated.value graph env 1283 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1292 (.mul 1283 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1293 (env : ℕ → ℝ) :
    Annotated.value graph env 1293 = -Annotated.value graph env 1292 := by
  simpa [Instr.value] using Annotated.value_at graph env 1293 (.neg 1292)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1294 (env : ℕ → ℝ) :
    Annotated.value graph env 1294 = Annotated.value graph env 1291 + Annotated.value graph env 1293 := by
  simpa [Instr.value] using Annotated.value_at graph env 1294 (.add 1291 1293)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1295 (env : ℕ → ℝ) :
    Annotated.value graph env 1295 = Annotated.value graph env 1280 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1295 (.mul 1280 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1296 (env : ℕ → ℝ) :
    Annotated.value graph env 1296 = Annotated.value graph env 1283 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1296 (.mul 1283 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1297 (env : ℕ → ℝ) :
    Annotated.value graph env 1297 = Annotated.value graph env 1295 + Annotated.value graph env 1296 := by
  simpa [Instr.value] using Annotated.value_at graph env 1297 (.add 1295 1296)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1298 (env : ℕ → ℝ) :
    Annotated.value graph env 1298 = Annotated.value graph env 1294 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 1298 (.mul 1294 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1299 (env : ℕ → ℝ) :
    Annotated.value graph env 1299 = Annotated.value graph env 1297 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1299 (.mul 1297 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1300 (env : ℕ → ℝ) :
    Annotated.value graph env 1300 = -Annotated.value graph env 1299 := by
  simpa [Instr.value] using Annotated.value_at graph env 1300 (.neg 1299)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1301 (env : ℕ → ℝ) :
    Annotated.value graph env 1301 = Annotated.value graph env 1298 + Annotated.value graph env 1300 := by
  simpa [Instr.value] using Annotated.value_at graph env 1301 (.add 1298 1300)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1302 (env : ℕ → ℝ) :
    Annotated.value graph env 1302 = Annotated.value graph env 1294 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1302 (.mul 1294 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1303 (env : ℕ → ℝ) :
    Annotated.value graph env 1303 = Annotated.value graph env 1297 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 1303 (.mul 1297 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1304 (env : ℕ → ℝ) :
    Annotated.value graph env 1304 = Annotated.value graph env 1302 + Annotated.value graph env 1303 := by
  simpa [Instr.value] using Annotated.value_at graph env 1304 (.add 1302 1303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1305 (env : ℕ → ℝ) :
    Annotated.value graph env 1305 = Annotated.value graph env 1301 + Annotated.value graph env 1266 := by
  simpa [Instr.value] using Annotated.value_at graph env 1305 (.add 1301 1266)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1306 (env : ℕ → ℝ) :
    Annotated.value graph env 1306 = Annotated.value graph env 1304 + Annotated.value graph env 1269 := by
  simpa [Instr.value] using Annotated.value_at graph env 1306 (.add 1304 1269)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1307 (env : ℕ → ℝ) :
    Annotated.value graph env 1307 = Annotated.value graph env 1087 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1307 (.mul 1087 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1308 (env : ℕ → ℝ) :
    Annotated.value graph env 1308 = Annotated.value graph env 1089 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1308 (.mul 1089 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1309 (env : ℕ → ℝ) :
    Annotated.value graph env 1309 = -Annotated.value graph env 1308 := by
  simpa [Instr.value] using Annotated.value_at graph env 1309 (.neg 1308)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1310 (env : ℕ → ℝ) :
    Annotated.value graph env 1310 = Annotated.value graph env 1307 + Annotated.value graph env 1309 := by
  simpa [Instr.value] using Annotated.value_at graph env 1310 (.add 1307 1309)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1311 (env : ℕ → ℝ) :
    Annotated.value graph env 1311 = Annotated.value graph env 1087 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1311 (.mul 1087 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1312 (env : ℕ → ℝ) :
    Annotated.value graph env 1312 = Annotated.value graph env 1089 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1312 (.mul 1089 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1313 (env : ℕ → ℝ) :
    Annotated.value graph env 1313 = Annotated.value graph env 1311 + Annotated.value graph env 1312 := by
  simpa [Instr.value] using Annotated.value_at graph env 1313 (.add 1311 1312)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1314 (env : ℕ → ℝ) :
    Annotated.value graph env 1314 = Annotated.value graph env 1310 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1314 (.mul 1310 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1315 (env : ℕ → ℝ) :
    Annotated.value graph env 1315 = Annotated.value graph env 1313 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1315 (.mul 1313 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1316 (env : ℕ → ℝ) :
    Annotated.value graph env 1316 = -Annotated.value graph env 1315 := by
  simpa [Instr.value] using Annotated.value_at graph env 1316 (.neg 1315)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1317 (env : ℕ → ℝ) :
    Annotated.value graph env 1317 = Annotated.value graph env 1314 + Annotated.value graph env 1316 := by
  simpa [Instr.value] using Annotated.value_at graph env 1317 (.add 1314 1316)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1318 (env : ℕ → ℝ) :
    Annotated.value graph env 1318 = Annotated.value graph env 1310 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1318 (.mul 1310 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1319 (env : ℕ → ℝ) :
    Annotated.value graph env 1319 = Annotated.value graph env 1313 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1319 (.mul 1313 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1320 (env : ℕ → ℝ) :
    Annotated.value graph env 1320 = Annotated.value graph env 1318 + Annotated.value graph env 1319 := by
  simpa [Instr.value] using Annotated.value_at graph env 1320 (.add 1318 1319)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1321 (env : ℕ → ℝ) :
    Annotated.value graph env 1321 = Annotated.value graph env 0 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1321 (.pow 0 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1322 (env : ℕ → ℝ) :
    Annotated.value graph env 1322 = Annotated.value graph env 1317 * Annotated.value graph env 1321 := by
  simpa [Instr.value] using Annotated.value_at graph env 1322 (.mul 1317 1321)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1323 (env : ℕ → ℝ) :
    Annotated.value graph env 1323 = Annotated.value graph env 1320 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1323 (.mul 1320 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1324 (env : ℕ → ℝ) :
    Annotated.value graph env 1324 = -Annotated.value graph env 1323 := by
  simpa [Instr.value] using Annotated.value_at graph env 1324 (.neg 1323)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1325 (env : ℕ → ℝ) :
    Annotated.value graph env 1325 = Annotated.value graph env 1322 + Annotated.value graph env 1324 := by
  simpa [Instr.value] using Annotated.value_at graph env 1325 (.add 1322 1324)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1326 (env : ℕ → ℝ) :
    Annotated.value graph env 1326 = Annotated.value graph env 1317 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1326 (.mul 1317 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1327 (env : ℕ → ℝ) :
    Annotated.value graph env 1327 = Annotated.value graph env 1320 * Annotated.value graph env 1321 := by
  simpa [Instr.value] using Annotated.value_at graph env 1327 (.mul 1320 1321)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1328 (env : ℕ → ℝ) :
    Annotated.value graph env 1328 = Annotated.value graph env 1326 + Annotated.value graph env 1327 := by
  simpa [Instr.value] using Annotated.value_at graph env 1328 (.add 1326 1327)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1329 (env : ℕ → ℝ) :
    Annotated.value graph env 1329 = Annotated.value graph env 882 * Annotated.value graph env 30 := by
  simpa [Instr.value] using Annotated.value_at graph env 1329 (.mul 882 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1330 (env : ℕ → ℝ) :
    Annotated.value graph env 1330 = Annotated.value graph env 884 * Annotated.value graph env 34 := by
  simpa [Instr.value] using Annotated.value_at graph env 1330 (.mul 884 34)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1331 (env : ℕ → ℝ) :
    Annotated.value graph env 1331 = -Annotated.value graph env 1330 := by
  simpa [Instr.value] using Annotated.value_at graph env 1331 (.neg 1330)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1332 (env : ℕ → ℝ) :
    Annotated.value graph env 1332 = Annotated.value graph env 1329 + Annotated.value graph env 1331 := by
  simpa [Instr.value] using Annotated.value_at graph env 1332 (.add 1329 1331)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1333 (env : ℕ → ℝ) :
    Annotated.value graph env 1333 = Annotated.value graph env 882 * Annotated.value graph env 34 := by
  simpa [Instr.value] using Annotated.value_at graph env 1333 (.mul 882 34)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1334 (env : ℕ → ℝ) :
    Annotated.value graph env 1334 = Annotated.value graph env 884 * Annotated.value graph env 30 := by
  simpa [Instr.value] using Annotated.value_at graph env 1334 (.mul 884 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1335 (env : ℕ → ℝ) :
    Annotated.value graph env 1335 = Annotated.value graph env 1333 + Annotated.value graph env 1334 := by
  simpa [Instr.value] using Annotated.value_at graph env 1335 (.add 1333 1334)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1336 (env : ℕ → ℝ) :
    Annotated.value graph env 1336 = Annotated.value graph env 1332 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 1336 (.mul 1332 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1337 (env : ℕ → ℝ) :
    Annotated.value graph env 1337 = Annotated.value graph env 1335 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1337 (.mul 1335 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1338 (env : ℕ → ℝ) :
    Annotated.value graph env 1338 = -Annotated.value graph env 1337 := by
  simpa [Instr.value] using Annotated.value_at graph env 1338 (.neg 1337)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1339 (env : ℕ → ℝ) :
    Annotated.value graph env 1339 = Annotated.value graph env 1336 + Annotated.value graph env 1338 := by
  simpa [Instr.value] using Annotated.value_at graph env 1339 (.add 1336 1338)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1340 (env : ℕ → ℝ) :
    Annotated.value graph env 1340 = Annotated.value graph env 1332 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1340 (.mul 1332 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1341 (env : ℕ → ℝ) :
    Annotated.value graph env 1341 = Annotated.value graph env 1335 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 1341 (.mul 1335 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1342 (env : ℕ → ℝ) :
    Annotated.value graph env 1342 = Annotated.value graph env 1340 + Annotated.value graph env 1341 := by
  simpa [Instr.value] using Annotated.value_at graph env 1342 (.add 1340 1341)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1343 (env : ℕ → ℝ) :
    Annotated.value graph env 1343 = Annotated.value graph env 1325 + Annotated.value graph env 1339 := by
  simpa [Instr.value] using Annotated.value_at graph env 1343 (.add 1325 1339)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1344 (env : ℕ → ℝ) :
    Annotated.value graph env 1344 = Annotated.value graph env 1328 + Annotated.value graph env 1342 := by
  simpa [Instr.value] using Annotated.value_at graph env 1344 (.add 1328 1342)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1345 (env : ℕ → ℝ) :
    Annotated.value graph env 1345 = Annotated.value graph env 1173 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1345 (.mul 1173 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1346 (env : ℕ → ℝ) :
    Annotated.value graph env 1346 = Annotated.value graph env 1175 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1346 (.mul 1175 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1347 (env : ℕ → ℝ) :
    Annotated.value graph env 1347 = -Annotated.value graph env 1346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1347 (.neg 1346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1348 (env : ℕ → ℝ) :
    Annotated.value graph env 1348 = Annotated.value graph env 1345 + Annotated.value graph env 1347 := by
  simpa [Instr.value] using Annotated.value_at graph env 1348 (.add 1345 1347)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1349 (env : ℕ → ℝ) :
    Annotated.value graph env 1349 = Annotated.value graph env 1173 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1349 (.mul 1173 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1350 (env : ℕ → ℝ) :
    Annotated.value graph env 1350 = Annotated.value graph env 1175 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1350 (.mul 1175 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1351 (env : ℕ → ℝ) :
    Annotated.value graph env 1351 = Annotated.value graph env 1349 + Annotated.value graph env 1350 := by
  simpa [Instr.value] using Annotated.value_at graph env 1351 (.add 1349 1350)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1352 (env : ℕ → ℝ) :
    Annotated.value graph env 1352 = Annotated.value graph env 1173 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1352 (.mul 1173 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1353 (env : ℕ → ℝ) :
    Annotated.value graph env 1353 = Annotated.value graph env 1175 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1353 (.mul 1175 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1354 (env : ℕ → ℝ) :
    Annotated.value graph env 1354 = -Annotated.value graph env 1353 := by
  simpa [Instr.value] using Annotated.value_at graph env 1354 (.neg 1353)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1355 (env : ℕ → ℝ) :
    Annotated.value graph env 1355 = Annotated.value graph env 1352 + Annotated.value graph env 1354 := by
  simpa [Instr.value] using Annotated.value_at graph env 1355 (.add 1352 1354)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1356 (env : ℕ → ℝ) :
    Annotated.value graph env 1356 = Annotated.value graph env 1173 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1356 (.mul 1173 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1357 (env : ℕ → ℝ) :
    Annotated.value graph env 1357 = Annotated.value graph env 1175 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1357 (.mul 1175 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1358 (env : ℕ → ℝ) :
    Annotated.value graph env 1358 = Annotated.value graph env 1356 + Annotated.value graph env 1357 := by
  simpa [Instr.value] using Annotated.value_at graph env 1358 (.add 1356 1357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1359 (env : ℕ → ℝ) :
    Annotated.value graph env 1359 = Annotated.value graph env 1355 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 1359 (.mul 1355 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1360 (env : ℕ → ℝ) :
    Annotated.value graph env 1360 = Annotated.value graph env 1358 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1360 (.mul 1358 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1361 (env : ℕ → ℝ) :
    Annotated.value graph env 1361 = -Annotated.value graph env 1360 := by
  simpa [Instr.value] using Annotated.value_at graph env 1361 (.neg 1360)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1362 (env : ℕ → ℝ) :
    Annotated.value graph env 1362 = Annotated.value graph env 1359 + Annotated.value graph env 1361 := by
  simpa [Instr.value] using Annotated.value_at graph env 1362 (.add 1359 1361)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1363 (env : ℕ → ℝ) :
    Annotated.value graph env 1363 = Annotated.value graph env 1355 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1363 (.mul 1355 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1364 (env : ℕ → ℝ) :
    Annotated.value graph env 1364 = Annotated.value graph env 1358 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 1364 (.mul 1358 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1365 (env : ℕ → ℝ) :
    Annotated.value graph env 1365 = Annotated.value graph env 1363 + Annotated.value graph env 1364 := by
  simpa [Instr.value] using Annotated.value_at graph env 1365 (.add 1363 1364)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1366 (env : ℕ → ℝ) :
    Annotated.value graph env 1366 = Annotated.value graph env 757 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1366 (.pow 757 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1367 (env : ℕ → ℝ) :
    Annotated.value graph env 1367 = Annotated.value graph env 759 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1367 (.pow 759 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1368 (env : ℕ → ℝ) :
    Annotated.value graph env 1368 = Annotated.value graph env 1366 + Annotated.value graph env 1367 := by
  simpa [Instr.value] using Annotated.value_at graph env 1368 (.add 1366 1367)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1369 (env : ℕ → ℝ) :
    Annotated.value graph env 1369 = Annotated.value graph env 504 * Annotated.value graph env 1368 := by
  simpa [Instr.value] using Annotated.value_at graph env 1369 (.mul 504 1368)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1370 (env : ℕ → ℝ) :
    Annotated.value graph env 1370 = Annotated.value graph env 3 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1370 (.mul 3 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1371 (env : ℕ → ℝ) :
    Annotated.value graph env 1371 = -Annotated.value graph env 759 := by
  simpa [Instr.value] using Annotated.value_at graph env 1371 (.neg 759)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1372 (env : ℕ → ℝ) :
    Annotated.value graph env 1372 = Annotated.value graph env 1259 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1372 (.mul 1259 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1373 (env : ℕ → ℝ) :
    Annotated.value graph env 1373 = Annotated.value graph env 1262 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1373 (.mul 1262 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1374 (env : ℕ → ℝ) :
    Annotated.value graph env 1374 = -Annotated.value graph env 1373 := by
  simpa [Instr.value] using Annotated.value_at graph env 1374 (.neg 1373)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1375 (env : ℕ → ℝ) :
    Annotated.value graph env 1375 = Annotated.value graph env 1372 + Annotated.value graph env 1374 := by
  simpa [Instr.value] using Annotated.value_at graph env 1375 (.add 1372 1374)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1376 (env : ℕ → ℝ) :
    Annotated.value graph env 1376 = Annotated.value graph env 1259 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1376 (.mul 1259 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1377 (env : ℕ → ℝ) :
    Annotated.value graph env 1377 = Annotated.value graph env 1262 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1377 (.mul 1262 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1378 (env : ℕ → ℝ) :
    Annotated.value graph env 1378 = Annotated.value graph env 1376 + Annotated.value graph env 1377 := by
  simpa [Instr.value] using Annotated.value_at graph env 1378 (.add 1376 1377)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1379 (env : ℕ → ℝ) :
    Annotated.value graph env 1379 = Annotated.value graph env 1370 * Annotated.value graph env 1375 := by
  simpa [Instr.value] using Annotated.value_at graph env 1379 (.mul 1370 1375)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1380 (env : ℕ → ℝ) :
    Annotated.value graph env 1380 = Annotated.value graph env 1273 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1380 (.mul 1273 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1381 (env : ℕ → ℝ) :
    Annotated.value graph env 1381 = Annotated.value graph env 1276 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1381 (.mul 1276 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1382 (env : ℕ → ℝ) :
    Annotated.value graph env 1382 = -Annotated.value graph env 1381 := by
  simpa [Instr.value] using Annotated.value_at graph env 1382 (.neg 1381)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1383 (env : ℕ → ℝ) :
    Annotated.value graph env 1383 = Annotated.value graph env 1380 + Annotated.value graph env 1382 := by
  simpa [Instr.value] using Annotated.value_at graph env 1383 (.add 1380 1382)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1384 (env : ℕ → ℝ) :
    Annotated.value graph env 1384 = Annotated.value graph env 1273 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1384 (.mul 1273 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1385 (env : ℕ → ℝ) :
    Annotated.value graph env 1385 = Annotated.value graph env 1276 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1385 (.mul 1276 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1386 (env : ℕ → ℝ) :
    Annotated.value graph env 1386 = Annotated.value graph env 1384 + Annotated.value graph env 1385 := by
  simpa [Instr.value] using Annotated.value_at graph env 1386 (.add 1384 1385)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1387 (env : ℕ → ℝ) :
    Annotated.value graph env 1387 = Annotated.value graph env 1370 * Annotated.value graph env 1383 := by
  simpa [Instr.value] using Annotated.value_at graph env 1387 (.mul 1370 1383)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1388 (env : ℕ → ℝ) :
    Annotated.value graph env 1388 = Annotated.value graph env 1368 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1388 (.mul 1368 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1389 (env : ℕ → ℝ) :
    Annotated.value graph env 1389 = Annotated.value graph env 970 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1389 (.mul 970 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1390 (env : ℕ → ℝ) :
    Annotated.value graph env 1390 = Annotated.value graph env 972 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1390 (.mul 972 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1391 (env : ℕ → ℝ) :
    Annotated.value graph env 1391 = -Annotated.value graph env 1390 := by
  simpa [Instr.value] using Annotated.value_at graph env 1391 (.neg 1390)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1392 (env : ℕ → ℝ) :
    Annotated.value graph env 1392 = Annotated.value graph env 1389 + Annotated.value graph env 1391 := by
  simpa [Instr.value] using Annotated.value_at graph env 1392 (.add 1389 1391)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1393 (env : ℕ → ℝ) :
    Annotated.value graph env 1393 = Annotated.value graph env 970 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1393 (.mul 970 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1394 (env : ℕ → ℝ) :
    Annotated.value graph env 1394 = Annotated.value graph env 972 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1394 (.mul 972 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1395 (env : ℕ → ℝ) :
    Annotated.value graph env 1395 = Annotated.value graph env 1393 + Annotated.value graph env 1394 := by
  simpa [Instr.value] using Annotated.value_at graph env 1395 (.add 1393 1394)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1396 (env : ℕ → ℝ) :
    Annotated.value graph env 1396 = Annotated.value graph env 1370 * Annotated.value graph env 1392 := by
  simpa [Instr.value] using Annotated.value_at graph env 1396 (.mul 1370 1392)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1397 (env : ℕ → ℝ) :
    Annotated.value graph env 1397 = Annotated.value graph env 1388 + Annotated.value graph env 1396 := by
  simpa [Instr.value] using Annotated.value_at graph env 1397 (.add 1388 1396)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1398 (env : ℕ → ℝ) :
    Annotated.value graph env 1398 = Annotated.value graph env 1287 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1398 (.mul 1287 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1399 (env : ℕ → ℝ) :
    Annotated.value graph env 1399 = Annotated.value graph env 1290 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1399 (.mul 1290 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1400 (env : ℕ → ℝ) :
    Annotated.value graph env 1400 = -Annotated.value graph env 1399 := by
  simpa [Instr.value] using Annotated.value_at graph env 1400 (.neg 1399)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1401 (env : ℕ → ℝ) :
    Annotated.value graph env 1401 = Annotated.value graph env 1398 + Annotated.value graph env 1400 := by
  simpa [Instr.value] using Annotated.value_at graph env 1401 (.add 1398 1400)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1402 (env : ℕ → ℝ) :
    Annotated.value graph env 1402 = Annotated.value graph env 1287 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1402 (.mul 1287 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1403 (env : ℕ → ℝ) :
    Annotated.value graph env 1403 = Annotated.value graph env 1290 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1403 (.mul 1290 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1404 (env : ℕ → ℝ) :
    Annotated.value graph env 1404 = Annotated.value graph env 1402 + Annotated.value graph env 1403 := by
  simpa [Instr.value] using Annotated.value_at graph env 1404 (.add 1402 1403)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1405 (env : ℕ → ℝ) :
    Annotated.value graph env 1405 = Annotated.value graph env 1259 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1405 (.pow 1259 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1406 (env : ℕ → ℝ) :
    Annotated.value graph env 1406 = Annotated.value graph env 1262 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1406 (.pow 1262 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1407 (env : ℕ → ℝ) :
    Annotated.value graph env 1407 = Annotated.value graph env 1405 + Annotated.value graph env 1406 := by
  simpa [Instr.value] using Annotated.value_at graph env 1407 (.add 1405 1406)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1408 (env : ℕ → ℝ) :
    Annotated.value graph env 1408 = Annotated.value graph env 1401 + Annotated.value graph env 1407 := by
  simpa [Instr.value] using Annotated.value_at graph env 1408 (.add 1401 1407)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1409 (env : ℕ → ℝ) :
    Annotated.value graph env 1409 = Annotated.value graph env 1370 * Annotated.value graph env 1408 := by
  simpa [Instr.value] using Annotated.value_at graph env 1409 (.mul 1370 1408)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1410 (env : ℕ → ℝ) :
    Annotated.value graph env 1410 = Annotated.value graph env 1305 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1410 (.mul 1305 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1411 (env : ℕ → ℝ) :
    Annotated.value graph env 1411 = Annotated.value graph env 1306 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1411 (.mul 1306 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1412 (env : ℕ → ℝ) :
    Annotated.value graph env 1412 = -Annotated.value graph env 1411 := by
  simpa [Instr.value] using Annotated.value_at graph env 1412 (.neg 1411)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1413 (env : ℕ → ℝ) :
    Annotated.value graph env 1413 = Annotated.value graph env 1410 + Annotated.value graph env 1412 := by
  simpa [Instr.value] using Annotated.value_at graph env 1413 (.add 1410 1412)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1414 (env : ℕ → ℝ) :
    Annotated.value graph env 1414 = Annotated.value graph env 1305 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1414 (.mul 1305 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1415 (env : ℕ → ℝ) :
    Annotated.value graph env 1415 = Annotated.value graph env 1306 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1415 (.mul 1306 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1416 (env : ℕ → ℝ) :
    Annotated.value graph env 1416 = Annotated.value graph env 1414 + Annotated.value graph env 1415 := by
  simpa [Instr.value] using Annotated.value_at graph env 1416 (.add 1414 1415)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1417 (env : ℕ → ℝ) :
    Annotated.value graph env 1417 = -Annotated.value graph env 1276 := by
  simpa [Instr.value] using Annotated.value_at graph env 1417 (.neg 1276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1418 (env : ℕ → ℝ) :
    Annotated.value graph env 1418 = Annotated.value graph env 1259 * Annotated.value graph env 1273 := by
  simpa [Instr.value] using Annotated.value_at graph env 1418 (.mul 1259 1273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1419 (env : ℕ → ℝ) :
    Annotated.value graph env 1419 = Annotated.value graph env 1262 * Annotated.value graph env 1417 := by
  simpa [Instr.value] using Annotated.value_at graph env 1419 (.mul 1262 1417)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1420 (env : ℕ → ℝ) :
    Annotated.value graph env 1420 = -Annotated.value graph env 1419 := by
  simpa [Instr.value] using Annotated.value_at graph env 1420 (.neg 1419)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1421 (env : ℕ → ℝ) :
    Annotated.value graph env 1421 = Annotated.value graph env 1418 + Annotated.value graph env 1420 := by
  simpa [Instr.value] using Annotated.value_at graph env 1421 (.add 1418 1420)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1422 (env : ℕ → ℝ) :
    Annotated.value graph env 1422 = Annotated.value graph env 1259 * Annotated.value graph env 1417 := by
  simpa [Instr.value] using Annotated.value_at graph env 1422 (.mul 1259 1417)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1423 (env : ℕ → ℝ) :
    Annotated.value graph env 1423 = Annotated.value graph env 1262 * Annotated.value graph env 1273 := by
  simpa [Instr.value] using Annotated.value_at graph env 1423 (.mul 1262 1273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1424 (env : ℕ → ℝ) :
    Annotated.value graph env 1424 = Annotated.value graph env 1422 + Annotated.value graph env 1423 := by
  simpa [Instr.value] using Annotated.value_at graph env 1424 (.add 1422 1423)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1425 (env : ℕ → ℝ) :
    Annotated.value graph env 1425 = Annotated.value graph env 1413 + Annotated.value graph env 1421 := by
  simpa [Instr.value] using Annotated.value_at graph env 1425 (.add 1413 1421)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1426 (env : ℕ → ℝ) :
    Annotated.value graph env 1426 = Annotated.value graph env 1416 + Annotated.value graph env 1424 := by
  simpa [Instr.value] using Annotated.value_at graph env 1426 (.add 1416 1424)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1427 (env : ℕ → ℝ) :
    Annotated.value graph env 1427 = Annotated.value graph env 1370 * Annotated.value graph env 1425 := by
  simpa [Instr.value] using Annotated.value_at graph env 1427 (.mul 1370 1425)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1428 (env : ℕ → ℝ) :
    Annotated.value graph env 1428 = Annotated.value graph env 1343 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1428 (.mul 1343 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1429 (env : ℕ → ℝ) :
    Annotated.value graph env 1429 = Annotated.value graph env 1344 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1429 (.mul 1344 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1430 (env : ℕ → ℝ) :
    Annotated.value graph env 1430 = -Annotated.value graph env 1429 := by
  simpa [Instr.value] using Annotated.value_at graph env 1430 (.neg 1429)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1431 (env : ℕ → ℝ) :
    Annotated.value graph env 1431 = Annotated.value graph env 1428 + Annotated.value graph env 1430 := by
  simpa [Instr.value] using Annotated.value_at graph env 1431 (.add 1428 1430)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1432 (env : ℕ → ℝ) :
    Annotated.value graph env 1432 = Annotated.value graph env 1343 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1432 (.mul 1343 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1433 (env : ℕ → ℝ) :
    Annotated.value graph env 1433 = Annotated.value graph env 1344 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1433 (.mul 1344 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1434 (env : ℕ → ℝ) :
    Annotated.value graph env 1434 = Annotated.value graph env 1432 + Annotated.value graph env 1433 := by
  simpa [Instr.value] using Annotated.value_at graph env 1434 (.add 1432 1433)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1435 (env : ℕ → ℝ) :
    Annotated.value graph env 1435 = Annotated.value graph env 1273 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1435 (.pow 1273 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1436 (env : ℕ → ℝ) :
    Annotated.value graph env 1436 = Annotated.value graph env 1276 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1436 (.pow 1276 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1437 (env : ℕ → ℝ) :
    Annotated.value graph env 1437 = Annotated.value graph env 1435 + Annotated.value graph env 1436 := by
  simpa [Instr.value] using Annotated.value_at graph env 1437 (.add 1435 1436)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1438 (env : ℕ → ℝ) :
    Annotated.value graph env 1438 = Annotated.value graph env 1431 + Annotated.value graph env 1437 := by
  simpa [Instr.value] using Annotated.value_at graph env 1438 (.add 1431 1437)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1439 (env : ℕ → ℝ) :
    Annotated.value graph env 1439 = Annotated.value graph env 1370 * Annotated.value graph env 1438 := by
  simpa [Instr.value] using Annotated.value_at graph env 1439 (.mul 1370 1438)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1440 (env : ℕ → ℝ) :
    Annotated.value graph env 1440 = Annotated.value graph env 1375 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1440 (.mul 1375 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1441 (env : ℕ → ℝ) :
    Annotated.value graph env 1441 = Annotated.value graph env 1348 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1441 (.mul 1348 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1442 (env : ℕ → ℝ) :
    Annotated.value graph env 1442 = Annotated.value graph env 1351 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1442 (.mul 1351 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1443 (env : ℕ → ℝ) :
    Annotated.value graph env 1443 = -Annotated.value graph env 1442 := by
  simpa [Instr.value] using Annotated.value_at graph env 1443 (.neg 1442)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1444 (env : ℕ → ℝ) :
    Annotated.value graph env 1444 = Annotated.value graph env 1441 + Annotated.value graph env 1443 := by
  simpa [Instr.value] using Annotated.value_at graph env 1444 (.add 1441 1443)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1445 (env : ℕ → ℝ) :
    Annotated.value graph env 1445 = Annotated.value graph env 1348 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1445 (.mul 1348 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1446 (env : ℕ → ℝ) :
    Annotated.value graph env 1446 = Annotated.value graph env 1351 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1446 (.mul 1351 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1447 (env : ℕ → ℝ) :
    Annotated.value graph env 1447 = Annotated.value graph env 1445 + Annotated.value graph env 1446 := by
  simpa [Instr.value] using Annotated.value_at graph env 1447 (.add 1445 1446)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1448 (env : ℕ → ℝ) :
    Annotated.value graph env 1448 = -Annotated.value graph env 972 := by
  simpa [Instr.value] using Annotated.value_at graph env 1448 (.neg 972)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1449 (env : ℕ → ℝ) :
    Annotated.value graph env 1449 = Annotated.value graph env 1259 * Annotated.value graph env 970 := by
  simpa [Instr.value] using Annotated.value_at graph env 1449 (.mul 1259 970)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1450 (env : ℕ → ℝ) :
    Annotated.value graph env 1450 = Annotated.value graph env 1262 * Annotated.value graph env 1448 := by
  simpa [Instr.value] using Annotated.value_at graph env 1450 (.mul 1262 1448)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1451 (env : ℕ → ℝ) :
    Annotated.value graph env 1451 = -Annotated.value graph env 1450 := by
  simpa [Instr.value] using Annotated.value_at graph env 1451 (.neg 1450)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1452 (env : ℕ → ℝ) :
    Annotated.value graph env 1452 = Annotated.value graph env 1449 + Annotated.value graph env 1451 := by
  simpa [Instr.value] using Annotated.value_at graph env 1452 (.add 1449 1451)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1453 (env : ℕ → ℝ) :
    Annotated.value graph env 1453 = Annotated.value graph env 1259 * Annotated.value graph env 1448 := by
  simpa [Instr.value] using Annotated.value_at graph env 1453 (.mul 1259 1448)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1454 (env : ℕ → ℝ) :
    Annotated.value graph env 1454 = Annotated.value graph env 1262 * Annotated.value graph env 970 := by
  simpa [Instr.value] using Annotated.value_at graph env 1454 (.mul 1262 970)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1455 (env : ℕ → ℝ) :
    Annotated.value graph env 1455 = Annotated.value graph env 1453 + Annotated.value graph env 1454 := by
  simpa [Instr.value] using Annotated.value_at graph env 1455 (.add 1453 1454)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1456 (env : ℕ → ℝ) :
    Annotated.value graph env 1456 = Annotated.value graph env 1444 + Annotated.value graph env 1452 := by
  simpa [Instr.value] using Annotated.value_at graph env 1456 (.add 1444 1452)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1457 (env : ℕ → ℝ) :
    Annotated.value graph env 1457 = Annotated.value graph env 1447 + Annotated.value graph env 1455 := by
  simpa [Instr.value] using Annotated.value_at graph env 1457 (.add 1447 1455)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1458 (env : ℕ → ℝ) :
    Annotated.value graph env 1458 = Annotated.value graph env 1370 * Annotated.value graph env 1456 := by
  simpa [Instr.value] using Annotated.value_at graph env 1458 (.mul 1370 1456)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1459 (env : ℕ → ℝ) :
    Annotated.value graph env 1459 = Annotated.value graph env 1440 + Annotated.value graph env 1458 := by
  simpa [Instr.value] using Annotated.value_at graph env 1459 (.add 1440 1458)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1460 (env : ℕ → ℝ) :
    Annotated.value graph env 1460 = Annotated.value graph env 1383 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1460 (.mul 1383 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1461 (env : ℕ → ℝ) :
    Annotated.value graph env 1461 = Annotated.value graph env 1362 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1461 (.mul 1362 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1462 (env : ℕ → ℝ) :
    Annotated.value graph env 1462 = Annotated.value graph env 1365 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1462 (.mul 1365 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1463 (env : ℕ → ℝ) :
    Annotated.value graph env 1463 = -Annotated.value graph env 1462 := by
  simpa [Instr.value] using Annotated.value_at graph env 1463 (.neg 1462)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1464 (env : ℕ → ℝ) :
    Annotated.value graph env 1464 = Annotated.value graph env 1461 + Annotated.value graph env 1463 := by
  simpa [Instr.value] using Annotated.value_at graph env 1464 (.add 1461 1463)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1465 (env : ℕ → ℝ) :
    Annotated.value graph env 1465 = Annotated.value graph env 1362 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1465 (.mul 1362 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1466 (env : ℕ → ℝ) :
    Annotated.value graph env 1466 = Annotated.value graph env 1365 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1466 (.mul 1365 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1467 (env : ℕ → ℝ) :
    Annotated.value graph env 1467 = Annotated.value graph env 1465 + Annotated.value graph env 1466 := by
  simpa [Instr.value] using Annotated.value_at graph env 1467 (.add 1465 1466)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1468 (env : ℕ → ℝ) :
    Annotated.value graph env 1468 = Annotated.value graph env 1273 * Annotated.value graph env 970 := by
  simpa [Instr.value] using Annotated.value_at graph env 1468 (.mul 1273 970)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1469 (env : ℕ → ℝ) :
    Annotated.value graph env 1469 = Annotated.value graph env 1276 * Annotated.value graph env 1448 := by
  simpa [Instr.value] using Annotated.value_at graph env 1469 (.mul 1276 1448)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1470 (env : ℕ → ℝ) :
    Annotated.value graph env 1470 = -Annotated.value graph env 1469 := by
  simpa [Instr.value] using Annotated.value_at graph env 1470 (.neg 1469)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1471 (env : ℕ → ℝ) :
    Annotated.value graph env 1471 = Annotated.value graph env 1468 + Annotated.value graph env 1470 := by
  simpa [Instr.value] using Annotated.value_at graph env 1471 (.add 1468 1470)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1472 (env : ℕ → ℝ) :
    Annotated.value graph env 1472 = Annotated.value graph env 1273 * Annotated.value graph env 1448 := by
  simpa [Instr.value] using Annotated.value_at graph env 1472 (.mul 1273 1448)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1473 (env : ℕ → ℝ) :
    Annotated.value graph env 1473 = Annotated.value graph env 1276 * Annotated.value graph env 970 := by
  simpa [Instr.value] using Annotated.value_at graph env 1473 (.mul 1276 970)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1474 (env : ℕ → ℝ) :
    Annotated.value graph env 1474 = Annotated.value graph env 1472 + Annotated.value graph env 1473 := by
  simpa [Instr.value] using Annotated.value_at graph env 1474 (.add 1472 1473)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1475 (env : ℕ → ℝ) :
    Annotated.value graph env 1475 = Annotated.value graph env 1464 + Annotated.value graph env 1471 := by
  simpa [Instr.value] using Annotated.value_at graph env 1475 (.add 1464 1471)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1476 (env : ℕ → ℝ) :
    Annotated.value graph env 1476 = Annotated.value graph env 1467 + Annotated.value graph env 1474 := by
  simpa [Instr.value] using Annotated.value_at graph env 1476 (.add 1467 1474)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1477 (env : ℕ → ℝ) :
    Annotated.value graph env 1477 = Annotated.value graph env 1370 * Annotated.value graph env 1475 := by
  simpa [Instr.value] using Annotated.value_at graph env 1477 (.mul 1370 1475)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1478 (env : ℕ → ℝ) :
    Annotated.value graph env 1478 = Annotated.value graph env 1460 + Annotated.value graph env 1477 := by
  simpa [Instr.value] using Annotated.value_at graph env 1478 (.add 1460 1477)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1479 (env : ℕ → ℝ) :
    Annotated.value graph env 1479 = (16 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1479 (.integer 16)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1480 (env : ℕ → ℝ) :
    Annotated.value graph env 1480 = Annotated.value graph env 1392 * Annotated.value graph env 1479 := by
  simpa [Instr.value] using Annotated.value_at graph env 1480 (.mul 1392 1479)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1481 (env : ℕ → ℝ) :
    Annotated.value graph env 1481 = Annotated.value graph env 1253 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1481 (.mul 1253 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1482 (env : ℕ → ℝ) :
    Annotated.value graph env 1482 = Annotated.value graph env 1255 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1482 (.mul 1255 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1483 (env : ℕ → ℝ) :
    Annotated.value graph env 1483 = -Annotated.value graph env 1482 := by
  simpa [Instr.value] using Annotated.value_at graph env 1483 (.neg 1482)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1484 (env : ℕ → ℝ) :
    Annotated.value graph env 1484 = Annotated.value graph env 1481 + Annotated.value graph env 1483 := by
  simpa [Instr.value] using Annotated.value_at graph env 1484 (.add 1481 1483)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1485 (env : ℕ → ℝ) :
    Annotated.value graph env 1485 = Annotated.value graph env 1253 * Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1485 (.mul 1253 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1486 (env : ℕ → ℝ) :
    Annotated.value graph env 1486 = Annotated.value graph env 1255 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1486 (.mul 1255 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1487 (env : ℕ → ℝ) :
    Annotated.value graph env 1487 = Annotated.value graph env 1485 + Annotated.value graph env 1486 := by
  simpa [Instr.value] using Annotated.value_at graph env 1487 (.add 1485 1486)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1488 (env : ℕ → ℝ) :
    Annotated.value graph env 1488 = Annotated.value graph env 970 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1488 (.pow 970 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1489 (env : ℕ → ℝ) :
    Annotated.value graph env 1489 = Annotated.value graph env 972 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1489 (.pow 972 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1490 (env : ℕ → ℝ) :
    Annotated.value graph env 1490 = Annotated.value graph env 1488 + Annotated.value graph env 1489 := by
  simpa [Instr.value] using Annotated.value_at graph env 1490 (.add 1488 1489)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1491 (env : ℕ → ℝ) :
    Annotated.value graph env 1491 = Annotated.value graph env 1484 + Annotated.value graph env 1490 := by
  simpa [Instr.value] using Annotated.value_at graph env 1491 (.add 1484 1490)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1492 (env : ℕ → ℝ) :
    Annotated.value graph env 1492 = Annotated.value graph env 1370 * Annotated.value graph env 1491 := by
  simpa [Instr.value] using Annotated.value_at graph env 1492 (.mul 1370 1491)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1493 (env : ℕ → ℝ) :
    Annotated.value graph env 1493 = Annotated.value graph env 1480 + Annotated.value graph env 1492 := by
  simpa [Instr.value] using Annotated.value_at graph env 1493 (.add 1480 1492)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1494 (env : ℕ → ℝ) :
    Annotated.value graph env 1494 = Annotated.value graph env 2 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1494 (.mul 2 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1495 (env : ℕ → ℝ) :
    Annotated.value graph env 1495 = Annotated.value graph env 1494 + Annotated.value graph env 31 := by
  simpa [Instr.value] using Annotated.value_at graph env 1495 (.add 1494 31)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1496 (env : ℕ → ℝ) :
    Annotated.value graph env 1496 = Annotated.value graph env 1494 + Annotated.value graph env 506 := by
  simpa [Instr.value] using Annotated.value_at graph env 1496 (.add 1494 506)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1497 (env : ℕ → ℝ) :
    Annotated.value graph env 1497 = Annotated.value graph env 1496 * Annotated.value graph env 1495 := by
  simpa [Instr.value] using Annotated.value_at graph env 1497 (.mul 1496 1495)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1498 (env : ℕ → ℝ) :
    Annotated.value graph env 1498 = Annotated.value graph env 1497 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 1498 (.add 1497 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1499 (env : ℕ → ℝ) :
    Annotated.value graph env 1499 = Annotated.value graph env 1495 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1499 (.mul 1495 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1500 (env : ℕ → ℝ) :
    Annotated.value graph env 1500 = Annotated.value graph env 1496 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1500 (.mul 1496 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1501 (env : ℕ → ℝ) :
    Annotated.value graph env 1501 = Annotated.value graph env 1499 + Annotated.value graph env 1500 := by
  simpa [Instr.value] using Annotated.value_at graph env 1501 (.add 1499 1500)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1502 (env : ℕ → ℝ) :
    Annotated.value graph env 1502 = Annotated.value graph env 1501 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 1502 (.add 1501 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1503 (env : ℕ → ℝ) :
    Annotated.value graph env 1503 = Annotated.value graph env 1496 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1503 (.mul 1496 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1504 (env : ℕ → ℝ) :
    Annotated.value graph env 1504 = Annotated.value graph env 516 + Annotated.value graph env 1503 := by
  simpa [Instr.value] using Annotated.value_at graph env 1504 (.add 516 1503)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1505 (env : ℕ → ℝ) :
    Annotated.value graph env 1505 = Annotated.value graph env 1504 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 1505 (.add 1504 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1506 (env : ℕ → ℝ) :
    Annotated.value graph env 1506 = Annotated.value graph env 1496 * Annotated.value graph env 1498 := by
  simpa [Instr.value] using Annotated.value_at graph env 1506 (.mul 1496 1498)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1507 (env : ℕ → ℝ) :
    Annotated.value graph env 1507 = -Annotated.value graph env 1495 := by
  simpa [Instr.value] using Annotated.value_at graph env 1507 (.neg 1495)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1508 (env : ℕ → ℝ) :
    Annotated.value graph env 1508 = Annotated.value graph env 1506 + Annotated.value graph env 1507 := by
  simpa [Instr.value] using Annotated.value_at graph env 1508 (.add 1506 1507)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1509 (env : ℕ → ℝ) :
    Annotated.value graph env 1509 = Annotated.value graph env 1498 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1509 (.mul 1498 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1510 (env : ℕ → ℝ) :
    Annotated.value graph env 1510 = Annotated.value graph env 1496 * Annotated.value graph env 1502 := by
  simpa [Instr.value] using Annotated.value_at graph env 1510 (.mul 1496 1502)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1511 (env : ℕ → ℝ) :
    Annotated.value graph env 1511 = Annotated.value graph env 1509 + Annotated.value graph env 1510 := by
  simpa [Instr.value] using Annotated.value_at graph env 1511 (.add 1509 1510)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1512 (env : ℕ → ℝ) :
    Annotated.value graph env 1512 = Annotated.value graph env 1511 + Annotated.value graph env 526 := by
  simpa [Instr.value] using Annotated.value_at graph env 1512 (.add 1511 526)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1513 (env : ℕ → ℝ) :
    Annotated.value graph env 1513 = Annotated.value graph env 1502 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1513 (.mul 1502 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1514 (env : ℕ → ℝ) :
    Annotated.value graph env 1514 = Annotated.value graph env 1496 * Annotated.value graph env 1505 := by
  simpa [Instr.value] using Annotated.value_at graph env 1514 (.mul 1496 1505)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1515 (env : ℕ → ℝ) :
    Annotated.value graph env 1515 = Annotated.value graph env 1513 + Annotated.value graph env 1514 := by
  simpa [Instr.value] using Annotated.value_at graph env 1515 (.add 1513 1514)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1516 (env : ℕ → ℝ) :
    Annotated.value graph env 1516 = Annotated.value graph env 1515 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 1516 (.add 1515 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1517 (env : ℕ → ℝ) :
    Annotated.value graph env 1517 = Annotated.value graph env 1496 * Annotated.value graph env 1508 := by
  simpa [Instr.value] using Annotated.value_at graph env 1517 (.mul 1496 1508)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1518 (env : ℕ → ℝ) :
    Annotated.value graph env 1518 = -Annotated.value graph env 1498 := by
  simpa [Instr.value] using Annotated.value_at graph env 1518 (.neg 1498)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1519 (env : ℕ → ℝ) :
    Annotated.value graph env 1519 = Annotated.value graph env 1517 + Annotated.value graph env 1518 := by
  simpa [Instr.value] using Annotated.value_at graph env 1519 (.add 1517 1518)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1520 (env : ℕ → ℝ) :
    Annotated.value graph env 1520 = Annotated.value graph env 1508 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1520 (.mul 1508 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1521 (env : ℕ → ℝ) :
    Annotated.value graph env 1521 = Annotated.value graph env 1496 * Annotated.value graph env 1512 := by
  simpa [Instr.value] using Annotated.value_at graph env 1521 (.mul 1496 1512)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1522 (env : ℕ → ℝ) :
    Annotated.value graph env 1522 = Annotated.value graph env 1520 + Annotated.value graph env 1521 := by
  simpa [Instr.value] using Annotated.value_at graph env 1522 (.add 1520 1521)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1523 (env : ℕ → ℝ) :
    Annotated.value graph env 1523 = -Annotated.value graph env 1502 := by
  simpa [Instr.value] using Annotated.value_at graph env 1523 (.neg 1502)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1524 (env : ℕ → ℝ) :
    Annotated.value graph env 1524 = Annotated.value graph env 1522 + Annotated.value graph env 1523 := by
  simpa [Instr.value] using Annotated.value_at graph env 1524 (.add 1522 1523)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1525 (env : ℕ → ℝ) :
    Annotated.value graph env 1525 = Annotated.value graph env 1512 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1525 (.mul 1512 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1526 (env : ℕ → ℝ) :
    Annotated.value graph env 1526 = Annotated.value graph env 1496 * Annotated.value graph env 1516 := by
  simpa [Instr.value] using Annotated.value_at graph env 1526 (.mul 1496 1516)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1527 (env : ℕ → ℝ) :
    Annotated.value graph env 1527 = Annotated.value graph env 1525 + Annotated.value graph env 1526 := by
  simpa [Instr.value] using Annotated.value_at graph env 1527 (.add 1525 1526)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1528 (env : ℕ → ℝ) :
    Annotated.value graph env 1528 = -Annotated.value graph env 1505 := by
  simpa [Instr.value] using Annotated.value_at graph env 1528 (.neg 1505)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1529 (env : ℕ → ℝ) :
    Annotated.value graph env 1529 = Annotated.value graph env 1527 + Annotated.value graph env 1528 := by
  simpa [Instr.value] using Annotated.value_at graph env 1529 (.add 1527 1528)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1530 (env : ℕ → ℝ) :
    Annotated.value graph env 1530 = Annotated.value graph env 1496 * Annotated.value graph env 1519 := by
  simpa [Instr.value] using Annotated.value_at graph env 1530 (.mul 1496 1519)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1531 (env : ℕ → ℝ) :
    Annotated.value graph env 1531 = -Annotated.value graph env 1508 := by
  simpa [Instr.value] using Annotated.value_at graph env 1531 (.neg 1508)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1532 (env : ℕ → ℝ) :
    Annotated.value graph env 1532 = Annotated.value graph env 1530 + Annotated.value graph env 1531 := by
  simpa [Instr.value] using Annotated.value_at graph env 1532 (.add 1530 1531)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1533 (env : ℕ → ℝ) :
    Annotated.value graph env 1533 = Annotated.value graph env 1519 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1533 (.mul 1519 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1534 (env : ℕ → ℝ) :
    Annotated.value graph env 1534 = Annotated.value graph env 1496 * Annotated.value graph env 1524 := by
  simpa [Instr.value] using Annotated.value_at graph env 1534 (.mul 1496 1524)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1535 (env : ℕ → ℝ) :
    Annotated.value graph env 1535 = Annotated.value graph env 1533 + Annotated.value graph env 1534 := by
  simpa [Instr.value] using Annotated.value_at graph env 1535 (.add 1533 1534)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1536 (env : ℕ → ℝ) :
    Annotated.value graph env 1536 = -Annotated.value graph env 1512 := by
  simpa [Instr.value] using Annotated.value_at graph env 1536 (.neg 1512)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1537 (env : ℕ → ℝ) :
    Annotated.value graph env 1537 = Annotated.value graph env 1535 + Annotated.value graph env 1536 := by
  simpa [Instr.value] using Annotated.value_at graph env 1537 (.add 1535 1536)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1538 (env : ℕ → ℝ) :
    Annotated.value graph env 1538 = Annotated.value graph env 1524 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1538 (.mul 1524 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1539 (env : ℕ → ℝ) :
    Annotated.value graph env 1539 = Annotated.value graph env 1496 * Annotated.value graph env 1529 := by
  simpa [Instr.value] using Annotated.value_at graph env 1539 (.mul 1496 1529)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1540 (env : ℕ → ℝ) :
    Annotated.value graph env 1540 = Annotated.value graph env 1538 + Annotated.value graph env 1539 := by
  simpa [Instr.value] using Annotated.value_at graph env 1540 (.add 1538 1539)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1541 (env : ℕ → ℝ) :
    Annotated.value graph env 1541 = -Annotated.value graph env 1516 := by
  simpa [Instr.value] using Annotated.value_at graph env 1541 (.neg 1516)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1542 (env : ℕ → ℝ) :
    Annotated.value graph env 1542 = Annotated.value graph env 1540 + Annotated.value graph env 1541 := by
  simpa [Instr.value] using Annotated.value_at graph env 1542 (.add 1540 1541)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1543 (env : ℕ → ℝ) :
    Annotated.value graph env 1543 = Annotated.value graph env 1496 * Annotated.value graph env 1532 := by
  simpa [Instr.value] using Annotated.value_at graph env 1543 (.mul 1496 1532)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1544 (env : ℕ → ℝ) :
    Annotated.value graph env 1544 = -Annotated.value graph env 1519 := by
  simpa [Instr.value] using Annotated.value_at graph env 1544 (.neg 1519)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1545 (env : ℕ → ℝ) :
    Annotated.value graph env 1545 = Annotated.value graph env 1543 + Annotated.value graph env 1544 := by
  simpa [Instr.value] using Annotated.value_at graph env 1545 (.add 1543 1544)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1546 (env : ℕ → ℝ) :
    Annotated.value graph env 1546 = Annotated.value graph env 1532 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1546 (.mul 1532 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1547 (env : ℕ → ℝ) :
    Annotated.value graph env 1547 = Annotated.value graph env 1496 * Annotated.value graph env 1537 := by
  simpa [Instr.value] using Annotated.value_at graph env 1547 (.mul 1496 1537)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1548 (env : ℕ → ℝ) :
    Annotated.value graph env 1548 = Annotated.value graph env 1546 + Annotated.value graph env 1547 := by
  simpa [Instr.value] using Annotated.value_at graph env 1548 (.add 1546 1547)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1549 (env : ℕ → ℝ) :
    Annotated.value graph env 1549 = -Annotated.value graph env 1524 := by
  simpa [Instr.value] using Annotated.value_at graph env 1549 (.neg 1524)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1550 (env : ℕ → ℝ) :
    Annotated.value graph env 1550 = Annotated.value graph env 1548 + Annotated.value graph env 1549 := by
  simpa [Instr.value] using Annotated.value_at graph env 1550 (.add 1548 1549)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1551 (env : ℕ → ℝ) :
    Annotated.value graph env 1551 = Annotated.value graph env 1537 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1551 (.mul 1537 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1552 (env : ℕ → ℝ) :
    Annotated.value graph env 1552 = Annotated.value graph env 1496 * Annotated.value graph env 1542 := by
  simpa [Instr.value] using Annotated.value_at graph env 1552 (.mul 1496 1542)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1553 (env : ℕ → ℝ) :
    Annotated.value graph env 1553 = Annotated.value graph env 1551 + Annotated.value graph env 1552 := by
  simpa [Instr.value] using Annotated.value_at graph env 1553 (.add 1551 1552)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1554 (env : ℕ → ℝ) :
    Annotated.value graph env 1554 = -Annotated.value graph env 1529 := by
  simpa [Instr.value] using Annotated.value_at graph env 1554 (.neg 1529)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1555 (env : ℕ → ℝ) :
    Annotated.value graph env 1555 = Annotated.value graph env 1553 + Annotated.value graph env 1554 := by
  simpa [Instr.value] using Annotated.value_at graph env 1555 (.add 1553 1554)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1556 (env : ℕ → ℝ) :
    Annotated.value graph env 1556 = Annotated.value graph env 1496 * Annotated.value graph env 1545 := by
  simpa [Instr.value] using Annotated.value_at graph env 1556 (.mul 1496 1545)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1557 (env : ℕ → ℝ) :
    Annotated.value graph env 1557 = -Annotated.value graph env 1532 := by
  simpa [Instr.value] using Annotated.value_at graph env 1557 (.neg 1532)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1558 (env : ℕ → ℝ) :
    Annotated.value graph env 1558 = Annotated.value graph env 1556 + Annotated.value graph env 1557 := by
  simpa [Instr.value] using Annotated.value_at graph env 1558 (.add 1556 1557)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1559 (env : ℕ → ℝ) :
    Annotated.value graph env 1559 = Annotated.value graph env 1545 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1559 (.mul 1545 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1560 (env : ℕ → ℝ) :
    Annotated.value graph env 1560 = Annotated.value graph env 1496 * Annotated.value graph env 1550 := by
  simpa [Instr.value] using Annotated.value_at graph env 1560 (.mul 1496 1550)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1561 (env : ℕ → ℝ) :
    Annotated.value graph env 1561 = Annotated.value graph env 1559 + Annotated.value graph env 1560 := by
  simpa [Instr.value] using Annotated.value_at graph env 1561 (.add 1559 1560)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1562 (env : ℕ → ℝ) :
    Annotated.value graph env 1562 = -Annotated.value graph env 1537 := by
  simpa [Instr.value] using Annotated.value_at graph env 1562 (.neg 1537)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1563 (env : ℕ → ℝ) :
    Annotated.value graph env 1563 = Annotated.value graph env 1561 + Annotated.value graph env 1562 := by
  simpa [Instr.value] using Annotated.value_at graph env 1563 (.add 1561 1562)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1564 (env : ℕ → ℝ) :
    Annotated.value graph env 1564 = Annotated.value graph env 1550 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1564 (.mul 1550 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1565 (env : ℕ → ℝ) :
    Annotated.value graph env 1565 = Annotated.value graph env 1496 * Annotated.value graph env 1555 := by
  simpa [Instr.value] using Annotated.value_at graph env 1565 (.mul 1496 1555)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1566 (env : ℕ → ℝ) :
    Annotated.value graph env 1566 = Annotated.value graph env 1564 + Annotated.value graph env 1565 := by
  simpa [Instr.value] using Annotated.value_at graph env 1566 (.add 1564 1565)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1567 (env : ℕ → ℝ) :
    Annotated.value graph env 1567 = -Annotated.value graph env 1542 := by
  simpa [Instr.value] using Annotated.value_at graph env 1567 (.neg 1542)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1568 (env : ℕ → ℝ) :
    Annotated.value graph env 1568 = Annotated.value graph env 1566 + Annotated.value graph env 1567 := by
  simpa [Instr.value] using Annotated.value_at graph env 1568 (.add 1566 1567)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1569 (env : ℕ → ℝ) :
    Annotated.value graph env 1569 = Annotated.value graph env 1496 * Annotated.value graph env 1558 := by
  simpa [Instr.value] using Annotated.value_at graph env 1569 (.mul 1496 1558)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1570 (env : ℕ → ℝ) :
    Annotated.value graph env 1570 = -Annotated.value graph env 1545 := by
  simpa [Instr.value] using Annotated.value_at graph env 1570 (.neg 1545)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1571 (env : ℕ → ℝ) :
    Annotated.value graph env 1571 = Annotated.value graph env 1569 + Annotated.value graph env 1570 := by
  simpa [Instr.value] using Annotated.value_at graph env 1571 (.add 1569 1570)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1572 (env : ℕ → ℝ) :
    Annotated.value graph env 1572 = Annotated.value graph env 1558 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1572 (.mul 1558 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1573 (env : ℕ → ℝ) :
    Annotated.value graph env 1573 = Annotated.value graph env 1496 * Annotated.value graph env 1563 := by
  simpa [Instr.value] using Annotated.value_at graph env 1573 (.mul 1496 1563)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1574 (env : ℕ → ℝ) :
    Annotated.value graph env 1574 = Annotated.value graph env 1572 + Annotated.value graph env 1573 := by
  simpa [Instr.value] using Annotated.value_at graph env 1574 (.add 1572 1573)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1575 (env : ℕ → ℝ) :
    Annotated.value graph env 1575 = -Annotated.value graph env 1550 := by
  simpa [Instr.value] using Annotated.value_at graph env 1575 (.neg 1550)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1576 (env : ℕ → ℝ) :
    Annotated.value graph env 1576 = Annotated.value graph env 1574 + Annotated.value graph env 1575 := by
  simpa [Instr.value] using Annotated.value_at graph env 1576 (.add 1574 1575)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1577 (env : ℕ → ℝ) :
    Annotated.value graph env 1577 = Annotated.value graph env 1563 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1577 (.mul 1563 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1578 (env : ℕ → ℝ) :
    Annotated.value graph env 1578 = Annotated.value graph env 1496 * Annotated.value graph env 1568 := by
  simpa [Instr.value] using Annotated.value_at graph env 1578 (.mul 1496 1568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1579 (env : ℕ → ℝ) :
    Annotated.value graph env 1579 = Annotated.value graph env 1577 + Annotated.value graph env 1578 := by
  simpa [Instr.value] using Annotated.value_at graph env 1579 (.add 1577 1578)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1580 (env : ℕ → ℝ) :
    Annotated.value graph env 1580 = -Annotated.value graph env 1555 := by
  simpa [Instr.value] using Annotated.value_at graph env 1580 (.neg 1555)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1581 (env : ℕ → ℝ) :
    Annotated.value graph env 1581 = Annotated.value graph env 1579 + Annotated.value graph env 1580 := by
  simpa [Instr.value] using Annotated.value_at graph env 1581 (.add 1579 1580)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1582 (env : ℕ → ℝ) :
    Annotated.value graph env 1582 = Annotated.value graph env 1496 * Annotated.value graph env 1571 := by
  simpa [Instr.value] using Annotated.value_at graph env 1582 (.mul 1496 1571)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1583 (env : ℕ → ℝ) :
    Annotated.value graph env 1583 = -Annotated.value graph env 1558 := by
  simpa [Instr.value] using Annotated.value_at graph env 1583 (.neg 1558)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1584 (env : ℕ → ℝ) :
    Annotated.value graph env 1584 = Annotated.value graph env 1582 + Annotated.value graph env 1583 := by
  simpa [Instr.value] using Annotated.value_at graph env 1584 (.add 1582 1583)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1585 (env : ℕ → ℝ) :
    Annotated.value graph env 1585 = Annotated.value graph env 1571 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1585 (.mul 1571 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1586 (env : ℕ → ℝ) :
    Annotated.value graph env 1586 = Annotated.value graph env 1496 * Annotated.value graph env 1576 := by
  simpa [Instr.value] using Annotated.value_at graph env 1586 (.mul 1496 1576)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1587 (env : ℕ → ℝ) :
    Annotated.value graph env 1587 = Annotated.value graph env 1585 + Annotated.value graph env 1586 := by
  simpa [Instr.value] using Annotated.value_at graph env 1587 (.add 1585 1586)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1588 (env : ℕ → ℝ) :
    Annotated.value graph env 1588 = -Annotated.value graph env 1563 := by
  simpa [Instr.value] using Annotated.value_at graph env 1588 (.neg 1563)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1589 (env : ℕ → ℝ) :
    Annotated.value graph env 1589 = Annotated.value graph env 1587 + Annotated.value graph env 1588 := by
  simpa [Instr.value] using Annotated.value_at graph env 1589 (.add 1587 1588)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1590 (env : ℕ → ℝ) :
    Annotated.value graph env 1590 = Annotated.value graph env 1576 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1590 (.mul 1576 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1591 (env : ℕ → ℝ) :
    Annotated.value graph env 1591 = Annotated.value graph env 1496 * Annotated.value graph env 1581 := by
  simpa [Instr.value] using Annotated.value_at graph env 1591 (.mul 1496 1581)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1592 (env : ℕ → ℝ) :
    Annotated.value graph env 1592 = Annotated.value graph env 1590 + Annotated.value graph env 1591 := by
  simpa [Instr.value] using Annotated.value_at graph env 1592 (.add 1590 1591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1593 (env : ℕ → ℝ) :
    Annotated.value graph env 1593 = -Annotated.value graph env 1568 := by
  simpa [Instr.value] using Annotated.value_at graph env 1593 (.neg 1568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1594 (env : ℕ → ℝ) :
    Annotated.value graph env 1594 = Annotated.value graph env 1592 + Annotated.value graph env 1593 := by
  simpa [Instr.value] using Annotated.value_at graph env 1594 (.add 1592 1593)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1595 (env : ℕ → ℝ) :
    Annotated.value graph env 1595 = Annotated.value graph env 1496 * Annotated.value graph env 1584 := by
  simpa [Instr.value] using Annotated.value_at graph env 1595 (.mul 1496 1584)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1596 (env : ℕ → ℝ) :
    Annotated.value graph env 1596 = -Annotated.value graph env 1571 := by
  simpa [Instr.value] using Annotated.value_at graph env 1596 (.neg 1571)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1597 (env : ℕ → ℝ) :
    Annotated.value graph env 1597 = Annotated.value graph env 1595 + Annotated.value graph env 1596 := by
  simpa [Instr.value] using Annotated.value_at graph env 1597 (.add 1595 1596)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1598 (env : ℕ → ℝ) :
    Annotated.value graph env 1598 = Annotated.value graph env 1584 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1598 (.mul 1584 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1599 (env : ℕ → ℝ) :
    Annotated.value graph env 1599 = Annotated.value graph env 1496 * Annotated.value graph env 1589 := by
  simpa [Instr.value] using Annotated.value_at graph env 1599 (.mul 1496 1589)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1600 (env : ℕ → ℝ) :
    Annotated.value graph env 1600 = Annotated.value graph env 1598 + Annotated.value graph env 1599 := by
  simpa [Instr.value] using Annotated.value_at graph env 1600 (.add 1598 1599)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1601 (env : ℕ → ℝ) :
    Annotated.value graph env 1601 = -Annotated.value graph env 1576 := by
  simpa [Instr.value] using Annotated.value_at graph env 1601 (.neg 1576)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1602 (env : ℕ → ℝ) :
    Annotated.value graph env 1602 = Annotated.value graph env 1600 + Annotated.value graph env 1601 := by
  simpa [Instr.value] using Annotated.value_at graph env 1602 (.add 1600 1601)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1603 (env : ℕ → ℝ) :
    Annotated.value graph env 1603 = Annotated.value graph env 1589 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1603 (.mul 1589 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1604 (env : ℕ → ℝ) :
    Annotated.value graph env 1604 = Annotated.value graph env 1496 * Annotated.value graph env 1594 := by
  simpa [Instr.value] using Annotated.value_at graph env 1604 (.mul 1496 1594)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1605 (env : ℕ → ℝ) :
    Annotated.value graph env 1605 = Annotated.value graph env 1603 + Annotated.value graph env 1604 := by
  simpa [Instr.value] using Annotated.value_at graph env 1605 (.add 1603 1604)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1606 (env : ℕ → ℝ) :
    Annotated.value graph env 1606 = -Annotated.value graph env 1581 := by
  simpa [Instr.value] using Annotated.value_at graph env 1606 (.neg 1581)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1607 (env : ℕ → ℝ) :
    Annotated.value graph env 1607 = Annotated.value graph env 1605 + Annotated.value graph env 1606 := by
  simpa [Instr.value] using Annotated.value_at graph env 1607 (.add 1605 1606)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1608 (env : ℕ → ℝ) :
    Annotated.value graph env 1608 = Annotated.value graph env 1496 * Annotated.value graph env 1597 := by
  simpa [Instr.value] using Annotated.value_at graph env 1608 (.mul 1496 1597)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1609 (env : ℕ → ℝ) :
    Annotated.value graph env 1609 = -Annotated.value graph env 1584 := by
  simpa [Instr.value] using Annotated.value_at graph env 1609 (.neg 1584)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1610 (env : ℕ → ℝ) :
    Annotated.value graph env 1610 = Annotated.value graph env 1608 + Annotated.value graph env 1609 := by
  simpa [Instr.value] using Annotated.value_at graph env 1610 (.add 1608 1609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1611 (env : ℕ → ℝ) :
    Annotated.value graph env 1611 = Annotated.value graph env 1597 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1611 (.mul 1597 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1612 (env : ℕ → ℝ) :
    Annotated.value graph env 1612 = Annotated.value graph env 1496 * Annotated.value graph env 1602 := by
  simpa [Instr.value] using Annotated.value_at graph env 1612 (.mul 1496 1602)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1613 (env : ℕ → ℝ) :
    Annotated.value graph env 1613 = Annotated.value graph env 1611 + Annotated.value graph env 1612 := by
  simpa [Instr.value] using Annotated.value_at graph env 1613 (.add 1611 1612)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1614 (env : ℕ → ℝ) :
    Annotated.value graph env 1614 = -Annotated.value graph env 1589 := by
  simpa [Instr.value] using Annotated.value_at graph env 1614 (.neg 1589)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1615 (env : ℕ → ℝ) :
    Annotated.value graph env 1615 = Annotated.value graph env 1613 + Annotated.value graph env 1614 := by
  simpa [Instr.value] using Annotated.value_at graph env 1615 (.add 1613 1614)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1616 (env : ℕ → ℝ) :
    Annotated.value graph env 1616 = Annotated.value graph env 1602 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1616 (.mul 1602 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1617 (env : ℕ → ℝ) :
    Annotated.value graph env 1617 = Annotated.value graph env 1496 * Annotated.value graph env 1607 := by
  simpa [Instr.value] using Annotated.value_at graph env 1617 (.mul 1496 1607)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1618 (env : ℕ → ℝ) :
    Annotated.value graph env 1618 = Annotated.value graph env 1616 + Annotated.value graph env 1617 := by
  simpa [Instr.value] using Annotated.value_at graph env 1618 (.add 1616 1617)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1619 (env : ℕ → ℝ) :
    Annotated.value graph env 1619 = -Annotated.value graph env 1594 := by
  simpa [Instr.value] using Annotated.value_at graph env 1619 (.neg 1594)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1620 (env : ℕ → ℝ) :
    Annotated.value graph env 1620 = Annotated.value graph env 1618 + Annotated.value graph env 1619 := by
  simpa [Instr.value] using Annotated.value_at graph env 1620 (.add 1618 1619)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1621 (env : ℕ → ℝ) :
    Annotated.value graph env 1621 = Annotated.value graph env 1495 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1621 (.mul 1495 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1622 (env : ℕ → ℝ) :
    Annotated.value graph env 1622 = Annotated.value graph env 45 * Annotated.value graph env 1621 := by
  simpa [Instr.value] using Annotated.value_at graph env 1622 (.mul 45 1621)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1623 (env : ℕ → ℝ) :
    Annotated.value graph env 1623 = Annotated.value graph env 1622 + Annotated.value graph env 649 := by
  simpa [Instr.value] using Annotated.value_at graph env 1623 (.add 1622 649)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1624 (env : ℕ → ℝ) :
    Annotated.value graph env 1624 = Annotated.value graph env 48 * Annotated.value graph env 1621 := by
  simpa [Instr.value] using Annotated.value_at graph env 1624 (.mul 48 1621)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1625 (env : ℕ → ℝ) :
    Annotated.value graph env 1625 = Annotated.value graph env 651 + Annotated.value graph env 1624 := by
  simpa [Instr.value] using Annotated.value_at graph env 1625 (.add 651 1624)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1626 (env : ℕ → ℝ) :
    Annotated.value graph env 1626 = Annotated.value graph env 644 + Annotated.value graph env 1623 := by
  simpa [Instr.value] using Annotated.value_at graph env 1626 (.add 644 1623)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1627 (env : ℕ → ℝ) :
    Annotated.value graph env 1627 = Annotated.value graph env 645 + Annotated.value graph env 1625 := by
  simpa [Instr.value] using Annotated.value_at graph env 1627 (.add 645 1625)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1628 (env : ℕ → ℝ) :
    Annotated.value graph env 1628 = Annotated.value graph env 1498 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1628 (.mul 1498 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1629 (env : ℕ → ℝ) :
    Annotated.value graph env 1629 = Annotated.value graph env 59 * Annotated.value graph env 1628 := by
  simpa [Instr.value] using Annotated.value_at graph env 1629 (.mul 59 1628)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1630 (env : ℕ → ℝ) :
    Annotated.value graph env 1630 = Annotated.value graph env 1629 + Annotated.value graph env 659 := by
  simpa [Instr.value] using Annotated.value_at graph env 1630 (.add 1629 659)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1631 (env : ℕ → ℝ) :
    Annotated.value graph env 1631 = Annotated.value graph env 62 * Annotated.value graph env 1628 := by
  simpa [Instr.value] using Annotated.value_at graph env 1631 (.mul 62 1628)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1632 (env : ℕ → ℝ) :
    Annotated.value graph env 1632 = Annotated.value graph env 661 + Annotated.value graph env 1631 := by
  simpa [Instr.value] using Annotated.value_at graph env 1632 (.add 661 1631)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1633 (env : ℕ → ℝ) :
    Annotated.value graph env 1633 = Annotated.value graph env 1626 + Annotated.value graph env 1630 := by
  simpa [Instr.value] using Annotated.value_at graph env 1633 (.add 1626 1630)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1634 (env : ℕ → ℝ) :
    Annotated.value graph env 1634 = Annotated.value graph env 1627 + Annotated.value graph env 1632 := by
  simpa [Instr.value] using Annotated.value_at graph env 1634 (.add 1627 1632)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1635 (env : ℕ → ℝ) :
    Annotated.value graph env 1635 = Annotated.value graph env 1508 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1635 (.mul 1508 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1636 (env : ℕ → ℝ) :
    Annotated.value graph env 1636 = Annotated.value graph env 80 * Annotated.value graph env 1635 := by
  simpa [Instr.value] using Annotated.value_at graph env 1636 (.mul 80 1635)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1637 (env : ℕ → ℝ) :
    Annotated.value graph env 1637 = Annotated.value graph env 1636 + Annotated.value graph env 669 := by
  simpa [Instr.value] using Annotated.value_at graph env 1637 (.add 1636 669)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1638 (env : ℕ → ℝ) :
    Annotated.value graph env 1638 = Annotated.value graph env 83 * Annotated.value graph env 1635 := by
  simpa [Instr.value] using Annotated.value_at graph env 1638 (.mul 83 1635)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1639 (env : ℕ → ℝ) :
    Annotated.value graph env 1639 = Annotated.value graph env 671 + Annotated.value graph env 1638 := by
  simpa [Instr.value] using Annotated.value_at graph env 1639 (.add 671 1638)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1640 (env : ℕ → ℝ) :
    Annotated.value graph env 1640 = Annotated.value graph env 1633 + Annotated.value graph env 1637 := by
  simpa [Instr.value] using Annotated.value_at graph env 1640 (.add 1633 1637)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1641 (env : ℕ → ℝ) :
    Annotated.value graph env 1641 = Annotated.value graph env 1634 + Annotated.value graph env 1639 := by
  simpa [Instr.value] using Annotated.value_at graph env 1641 (.add 1634 1639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1642 (env : ℕ → ℝ) :
    Annotated.value graph env 1642 = Annotated.value graph env 1519 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1642 (.mul 1519 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1643 (env : ℕ → ℝ) :
    Annotated.value graph env 1643 = Annotated.value graph env 108 * Annotated.value graph env 1642 := by
  simpa [Instr.value] using Annotated.value_at graph env 1643 (.mul 108 1642)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1644 (env : ℕ → ℝ) :
    Annotated.value graph env 1644 = Annotated.value graph env 1643 + Annotated.value graph env 679 := by
  simpa [Instr.value] using Annotated.value_at graph env 1644 (.add 1643 679)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1645 (env : ℕ → ℝ) :
    Annotated.value graph env 1645 = Annotated.value graph env 111 * Annotated.value graph env 1642 := by
  simpa [Instr.value] using Annotated.value_at graph env 1645 (.mul 111 1642)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1646 (env : ℕ → ℝ) :
    Annotated.value graph env 1646 = Annotated.value graph env 681 + Annotated.value graph env 1645 := by
  simpa [Instr.value] using Annotated.value_at graph env 1646 (.add 681 1645)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1647 (env : ℕ → ℝ) :
    Annotated.value graph env 1647 = Annotated.value graph env 1640 + Annotated.value graph env 1644 := by
  simpa [Instr.value] using Annotated.value_at graph env 1647 (.add 1640 1644)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1648 (env : ℕ → ℝ) :
    Annotated.value graph env 1648 = Annotated.value graph env 1641 + Annotated.value graph env 1646 := by
  simpa [Instr.value] using Annotated.value_at graph env 1648 (.add 1641 1646)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1649 (env : ℕ → ℝ) :
    Annotated.value graph env 1649 = Annotated.value graph env 1532 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1649 (.mul 1532 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1650 (env : ℕ → ℝ) :
    Annotated.value graph env 1650 = Annotated.value graph env 143 * Annotated.value graph env 1649 := by
  simpa [Instr.value] using Annotated.value_at graph env 1650 (.mul 143 1649)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1651 (env : ℕ → ℝ) :
    Annotated.value graph env 1651 = Annotated.value graph env 1650 + Annotated.value graph env 689 := by
  simpa [Instr.value] using Annotated.value_at graph env 1651 (.add 1650 689)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1652 (env : ℕ → ℝ) :
    Annotated.value graph env 1652 = Annotated.value graph env 146 * Annotated.value graph env 1649 := by
  simpa [Instr.value] using Annotated.value_at graph env 1652 (.mul 146 1649)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1653 (env : ℕ → ℝ) :
    Annotated.value graph env 1653 = Annotated.value graph env 691 + Annotated.value graph env 1652 := by
  simpa [Instr.value] using Annotated.value_at graph env 1653 (.add 691 1652)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1654 (env : ℕ → ℝ) :
    Annotated.value graph env 1654 = Annotated.value graph env 1647 + Annotated.value graph env 1651 := by
  simpa [Instr.value] using Annotated.value_at graph env 1654 (.add 1647 1651)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1655 (env : ℕ → ℝ) :
    Annotated.value graph env 1655 = Annotated.value graph env 1648 + Annotated.value graph env 1653 := by
  simpa [Instr.value] using Annotated.value_at graph env 1655 (.add 1648 1653)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1656 (env : ℕ → ℝ) :
    Annotated.value graph env 1656 = Annotated.value graph env 1545 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1656 (.mul 1545 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1657 (env : ℕ → ℝ) :
    Annotated.value graph env 1657 = Annotated.value graph env 185 * Annotated.value graph env 1656 := by
  simpa [Instr.value] using Annotated.value_at graph env 1657 (.mul 185 1656)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1658 (env : ℕ → ℝ) :
    Annotated.value graph env 1658 = Annotated.value graph env 1657 + Annotated.value graph env 699 := by
  simpa [Instr.value] using Annotated.value_at graph env 1658 (.add 1657 699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1659 (env : ℕ → ℝ) :
    Annotated.value graph env 1659 = Annotated.value graph env 188 * Annotated.value graph env 1656 := by
  simpa [Instr.value] using Annotated.value_at graph env 1659 (.mul 188 1656)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1660 (env : ℕ → ℝ) :
    Annotated.value graph env 1660 = Annotated.value graph env 701 + Annotated.value graph env 1659 := by
  simpa [Instr.value] using Annotated.value_at graph env 1660 (.add 701 1659)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1661 (env : ℕ → ℝ) :
    Annotated.value graph env 1661 = Annotated.value graph env 1654 + Annotated.value graph env 1658 := by
  simpa [Instr.value] using Annotated.value_at graph env 1661 (.add 1654 1658)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1662 (env : ℕ → ℝ) :
    Annotated.value graph env 1662 = Annotated.value graph env 1655 + Annotated.value graph env 1660 := by
  simpa [Instr.value] using Annotated.value_at graph env 1662 (.add 1655 1660)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1663 (env : ℕ → ℝ) :
    Annotated.value graph env 1663 = Annotated.value graph env 1558 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1663 (.mul 1558 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1664 (env : ℕ → ℝ) :
    Annotated.value graph env 1664 = Annotated.value graph env 234 * Annotated.value graph env 1663 := by
  simpa [Instr.value] using Annotated.value_at graph env 1664 (.mul 234 1663)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1665 (env : ℕ → ℝ) :
    Annotated.value graph env 1665 = Annotated.value graph env 1664 + Annotated.value graph env 709 := by
  simpa [Instr.value] using Annotated.value_at graph env 1665 (.add 1664 709)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1666 (env : ℕ → ℝ) :
    Annotated.value graph env 1666 = Annotated.value graph env 237 * Annotated.value graph env 1663 := by
  simpa [Instr.value] using Annotated.value_at graph env 1666 (.mul 237 1663)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1667 (env : ℕ → ℝ) :
    Annotated.value graph env 1667 = Annotated.value graph env 711 + Annotated.value graph env 1666 := by
  simpa [Instr.value] using Annotated.value_at graph env 1667 (.add 711 1666)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1668 (env : ℕ → ℝ) :
    Annotated.value graph env 1668 = Annotated.value graph env 1661 + Annotated.value graph env 1665 := by
  simpa [Instr.value] using Annotated.value_at graph env 1668 (.add 1661 1665)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1669 (env : ℕ → ℝ) :
    Annotated.value graph env 1669 = Annotated.value graph env 1662 + Annotated.value graph env 1667 := by
  simpa [Instr.value] using Annotated.value_at graph env 1669 (.add 1662 1667)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1670 (env : ℕ → ℝ) :
    Annotated.value graph env 1670 = Annotated.value graph env 1571 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1670 (.mul 1571 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1671 (env : ℕ → ℝ) :
    Annotated.value graph env 1671 = Annotated.value graph env 290 * Annotated.value graph env 1670 := by
  simpa [Instr.value] using Annotated.value_at graph env 1671 (.mul 290 1670)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1672 (env : ℕ → ℝ) :
    Annotated.value graph env 1672 = Annotated.value graph env 1671 + Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 1672 (.add 1671 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1673 (env : ℕ → ℝ) :
    Annotated.value graph env 1673 = Annotated.value graph env 293 * Annotated.value graph env 1670 := by
  simpa [Instr.value] using Annotated.value_at graph env 1673 (.mul 293 1670)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1674 (env : ℕ → ℝ) :
    Annotated.value graph env 1674 = Annotated.value graph env 721 + Annotated.value graph env 1673 := by
  simpa [Instr.value] using Annotated.value_at graph env 1674 (.add 721 1673)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1675 (env : ℕ → ℝ) :
    Annotated.value graph env 1675 = Annotated.value graph env 1668 + Annotated.value graph env 1672 := by
  simpa [Instr.value] using Annotated.value_at graph env 1675 (.add 1668 1672)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1676 (env : ℕ → ℝ) :
    Annotated.value graph env 1676 = Annotated.value graph env 1669 + Annotated.value graph env 1674 := by
  simpa [Instr.value] using Annotated.value_at graph env 1676 (.add 1669 1674)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1677 (env : ℕ → ℝ) :
    Annotated.value graph env 1677 = Annotated.value graph env 1584 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1677 (.mul 1584 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1678 (env : ℕ → ℝ) :
    Annotated.value graph env 1678 = Annotated.value graph env 353 * Annotated.value graph env 1677 := by
  simpa [Instr.value] using Annotated.value_at graph env 1678 (.mul 353 1677)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1679 (env : ℕ → ℝ) :
    Annotated.value graph env 1679 = Annotated.value graph env 1678 + Annotated.value graph env 729 := by
  simpa [Instr.value] using Annotated.value_at graph env 1679 (.add 1678 729)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1680 (env : ℕ → ℝ) :
    Annotated.value graph env 1680 = Annotated.value graph env 356 * Annotated.value graph env 1677 := by
  simpa [Instr.value] using Annotated.value_at graph env 1680 (.mul 356 1677)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1681 (env : ℕ → ℝ) :
    Annotated.value graph env 1681 = Annotated.value graph env 731 + Annotated.value graph env 1680 := by
  simpa [Instr.value] using Annotated.value_at graph env 1681 (.add 731 1680)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1682 (env : ℕ → ℝ) :
    Annotated.value graph env 1682 = Annotated.value graph env 1675 + Annotated.value graph env 1679 := by
  simpa [Instr.value] using Annotated.value_at graph env 1682 (.add 1675 1679)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1683 (env : ℕ → ℝ) :
    Annotated.value graph env 1683 = Annotated.value graph env 1676 + Annotated.value graph env 1681 := by
  simpa [Instr.value] using Annotated.value_at graph env 1683 (.add 1676 1681)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1684 (env : ℕ → ℝ) :
    Annotated.value graph env 1684 = Annotated.value graph env 1597 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1684 (.mul 1597 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1685 (env : ℕ → ℝ) :
    Annotated.value graph env 1685 = Annotated.value graph env 423 * Annotated.value graph env 1684 := by
  simpa [Instr.value] using Annotated.value_at graph env 1685 (.mul 423 1684)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1686 (env : ℕ → ℝ) :
    Annotated.value graph env 1686 = Annotated.value graph env 1685 + Annotated.value graph env 739 := by
  simpa [Instr.value] using Annotated.value_at graph env 1686 (.add 1685 739)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1687 (env : ℕ → ℝ) :
    Annotated.value graph env 1687 = Annotated.value graph env 426 * Annotated.value graph env 1684 := by
  simpa [Instr.value] using Annotated.value_at graph env 1687 (.mul 426 1684)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1688 (env : ℕ → ℝ) :
    Annotated.value graph env 1688 = Annotated.value graph env 741 + Annotated.value graph env 1687 := by
  simpa [Instr.value] using Annotated.value_at graph env 1688 (.add 741 1687)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1689 (env : ℕ → ℝ) :
    Annotated.value graph env 1689 = Annotated.value graph env 1682 + Annotated.value graph env 1686 := by
  simpa [Instr.value] using Annotated.value_at graph env 1689 (.add 1682 1686)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1690 (env : ℕ → ℝ) :
    Annotated.value graph env 1690 = Annotated.value graph env 1683 + Annotated.value graph env 1688 := by
  simpa [Instr.value] using Annotated.value_at graph env 1690 (.add 1683 1688)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1691 (env : ℕ → ℝ) :
    Annotated.value graph env 1691 = Annotated.value graph env 1610 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1691 (.mul 1610 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1692 (env : ℕ → ℝ) :
    Annotated.value graph env 1692 = Annotated.value graph env 500 * Annotated.value graph env 1691 := by
  simpa [Instr.value] using Annotated.value_at graph env 1692 (.mul 500 1691)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1693 (env : ℕ → ℝ) :
    Annotated.value graph env 1693 = Annotated.value graph env 1692 + Annotated.value graph env 749 := by
  simpa [Instr.value] using Annotated.value_at graph env 1693 (.add 1692 749)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1694 (env : ℕ → ℝ) :
    Annotated.value graph env 1694 = Annotated.value graph env 503 * Annotated.value graph env 1691 := by
  simpa [Instr.value] using Annotated.value_at graph env 1694 (.mul 503 1691)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1695 (env : ℕ → ℝ) :
    Annotated.value graph env 1695 = Annotated.value graph env 751 + Annotated.value graph env 1694 := by
  simpa [Instr.value] using Annotated.value_at graph env 1695 (.add 751 1694)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1696 (env : ℕ → ℝ) :
    Annotated.value graph env 1696 = Annotated.value graph env 1689 + Annotated.value graph env 1693 := by
  simpa [Instr.value] using Annotated.value_at graph env 1696 (.add 1689 1693)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1697 (env : ℕ → ℝ) :
    Annotated.value graph env 1697 = Annotated.value graph env 1690 + Annotated.value graph env 1695 := by
  simpa [Instr.value] using Annotated.value_at graph env 1697 (.add 1690 1695)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1698 (env : ℕ → ℝ) :
    Annotated.value graph env 1698 = env 15 := by
  simpa [Instr.value] using Annotated.value_at graph env 1698 (.input 15)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1699 (env : ℕ → ℝ) :
    Annotated.value graph env 1699 = Annotated.value graph env 1696 + Annotated.value graph env 1698 := by
  simpa [Instr.value] using Annotated.value_at graph env 1699 (.add 1696 1698)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1700 (env : ℕ → ℝ) :
    Annotated.value graph env 1700 = env 16 := by
  simpa [Instr.value] using Annotated.value_at graph env 1700 (.input 16)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1701 (env : ℕ → ℝ) :
    Annotated.value graph env 1701 = Annotated.value graph env 1697 + Annotated.value graph env 1700 := by
  simpa [Instr.value] using Annotated.value_at graph env 1701 (.add 1697 1700)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1702 (env : ℕ → ℝ) :
    Annotated.value graph env 1702 = Annotated.value graph env 3 * Annotated.value graph env 1621 := by
  simpa [Instr.value] using Annotated.value_at graph env 1702 (.mul 3 1621)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1703 (env : ℕ → ℝ) :
    Annotated.value graph env 1703 = Annotated.value graph env 1702 + Annotated.value graph env 639 := by
  simpa [Instr.value] using Annotated.value_at graph env 1703 (.add 1702 639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1704 (env : ℕ → ℝ) :
    Annotated.value graph env 1704 = Annotated.value graph env 4 * Annotated.value graph env 1621 := by
  simpa [Instr.value] using Annotated.value_at graph env 1704 (.mul 4 1621)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1705 (env : ℕ → ℝ) :
    Annotated.value graph env 1705 = Annotated.value graph env 641 + Annotated.value graph env 1704 := by
  simpa [Instr.value] using Annotated.value_at graph env 1705 (.add 641 1704)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1706 (env : ℕ → ℝ) :
    Annotated.value graph env 1706 = Annotated.value graph env 764 + Annotated.value graph env 1703 := by
  simpa [Instr.value] using Annotated.value_at graph env 1706 (.add 764 1703)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1707 (env : ℕ → ℝ) :
    Annotated.value graph env 1707 = Annotated.value graph env 765 + Annotated.value graph env 1705 := by
  simpa [Instr.value] using Annotated.value_at graph env 1707 (.add 765 1705)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1708 (env : ℕ → ℝ) :
    Annotated.value graph env 1708 = Annotated.value graph env 1498 * Annotated.value graph env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 1708 (.mul 1498 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1709 (env : ℕ → ℝ) :
    Annotated.value graph env 1709 = Annotated.value graph env 52 * Annotated.value graph env 1708 := by
  simpa [Instr.value] using Annotated.value_at graph env 1709 (.mul 52 1708)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1710 (env : ℕ → ℝ) :
    Annotated.value graph env 1710 = Annotated.value graph env 1709 + Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 1710 (.add 1709 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1711 (env : ℕ → ℝ) :
    Annotated.value graph env 1711 = Annotated.value graph env 55 * Annotated.value graph env 1708 := by
  simpa [Instr.value] using Annotated.value_at graph env 1711 (.mul 55 1708)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1712 (env : ℕ → ℝ) :
    Annotated.value graph env 1712 = Annotated.value graph env 777 + Annotated.value graph env 1711 := by
  simpa [Instr.value] using Annotated.value_at graph env 1712 (.add 777 1711)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1713 (env : ℕ → ℝ) :
    Annotated.value graph env 1713 = Annotated.value graph env 1706 + Annotated.value graph env 1710 := by
  simpa [Instr.value] using Annotated.value_at graph env 1713 (.add 1706 1710)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1714 (env : ℕ → ℝ) :
    Annotated.value graph env 1714 = Annotated.value graph env 1707 + Annotated.value graph env 1712 := by
  simpa [Instr.value] using Annotated.value_at graph env 1714 (.add 1707 1712)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1715 (env : ℕ → ℝ) :
    Annotated.value graph env 1715 = Annotated.value graph env 1508 * Annotated.value graph env 782 := by
  simpa [Instr.value] using Annotated.value_at graph env 1715 (.mul 1508 782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1716 (env : ℕ → ℝ) :
    Annotated.value graph env 1716 = Annotated.value graph env 73 * Annotated.value graph env 1715 := by
  simpa [Instr.value] using Annotated.value_at graph env 1716 (.mul 73 1715)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1717 (env : ℕ → ℝ) :
    Annotated.value graph env 1717 = Annotated.value graph env 1716 + Annotated.value graph env 786 := by
  simpa [Instr.value] using Annotated.value_at graph env 1717 (.add 1716 786)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1718 (env : ℕ → ℝ) :
    Annotated.value graph env 1718 = Annotated.value graph env 76 * Annotated.value graph env 1715 := by
  simpa [Instr.value] using Annotated.value_at graph env 1718 (.mul 76 1715)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1719 (env : ℕ → ℝ) :
    Annotated.value graph env 1719 = Annotated.value graph env 788 + Annotated.value graph env 1718 := by
  simpa [Instr.value] using Annotated.value_at graph env 1719 (.add 788 1718)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1720 (env : ℕ → ℝ) :
    Annotated.value graph env 1720 = Annotated.value graph env 1713 + Annotated.value graph env 1717 := by
  simpa [Instr.value] using Annotated.value_at graph env 1720 (.add 1713 1717)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1721 (env : ℕ → ℝ) :
    Annotated.value graph env 1721 = Annotated.value graph env 1714 + Annotated.value graph env 1719 := by
  simpa [Instr.value] using Annotated.value_at graph env 1721 (.add 1714 1719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1722 (env : ℕ → ℝ) :
    Annotated.value graph env 1722 = Annotated.value graph env 1519 * Annotated.value graph env 793 := by
  simpa [Instr.value] using Annotated.value_at graph env 1722 (.mul 1519 793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1723 (env : ℕ → ℝ) :
    Annotated.value graph env 1723 = Annotated.value graph env 101 * Annotated.value graph env 1722 := by
  simpa [Instr.value] using Annotated.value_at graph env 1723 (.mul 101 1722)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1724 (env : ℕ → ℝ) :
    Annotated.value graph env 1724 = Annotated.value graph env 1723 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 1724 (.add 1723 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1725 (env : ℕ → ℝ) :
    Annotated.value graph env 1725 = Annotated.value graph env 104 * Annotated.value graph env 1722 := by
  simpa [Instr.value] using Annotated.value_at graph env 1725 (.mul 104 1722)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1726 (env : ℕ → ℝ) :
    Annotated.value graph env 1726 = Annotated.value graph env 799 + Annotated.value graph env 1725 := by
  simpa [Instr.value] using Annotated.value_at graph env 1726 (.add 799 1725)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1727 (env : ℕ → ℝ) :
    Annotated.value graph env 1727 = Annotated.value graph env 1720 + Annotated.value graph env 1724 := by
  simpa [Instr.value] using Annotated.value_at graph env 1727 (.add 1720 1724)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1728 (env : ℕ → ℝ) :
    Annotated.value graph env 1728 = Annotated.value graph env 1721 + Annotated.value graph env 1726 := by
  simpa [Instr.value] using Annotated.value_at graph env 1728 (.add 1721 1726)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1729 (env : ℕ → ℝ) :
    Annotated.value graph env 1729 = Annotated.value graph env 1532 * Annotated.value graph env 804 := by
  simpa [Instr.value] using Annotated.value_at graph env 1729 (.mul 1532 804)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1730 (env : ℕ → ℝ) :
    Annotated.value graph env 1730 = Annotated.value graph env 136 * Annotated.value graph env 1729 := by
  simpa [Instr.value] using Annotated.value_at graph env 1730 (.mul 136 1729)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1731 (env : ℕ → ℝ) :
    Annotated.value graph env 1731 = Annotated.value graph env 1730 + Annotated.value graph env 808 := by
  simpa [Instr.value] using Annotated.value_at graph env 1731 (.add 1730 808)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1732 (env : ℕ → ℝ) :
    Annotated.value graph env 1732 = Annotated.value graph env 139 * Annotated.value graph env 1729 := by
  simpa [Instr.value] using Annotated.value_at graph env 1732 (.mul 139 1729)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1733 (env : ℕ → ℝ) :
    Annotated.value graph env 1733 = Annotated.value graph env 810 + Annotated.value graph env 1732 := by
  simpa [Instr.value] using Annotated.value_at graph env 1733 (.add 810 1732)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1734 (env : ℕ → ℝ) :
    Annotated.value graph env 1734 = Annotated.value graph env 1727 + Annotated.value graph env 1731 := by
  simpa [Instr.value] using Annotated.value_at graph env 1734 (.add 1727 1731)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1735 (env : ℕ → ℝ) :
    Annotated.value graph env 1735 = Annotated.value graph env 1728 + Annotated.value graph env 1733 := by
  simpa [Instr.value] using Annotated.value_at graph env 1735 (.add 1728 1733)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1736 (env : ℕ → ℝ) :
    Annotated.value graph env 1736 = Annotated.value graph env 1545 * Annotated.value graph env 815 := by
  simpa [Instr.value] using Annotated.value_at graph env 1736 (.mul 1545 815)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1737 (env : ℕ → ℝ) :
    Annotated.value graph env 1737 = Annotated.value graph env 178 * Annotated.value graph env 1736 := by
  simpa [Instr.value] using Annotated.value_at graph env 1737 (.mul 178 1736)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1738 (env : ℕ → ℝ) :
    Annotated.value graph env 1738 = Annotated.value graph env 1737 + Annotated.value graph env 819 := by
  simpa [Instr.value] using Annotated.value_at graph env 1738 (.add 1737 819)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1739 (env : ℕ → ℝ) :
    Annotated.value graph env 1739 = Annotated.value graph env 181 * Annotated.value graph env 1736 := by
  simpa [Instr.value] using Annotated.value_at graph env 1739 (.mul 181 1736)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1740 (env : ℕ → ℝ) :
    Annotated.value graph env 1740 = Annotated.value graph env 821 + Annotated.value graph env 1739 := by
  simpa [Instr.value] using Annotated.value_at graph env 1740 (.add 821 1739)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1741 (env : ℕ → ℝ) :
    Annotated.value graph env 1741 = Annotated.value graph env 1734 + Annotated.value graph env 1738 := by
  simpa [Instr.value] using Annotated.value_at graph env 1741 (.add 1734 1738)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1742 (env : ℕ → ℝ) :
    Annotated.value graph env 1742 = Annotated.value graph env 1735 + Annotated.value graph env 1740 := by
  simpa [Instr.value] using Annotated.value_at graph env 1742 (.add 1735 1740)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1743 (env : ℕ → ℝ) :
    Annotated.value graph env 1743 = Annotated.value graph env 1558 * Annotated.value graph env 826 := by
  simpa [Instr.value] using Annotated.value_at graph env 1743 (.mul 1558 826)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1744 (env : ℕ → ℝ) :
    Annotated.value graph env 1744 = Annotated.value graph env 227 * Annotated.value graph env 1743 := by
  simpa [Instr.value] using Annotated.value_at graph env 1744 (.mul 227 1743)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1745 (env : ℕ → ℝ) :
    Annotated.value graph env 1745 = Annotated.value graph env 1744 + Annotated.value graph env 830 := by
  simpa [Instr.value] using Annotated.value_at graph env 1745 (.add 1744 830)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1746 (env : ℕ → ℝ) :
    Annotated.value graph env 1746 = Annotated.value graph env 230 * Annotated.value graph env 1743 := by
  simpa [Instr.value] using Annotated.value_at graph env 1746 (.mul 230 1743)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1747 (env : ℕ → ℝ) :
    Annotated.value graph env 1747 = Annotated.value graph env 832 + Annotated.value graph env 1746 := by
  simpa [Instr.value] using Annotated.value_at graph env 1747 (.add 832 1746)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1748 (env : ℕ → ℝ) :
    Annotated.value graph env 1748 = Annotated.value graph env 1741 + Annotated.value graph env 1745 := by
  simpa [Instr.value] using Annotated.value_at graph env 1748 (.add 1741 1745)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1749 (env : ℕ → ℝ) :
    Annotated.value graph env 1749 = Annotated.value graph env 1742 + Annotated.value graph env 1747 := by
  simpa [Instr.value] using Annotated.value_at graph env 1749 (.add 1742 1747)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1750 (env : ℕ → ℝ) :
    Annotated.value graph env 1750 = Annotated.value graph env 1571 * Annotated.value graph env 837 := by
  simpa [Instr.value] using Annotated.value_at graph env 1750 (.mul 1571 837)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1751 (env : ℕ → ℝ) :
    Annotated.value graph env 1751 = Annotated.value graph env 283 * Annotated.value graph env 1750 := by
  simpa [Instr.value] using Annotated.value_at graph env 1751 (.mul 283 1750)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1752 (env : ℕ → ℝ) :
    Annotated.value graph env 1752 = Annotated.value graph env 1751 + Annotated.value graph env 841 := by
  simpa [Instr.value] using Annotated.value_at graph env 1752 (.add 1751 841)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1753 (env : ℕ → ℝ) :
    Annotated.value graph env 1753 = Annotated.value graph env 286 * Annotated.value graph env 1750 := by
  simpa [Instr.value] using Annotated.value_at graph env 1753 (.mul 286 1750)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1754 (env : ℕ → ℝ) :
    Annotated.value graph env 1754 = Annotated.value graph env 843 + Annotated.value graph env 1753 := by
  simpa [Instr.value] using Annotated.value_at graph env 1754 (.add 843 1753)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1755 (env : ℕ → ℝ) :
    Annotated.value graph env 1755 = Annotated.value graph env 1748 + Annotated.value graph env 1752 := by
  simpa [Instr.value] using Annotated.value_at graph env 1755 (.add 1748 1752)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1756 (env : ℕ → ℝ) :
    Annotated.value graph env 1756 = Annotated.value graph env 1749 + Annotated.value graph env 1754 := by
  simpa [Instr.value] using Annotated.value_at graph env 1756 (.add 1749 1754)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1757 (env : ℕ → ℝ) :
    Annotated.value graph env 1757 = Annotated.value graph env 1584 * Annotated.value graph env 848 := by
  simpa [Instr.value] using Annotated.value_at graph env 1757 (.mul 1584 848)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1758 (env : ℕ → ℝ) :
    Annotated.value graph env 1758 = Annotated.value graph env 346 * Annotated.value graph env 1757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1758 (.mul 346 1757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1759 (env : ℕ → ℝ) :
    Annotated.value graph env 1759 = Annotated.value graph env 1758 + Annotated.value graph env 852 := by
  simpa [Instr.value] using Annotated.value_at graph env 1759 (.add 1758 852)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1760 (env : ℕ → ℝ) :
    Annotated.value graph env 1760 = Annotated.value graph env 349 * Annotated.value graph env 1757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1760 (.mul 349 1757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1761 (env : ℕ → ℝ) :
    Annotated.value graph env 1761 = Annotated.value graph env 854 + Annotated.value graph env 1760 := by
  simpa [Instr.value] using Annotated.value_at graph env 1761 (.add 854 1760)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1762 (env : ℕ → ℝ) :
    Annotated.value graph env 1762 = Annotated.value graph env 1755 + Annotated.value graph env 1759 := by
  simpa [Instr.value] using Annotated.value_at graph env 1762 (.add 1755 1759)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1763 (env : ℕ → ℝ) :
    Annotated.value graph env 1763 = Annotated.value graph env 1756 + Annotated.value graph env 1761 := by
  simpa [Instr.value] using Annotated.value_at graph env 1763 (.add 1756 1761)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1764 (env : ℕ → ℝ) :
    Annotated.value graph env 1764 = Annotated.value graph env 1597 * Annotated.value graph env 859 := by
  simpa [Instr.value] using Annotated.value_at graph env 1764 (.mul 1597 859)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1765 (env : ℕ → ℝ) :
    Annotated.value graph env 1765 = Annotated.value graph env 416 * Annotated.value graph env 1764 := by
  simpa [Instr.value] using Annotated.value_at graph env 1765 (.mul 416 1764)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1766 (env : ℕ → ℝ) :
    Annotated.value graph env 1766 = Annotated.value graph env 1765 + Annotated.value graph env 863 := by
  simpa [Instr.value] using Annotated.value_at graph env 1766 (.add 1765 863)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1767 (env : ℕ → ℝ) :
    Annotated.value graph env 1767 = Annotated.value graph env 419 * Annotated.value graph env 1764 := by
  simpa [Instr.value] using Annotated.value_at graph env 1767 (.mul 419 1764)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1768 (env : ℕ → ℝ) :
    Annotated.value graph env 1768 = Annotated.value graph env 865 + Annotated.value graph env 1767 := by
  simpa [Instr.value] using Annotated.value_at graph env 1768 (.add 865 1767)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1769 (env : ℕ → ℝ) :
    Annotated.value graph env 1769 = Annotated.value graph env 1762 + Annotated.value graph env 1766 := by
  simpa [Instr.value] using Annotated.value_at graph env 1769 (.add 1762 1766)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1770 (env : ℕ → ℝ) :
    Annotated.value graph env 1770 = Annotated.value graph env 1763 + Annotated.value graph env 1768 := by
  simpa [Instr.value] using Annotated.value_at graph env 1770 (.add 1763 1768)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1771 (env : ℕ → ℝ) :
    Annotated.value graph env 1771 = Annotated.value graph env 1610 * Annotated.value graph env 870 := by
  simpa [Instr.value] using Annotated.value_at graph env 1771 (.mul 1610 870)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1772 (env : ℕ → ℝ) :
    Annotated.value graph env 1772 = Annotated.value graph env 493 * Annotated.value graph env 1771 := by
  simpa [Instr.value] using Annotated.value_at graph env 1772 (.mul 493 1771)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1773 (env : ℕ → ℝ) :
    Annotated.value graph env 1773 = Annotated.value graph env 1772 + Annotated.value graph env 874 := by
  simpa [Instr.value] using Annotated.value_at graph env 1773 (.add 1772 874)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1774 (env : ℕ → ℝ) :
    Annotated.value graph env 1774 = Annotated.value graph env 496 * Annotated.value graph env 1771 := by
  simpa [Instr.value] using Annotated.value_at graph env 1774 (.mul 496 1771)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1775 (env : ℕ → ℝ) :
    Annotated.value graph env 1775 = Annotated.value graph env 876 + Annotated.value graph env 1774 := by
  simpa [Instr.value] using Annotated.value_at graph env 1775 (.add 876 1774)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1776 (env : ℕ → ℝ) :
    Annotated.value graph env 1776 = Annotated.value graph env 1769 + Annotated.value graph env 1773 := by
  simpa [Instr.value] using Annotated.value_at graph env 1776 (.add 1769 1773)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1777 (env : ℕ → ℝ) :
    Annotated.value graph env 1777 = Annotated.value graph env 1770 + Annotated.value graph env 1775 := by
  simpa [Instr.value] using Annotated.value_at graph env 1777 (.add 1770 1775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1778 (env : ℕ → ℝ) :
    Annotated.value graph env 1778 = env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 1778 (.input 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1779 (env : ℕ → ℝ) :
    Annotated.value graph env 1779 = Annotated.value graph env 1776 + Annotated.value graph env 1778 := by
  simpa [Instr.value] using Annotated.value_at graph env 1779 (.add 1776 1778)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1780 (env : ℕ → ℝ) :
    Annotated.value graph env 1780 = env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1780 (.input 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1781 (env : ℕ → ℝ) :
    Annotated.value graph env 1781 = Annotated.value graph env 1777 + Annotated.value graph env 1780 := by
  simpa [Instr.value] using Annotated.value_at graph env 1781 (.add 1777 1780)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1782 (env : ℕ → ℝ) :
    Annotated.value graph env 1782 = Annotated.value graph env 1502 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1782 (.mul 1502 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1783 (env : ℕ → ℝ) :
    Annotated.value graph env 1783 = Annotated.value graph env 59 * Annotated.value graph env 1782 := by
  simpa [Instr.value] using Annotated.value_at graph env 1783 (.mul 59 1782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1784 (env : ℕ → ℝ) :
    Annotated.value graph env 1784 = Annotated.value graph env 1783 + Annotated.value graph env 659 := by
  simpa [Instr.value] using Annotated.value_at graph env 1784 (.add 1783 659)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1785 (env : ℕ → ℝ) :
    Annotated.value graph env 1785 = Annotated.value graph env 62 * Annotated.value graph env 1782 := by
  simpa [Instr.value] using Annotated.value_at graph env 1785 (.mul 62 1782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1786 (env : ℕ → ℝ) :
    Annotated.value graph env 1786 = Annotated.value graph env 661 + Annotated.value graph env 1785 := by
  simpa [Instr.value] using Annotated.value_at graph env 1786 (.add 661 1785)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1787 (env : ℕ → ℝ) :
    Annotated.value graph env 1787 = Annotated.value graph env 897 + Annotated.value graph env 1784 := by
  simpa [Instr.value] using Annotated.value_at graph env 1787 (.add 897 1784)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1788 (env : ℕ → ℝ) :
    Annotated.value graph env 1788 = Annotated.value graph env 898 + Annotated.value graph env 1786 := by
  simpa [Instr.value] using Annotated.value_at graph env 1788 (.add 898 1786)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1789 (env : ℕ → ℝ) :
    Annotated.value graph env 1789 = Annotated.value graph env 1512 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1789 (.mul 1512 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1790 (env : ℕ → ℝ) :
    Annotated.value graph env 1790 = Annotated.value graph env 80 * Annotated.value graph env 1789 := by
  simpa [Instr.value] using Annotated.value_at graph env 1790 (.mul 80 1789)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1791 (env : ℕ → ℝ) :
    Annotated.value graph env 1791 = Annotated.value graph env 1790 + Annotated.value graph env 669 := by
  simpa [Instr.value] using Annotated.value_at graph env 1791 (.add 1790 669)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1792 (env : ℕ → ℝ) :
    Annotated.value graph env 1792 = Annotated.value graph env 83 * Annotated.value graph env 1789 := by
  simpa [Instr.value] using Annotated.value_at graph env 1792 (.mul 83 1789)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1793 (env : ℕ → ℝ) :
    Annotated.value graph env 1793 = Annotated.value graph env 671 + Annotated.value graph env 1792 := by
  simpa [Instr.value] using Annotated.value_at graph env 1793 (.add 671 1792)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1794 (env : ℕ → ℝ) :
    Annotated.value graph env 1794 = Annotated.value graph env 1787 + Annotated.value graph env 1791 := by
  simpa [Instr.value] using Annotated.value_at graph env 1794 (.add 1787 1791)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1795 (env : ℕ → ℝ) :
    Annotated.value graph env 1795 = Annotated.value graph env 1788 + Annotated.value graph env 1793 := by
  simpa [Instr.value] using Annotated.value_at graph env 1795 (.add 1788 1793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1796 (env : ℕ → ℝ) :
    Annotated.value graph env 1796 = Annotated.value graph env 1524 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1796 (.mul 1524 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1797 (env : ℕ → ℝ) :
    Annotated.value graph env 1797 = Annotated.value graph env 108 * Annotated.value graph env 1796 := by
  simpa [Instr.value] using Annotated.value_at graph env 1797 (.mul 108 1796)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1798 (env : ℕ → ℝ) :
    Annotated.value graph env 1798 = Annotated.value graph env 1797 + Annotated.value graph env 679 := by
  simpa [Instr.value] using Annotated.value_at graph env 1798 (.add 1797 679)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1799 (env : ℕ → ℝ) :
    Annotated.value graph env 1799 = Annotated.value graph env 111 * Annotated.value graph env 1796 := by
  simpa [Instr.value] using Annotated.value_at graph env 1799 (.mul 111 1796)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1800 (env : ℕ → ℝ) :
    Annotated.value graph env 1800 = Annotated.value graph env 681 + Annotated.value graph env 1799 := by
  simpa [Instr.value] using Annotated.value_at graph env 1800 (.add 681 1799)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1801 (env : ℕ → ℝ) :
    Annotated.value graph env 1801 = Annotated.value graph env 1794 + Annotated.value graph env 1798 := by
  simpa [Instr.value] using Annotated.value_at graph env 1801 (.add 1794 1798)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1802 (env : ℕ → ℝ) :
    Annotated.value graph env 1802 = Annotated.value graph env 1795 + Annotated.value graph env 1800 := by
  simpa [Instr.value] using Annotated.value_at graph env 1802 (.add 1795 1800)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1803 (env : ℕ → ℝ) :
    Annotated.value graph env 1803 = Annotated.value graph env 1537 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1803 (.mul 1537 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1804 (env : ℕ → ℝ) :
    Annotated.value graph env 1804 = Annotated.value graph env 143 * Annotated.value graph env 1803 := by
  simpa [Instr.value] using Annotated.value_at graph env 1804 (.mul 143 1803)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1805 (env : ℕ → ℝ) :
    Annotated.value graph env 1805 = Annotated.value graph env 1804 + Annotated.value graph env 689 := by
  simpa [Instr.value] using Annotated.value_at graph env 1805 (.add 1804 689)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1806 (env : ℕ → ℝ) :
    Annotated.value graph env 1806 = Annotated.value graph env 146 * Annotated.value graph env 1803 := by
  simpa [Instr.value] using Annotated.value_at graph env 1806 (.mul 146 1803)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1807 (env : ℕ → ℝ) :
    Annotated.value graph env 1807 = Annotated.value graph env 691 + Annotated.value graph env 1806 := by
  simpa [Instr.value] using Annotated.value_at graph env 1807 (.add 691 1806)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1808 (env : ℕ → ℝ) :
    Annotated.value graph env 1808 = Annotated.value graph env 1801 + Annotated.value graph env 1805 := by
  simpa [Instr.value] using Annotated.value_at graph env 1808 (.add 1801 1805)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1809 (env : ℕ → ℝ) :
    Annotated.value graph env 1809 = Annotated.value graph env 1802 + Annotated.value graph env 1807 := by
  simpa [Instr.value] using Annotated.value_at graph env 1809 (.add 1802 1807)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1810 (env : ℕ → ℝ) :
    Annotated.value graph env 1810 = Annotated.value graph env 1550 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1810 (.mul 1550 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1811 (env : ℕ → ℝ) :
    Annotated.value graph env 1811 = Annotated.value graph env 185 * Annotated.value graph env 1810 := by
  simpa [Instr.value] using Annotated.value_at graph env 1811 (.mul 185 1810)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1812 (env : ℕ → ℝ) :
    Annotated.value graph env 1812 = Annotated.value graph env 1811 + Annotated.value graph env 699 := by
  simpa [Instr.value] using Annotated.value_at graph env 1812 (.add 1811 699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1813 (env : ℕ → ℝ) :
    Annotated.value graph env 1813 = Annotated.value graph env 188 * Annotated.value graph env 1810 := by
  simpa [Instr.value] using Annotated.value_at graph env 1813 (.mul 188 1810)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1814 (env : ℕ → ℝ) :
    Annotated.value graph env 1814 = Annotated.value graph env 701 + Annotated.value graph env 1813 := by
  simpa [Instr.value] using Annotated.value_at graph env 1814 (.add 701 1813)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1815 (env : ℕ → ℝ) :
    Annotated.value graph env 1815 = Annotated.value graph env 1808 + Annotated.value graph env 1812 := by
  simpa [Instr.value] using Annotated.value_at graph env 1815 (.add 1808 1812)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1816 (env : ℕ → ℝ) :
    Annotated.value graph env 1816 = Annotated.value graph env 1809 + Annotated.value graph env 1814 := by
  simpa [Instr.value] using Annotated.value_at graph env 1816 (.add 1809 1814)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1817 (env : ℕ → ℝ) :
    Annotated.value graph env 1817 = Annotated.value graph env 1563 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1817 (.mul 1563 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1818 (env : ℕ → ℝ) :
    Annotated.value graph env 1818 = Annotated.value graph env 234 * Annotated.value graph env 1817 := by
  simpa [Instr.value] using Annotated.value_at graph env 1818 (.mul 234 1817)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1819 (env : ℕ → ℝ) :
    Annotated.value graph env 1819 = Annotated.value graph env 1818 + Annotated.value graph env 709 := by
  simpa [Instr.value] using Annotated.value_at graph env 1819 (.add 1818 709)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1820 (env : ℕ → ℝ) :
    Annotated.value graph env 1820 = Annotated.value graph env 237 * Annotated.value graph env 1817 := by
  simpa [Instr.value] using Annotated.value_at graph env 1820 (.mul 237 1817)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1821 (env : ℕ → ℝ) :
    Annotated.value graph env 1821 = Annotated.value graph env 711 + Annotated.value graph env 1820 := by
  simpa [Instr.value] using Annotated.value_at graph env 1821 (.add 711 1820)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1822 (env : ℕ → ℝ) :
    Annotated.value graph env 1822 = Annotated.value graph env 1815 + Annotated.value graph env 1819 := by
  simpa [Instr.value] using Annotated.value_at graph env 1822 (.add 1815 1819)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1823 (env : ℕ → ℝ) :
    Annotated.value graph env 1823 = Annotated.value graph env 1816 + Annotated.value graph env 1821 := by
  simpa [Instr.value] using Annotated.value_at graph env 1823 (.add 1816 1821)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1824 (env : ℕ → ℝ) :
    Annotated.value graph env 1824 = Annotated.value graph env 1576 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1824 (.mul 1576 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1825 (env : ℕ → ℝ) :
    Annotated.value graph env 1825 = Annotated.value graph env 290 * Annotated.value graph env 1824 := by
  simpa [Instr.value] using Annotated.value_at graph env 1825 (.mul 290 1824)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1826 (env : ℕ → ℝ) :
    Annotated.value graph env 1826 = Annotated.value graph env 1825 + Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 1826 (.add 1825 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1827 (env : ℕ → ℝ) :
    Annotated.value graph env 1827 = Annotated.value graph env 293 * Annotated.value graph env 1824 := by
  simpa [Instr.value] using Annotated.value_at graph env 1827 (.mul 293 1824)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1828 (env : ℕ → ℝ) :
    Annotated.value graph env 1828 = Annotated.value graph env 721 + Annotated.value graph env 1827 := by
  simpa [Instr.value] using Annotated.value_at graph env 1828 (.add 721 1827)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1829 (env : ℕ → ℝ) :
    Annotated.value graph env 1829 = Annotated.value graph env 1822 + Annotated.value graph env 1826 := by
  simpa [Instr.value] using Annotated.value_at graph env 1829 (.add 1822 1826)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1830 (env : ℕ → ℝ) :
    Annotated.value graph env 1830 = Annotated.value graph env 1823 + Annotated.value graph env 1828 := by
  simpa [Instr.value] using Annotated.value_at graph env 1830 (.add 1823 1828)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1831 (env : ℕ → ℝ) :
    Annotated.value graph env 1831 = Annotated.value graph env 1589 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1831 (.mul 1589 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1832 (env : ℕ → ℝ) :
    Annotated.value graph env 1832 = Annotated.value graph env 353 * Annotated.value graph env 1831 := by
  simpa [Instr.value] using Annotated.value_at graph env 1832 (.mul 353 1831)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1833 (env : ℕ → ℝ) :
    Annotated.value graph env 1833 = Annotated.value graph env 1832 + Annotated.value graph env 729 := by
  simpa [Instr.value] using Annotated.value_at graph env 1833 (.add 1832 729)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1834 (env : ℕ → ℝ) :
    Annotated.value graph env 1834 = Annotated.value graph env 356 * Annotated.value graph env 1831 := by
  simpa [Instr.value] using Annotated.value_at graph env 1834 (.mul 356 1831)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1835 (env : ℕ → ℝ) :
    Annotated.value graph env 1835 = Annotated.value graph env 731 + Annotated.value graph env 1834 := by
  simpa [Instr.value] using Annotated.value_at graph env 1835 (.add 731 1834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1836 (env : ℕ → ℝ) :
    Annotated.value graph env 1836 = Annotated.value graph env 1829 + Annotated.value graph env 1833 := by
  simpa [Instr.value] using Annotated.value_at graph env 1836 (.add 1829 1833)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1837 (env : ℕ → ℝ) :
    Annotated.value graph env 1837 = Annotated.value graph env 1830 + Annotated.value graph env 1835 := by
  simpa [Instr.value] using Annotated.value_at graph env 1837 (.add 1830 1835)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1838 (env : ℕ → ℝ) :
    Annotated.value graph env 1838 = Annotated.value graph env 1602 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1838 (.mul 1602 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1839 (env : ℕ → ℝ) :
    Annotated.value graph env 1839 = Annotated.value graph env 423 * Annotated.value graph env 1838 := by
  simpa [Instr.value] using Annotated.value_at graph env 1839 (.mul 423 1838)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1840 (env : ℕ → ℝ) :
    Annotated.value graph env 1840 = Annotated.value graph env 1839 + Annotated.value graph env 739 := by
  simpa [Instr.value] using Annotated.value_at graph env 1840 (.add 1839 739)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1841 (env : ℕ → ℝ) :
    Annotated.value graph env 1841 = Annotated.value graph env 426 * Annotated.value graph env 1838 := by
  simpa [Instr.value] using Annotated.value_at graph env 1841 (.mul 426 1838)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1842 (env : ℕ → ℝ) :
    Annotated.value graph env 1842 = Annotated.value graph env 741 + Annotated.value graph env 1841 := by
  simpa [Instr.value] using Annotated.value_at graph env 1842 (.add 741 1841)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1843 (env : ℕ → ℝ) :
    Annotated.value graph env 1843 = Annotated.value graph env 1836 + Annotated.value graph env 1840 := by
  simpa [Instr.value] using Annotated.value_at graph env 1843 (.add 1836 1840)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1844 (env : ℕ → ℝ) :
    Annotated.value graph env 1844 = Annotated.value graph env 1837 + Annotated.value graph env 1842 := by
  simpa [Instr.value] using Annotated.value_at graph env 1844 (.add 1837 1842)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1845 (env : ℕ → ℝ) :
    Annotated.value graph env 1845 = Annotated.value graph env 1615 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1845 (.mul 1615 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1846 (env : ℕ → ℝ) :
    Annotated.value graph env 1846 = Annotated.value graph env 500 * Annotated.value graph env 1845 := by
  simpa [Instr.value] using Annotated.value_at graph env 1846 (.mul 500 1845)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1847 (env : ℕ → ℝ) :
    Annotated.value graph env 1847 = Annotated.value graph env 1846 + Annotated.value graph env 749 := by
  simpa [Instr.value] using Annotated.value_at graph env 1847 (.add 1846 749)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1848 (env : ℕ → ℝ) :
    Annotated.value graph env 1848 = Annotated.value graph env 503 * Annotated.value graph env 1845 := by
  simpa [Instr.value] using Annotated.value_at graph env 1848 (.mul 503 1845)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1849 (env : ℕ → ℝ) :
    Annotated.value graph env 1849 = Annotated.value graph env 751 + Annotated.value graph env 1848 := by
  simpa [Instr.value] using Annotated.value_at graph env 1849 (.add 751 1848)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1850 (env : ℕ → ℝ) :
    Annotated.value graph env 1850 = Annotated.value graph env 1843 + Annotated.value graph env 1847 := by
  simpa [Instr.value] using Annotated.value_at graph env 1850 (.add 1843 1847)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1851 (env : ℕ → ℝ) :
    Annotated.value graph env 1851 = Annotated.value graph env 1844 + Annotated.value graph env 1849 := by
  simpa [Instr.value] using Annotated.value_at graph env 1851 (.add 1844 1849)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1852 (env : ℕ → ℝ) :
    Annotated.value graph env 1852 = env 19 := by
  simpa [Instr.value] using Annotated.value_at graph env 1852 (.input 19)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1853 (env : ℕ → ℝ) :
    Annotated.value graph env 1853 = Annotated.value graph env 1850 + Annotated.value graph env 1852 := by
  simpa [Instr.value] using Annotated.value_at graph env 1853 (.add 1850 1852)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1854 (env : ℕ → ℝ) :
    Annotated.value graph env 1854 = env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 1854 (.input 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1855 (env : ℕ → ℝ) :
    Annotated.value graph env 1855 = Annotated.value graph env 1851 + Annotated.value graph env 1854 := by
  simpa [Instr.value] using Annotated.value_at graph env 1855 (.add 1851 1854)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1856 (env : ℕ → ℝ) :
    Annotated.value graph env 1856 = Annotated.value graph env 1495 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1856 (.mul 1495 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1857 (env : ℕ → ℝ) :
    Annotated.value graph env 1857 = Annotated.value graph env 3 * Annotated.value graph env 1856 := by
  simpa [Instr.value] using Annotated.value_at graph env 1857 (.mul 3 1856)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1858 (env : ℕ → ℝ) :
    Annotated.value graph env 1858 = Annotated.value graph env 1857 + Annotated.value graph env 639 := by
  simpa [Instr.value] using Annotated.value_at graph env 1858 (.add 1857 639)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1859 (env : ℕ → ℝ) :
    Annotated.value graph env 1859 = Annotated.value graph env 4 * Annotated.value graph env 1856 := by
  simpa [Instr.value] using Annotated.value_at graph env 1859 (.mul 4 1856)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1860 (env : ℕ → ℝ) :
    Annotated.value graph env 1860 = Annotated.value graph env 641 + Annotated.value graph env 1859 := by
  simpa [Instr.value] using Annotated.value_at graph env 1860 (.add 641 1859)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1861 (env : ℕ → ℝ) :
    Annotated.value graph env 1861 = Annotated.value graph env 764 + Annotated.value graph env 1858 := by
  simpa [Instr.value] using Annotated.value_at graph env 1861 (.add 764 1858)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1862 (env : ℕ → ℝ) :
    Annotated.value graph env 1862 = Annotated.value graph env 765 + Annotated.value graph env 1860 := by
  simpa [Instr.value] using Annotated.value_at graph env 1862 (.add 765 1860)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1863 (env : ℕ → ℝ) :
    Annotated.value graph env 1863 = Annotated.value graph env 1498 * Annotated.value graph env 782 := by
  simpa [Instr.value] using Annotated.value_at graph env 1863 (.mul 1498 782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1864 (env : ℕ → ℝ) :
    Annotated.value graph env 1864 = Annotated.value graph env 45 * Annotated.value graph env 1863 := by
  simpa [Instr.value] using Annotated.value_at graph env 1864 (.mul 45 1863)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1865 (env : ℕ → ℝ) :
    Annotated.value graph env 1865 = Annotated.value graph env 1864 + Annotated.value graph env 649 := by
  simpa [Instr.value] using Annotated.value_at graph env 1865 (.add 1864 649)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1866 (env : ℕ → ℝ) :
    Annotated.value graph env 1866 = Annotated.value graph env 48 * Annotated.value graph env 1863 := by
  simpa [Instr.value] using Annotated.value_at graph env 1866 (.mul 48 1863)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1867 (env : ℕ → ℝ) :
    Annotated.value graph env 1867 = Annotated.value graph env 651 + Annotated.value graph env 1866 := by
  simpa [Instr.value] using Annotated.value_at graph env 1867 (.add 651 1866)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1868 (env : ℕ → ℝ) :
    Annotated.value graph env 1868 = Annotated.value graph env 1861 + Annotated.value graph env 1865 := by
  simpa [Instr.value] using Annotated.value_at graph env 1868 (.add 1861 1865)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1869 (env : ℕ → ℝ) :
    Annotated.value graph env 1869 = Annotated.value graph env 1862 + Annotated.value graph env 1867 := by
  simpa [Instr.value] using Annotated.value_at graph env 1869 (.add 1862 1867)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1870 (env : ℕ → ℝ) :
    Annotated.value graph env 1870 = Annotated.value graph env 1508 * Annotated.value graph env 987 := by
  simpa [Instr.value] using Annotated.value_at graph env 1870 (.mul 1508 987)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1871 (env : ℕ → ℝ) :
    Annotated.value graph env 1871 = Annotated.value graph env 66 * Annotated.value graph env 1870 := by
  simpa [Instr.value] using Annotated.value_at graph env 1871 (.mul 66 1870)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1872 (env : ℕ → ℝ) :
    Annotated.value graph env 1872 = Annotated.value graph env 1871 + Annotated.value graph env 991 := by
  simpa [Instr.value] using Annotated.value_at graph env 1872 (.add 1871 991)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1873 (env : ℕ → ℝ) :
    Annotated.value graph env 1873 = Annotated.value graph env 69 * Annotated.value graph env 1870 := by
  simpa [Instr.value] using Annotated.value_at graph env 1873 (.mul 69 1870)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1874 (env : ℕ → ℝ) :
    Annotated.value graph env 1874 = Annotated.value graph env 993 + Annotated.value graph env 1873 := by
  simpa [Instr.value] using Annotated.value_at graph env 1874 (.add 993 1873)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1875 (env : ℕ → ℝ) :
    Annotated.value graph env 1875 = Annotated.value graph env 1868 + Annotated.value graph env 1872 := by
  simpa [Instr.value] using Annotated.value_at graph env 1875 (.add 1868 1872)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1876 (env : ℕ → ℝ) :
    Annotated.value graph env 1876 = Annotated.value graph env 1869 + Annotated.value graph env 1874 := by
  simpa [Instr.value] using Annotated.value_at graph env 1876 (.add 1869 1874)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1877 (env : ℕ → ℝ) :
    Annotated.value graph env 1877 = Annotated.value graph env 1519 * Annotated.value graph env 998 := by
  simpa [Instr.value] using Annotated.value_at graph env 1877 (.mul 1519 998)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1878 (env : ℕ → ℝ) :
    Annotated.value graph env 1878 = Annotated.value graph env 94 * Annotated.value graph env 1877 := by
  simpa [Instr.value] using Annotated.value_at graph env 1878 (.mul 94 1877)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1879 (env : ℕ → ℝ) :
    Annotated.value graph env 1879 = Annotated.value graph env 1878 + Annotated.value graph env 1002 := by
  simpa [Instr.value] using Annotated.value_at graph env 1879 (.add 1878 1002)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1880 (env : ℕ → ℝ) :
    Annotated.value graph env 1880 = Annotated.value graph env 97 * Annotated.value graph env 1877 := by
  simpa [Instr.value] using Annotated.value_at graph env 1880 (.mul 97 1877)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1881 (env : ℕ → ℝ) :
    Annotated.value graph env 1881 = Annotated.value graph env 1004 + Annotated.value graph env 1880 := by
  simpa [Instr.value] using Annotated.value_at graph env 1881 (.add 1004 1880)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1882 (env : ℕ → ℝ) :
    Annotated.value graph env 1882 = Annotated.value graph env 1875 + Annotated.value graph env 1879 := by
  simpa [Instr.value] using Annotated.value_at graph env 1882 (.add 1875 1879)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1883 (env : ℕ → ℝ) :
    Annotated.value graph env 1883 = Annotated.value graph env 1876 + Annotated.value graph env 1881 := by
  simpa [Instr.value] using Annotated.value_at graph env 1883 (.add 1876 1881)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1884 (env : ℕ → ℝ) :
    Annotated.value graph env 1884 = Annotated.value graph env 1532 * Annotated.value graph env 1009 := by
  simpa [Instr.value] using Annotated.value_at graph env 1884 (.mul 1532 1009)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1885 (env : ℕ → ℝ) :
    Annotated.value graph env 1885 = Annotated.value graph env 129 * Annotated.value graph env 1884 := by
  simpa [Instr.value] using Annotated.value_at graph env 1885 (.mul 129 1884)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1886 (env : ℕ → ℝ) :
    Annotated.value graph env 1886 = Annotated.value graph env 1885 + Annotated.value graph env 1013 := by
  simpa [Instr.value] using Annotated.value_at graph env 1886 (.add 1885 1013)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1887 (env : ℕ → ℝ) :
    Annotated.value graph env 1887 = Annotated.value graph env 132 * Annotated.value graph env 1884 := by
  simpa [Instr.value] using Annotated.value_at graph env 1887 (.mul 132 1884)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1888 (env : ℕ → ℝ) :
    Annotated.value graph env 1888 = Annotated.value graph env 1015 + Annotated.value graph env 1887 := by
  simpa [Instr.value] using Annotated.value_at graph env 1888 (.add 1015 1887)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1889 (env : ℕ → ℝ) :
    Annotated.value graph env 1889 = Annotated.value graph env 1882 + Annotated.value graph env 1886 := by
  simpa [Instr.value] using Annotated.value_at graph env 1889 (.add 1882 1886)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1890 (env : ℕ → ℝ) :
    Annotated.value graph env 1890 = Annotated.value graph env 1883 + Annotated.value graph env 1888 := by
  simpa [Instr.value] using Annotated.value_at graph env 1890 (.add 1883 1888)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1891 (env : ℕ → ℝ) :
    Annotated.value graph env 1891 = Annotated.value graph env 1545 * Annotated.value graph env 1020 := by
  simpa [Instr.value] using Annotated.value_at graph env 1891 (.mul 1545 1020)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1892 (env : ℕ → ℝ) :
    Annotated.value graph env 1892 = Annotated.value graph env 171 * Annotated.value graph env 1891 := by
  simpa [Instr.value] using Annotated.value_at graph env 1892 (.mul 171 1891)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1893 (env : ℕ → ℝ) :
    Annotated.value graph env 1893 = Annotated.value graph env 1892 + Annotated.value graph env 1024 := by
  simpa [Instr.value] using Annotated.value_at graph env 1893 (.add 1892 1024)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1894 (env : ℕ → ℝ) :
    Annotated.value graph env 1894 = Annotated.value graph env 174 * Annotated.value graph env 1891 := by
  simpa [Instr.value] using Annotated.value_at graph env 1894 (.mul 174 1891)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1895 (env : ℕ → ℝ) :
    Annotated.value graph env 1895 = Annotated.value graph env 1026 + Annotated.value graph env 1894 := by
  simpa [Instr.value] using Annotated.value_at graph env 1895 (.add 1026 1894)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1896 (env : ℕ → ℝ) :
    Annotated.value graph env 1896 = Annotated.value graph env 1889 + Annotated.value graph env 1893 := by
  simpa [Instr.value] using Annotated.value_at graph env 1896 (.add 1889 1893)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1897 (env : ℕ → ℝ) :
    Annotated.value graph env 1897 = Annotated.value graph env 1890 + Annotated.value graph env 1895 := by
  simpa [Instr.value] using Annotated.value_at graph env 1897 (.add 1890 1895)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1898 (env : ℕ → ℝ) :
    Annotated.value graph env 1898 = Annotated.value graph env 1558 * Annotated.value graph env 1031 := by
  simpa [Instr.value] using Annotated.value_at graph env 1898 (.mul 1558 1031)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1899 (env : ℕ → ℝ) :
    Annotated.value graph env 1899 = Annotated.value graph env 220 * Annotated.value graph env 1898 := by
  simpa [Instr.value] using Annotated.value_at graph env 1899 (.mul 220 1898)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1900 (env : ℕ → ℝ) :
    Annotated.value graph env 1900 = Annotated.value graph env 1899 + Annotated.value graph env 1035 := by
  simpa [Instr.value] using Annotated.value_at graph env 1900 (.add 1899 1035)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1901 (env : ℕ → ℝ) :
    Annotated.value graph env 1901 = Annotated.value graph env 223 * Annotated.value graph env 1898 := by
  simpa [Instr.value] using Annotated.value_at graph env 1901 (.mul 223 1898)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1902 (env : ℕ → ℝ) :
    Annotated.value graph env 1902 = Annotated.value graph env 1037 + Annotated.value graph env 1901 := by
  simpa [Instr.value] using Annotated.value_at graph env 1902 (.add 1037 1901)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1903 (env : ℕ → ℝ) :
    Annotated.value graph env 1903 = Annotated.value graph env 1896 + Annotated.value graph env 1900 := by
  simpa [Instr.value] using Annotated.value_at graph env 1903 (.add 1896 1900)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1904 (env : ℕ → ℝ) :
    Annotated.value graph env 1904 = Annotated.value graph env 1897 + Annotated.value graph env 1902 := by
  simpa [Instr.value] using Annotated.value_at graph env 1904 (.add 1897 1902)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1905 (env : ℕ → ℝ) :
    Annotated.value graph env 1905 = Annotated.value graph env 1571 * Annotated.value graph env 1042 := by
  simpa [Instr.value] using Annotated.value_at graph env 1905 (.mul 1571 1042)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1906 (env : ℕ → ℝ) :
    Annotated.value graph env 1906 = Annotated.value graph env 276 * Annotated.value graph env 1905 := by
  simpa [Instr.value] using Annotated.value_at graph env 1906 (.mul 276 1905)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1907 (env : ℕ → ℝ) :
    Annotated.value graph env 1907 = Annotated.value graph env 1906 + Annotated.value graph env 1046 := by
  simpa [Instr.value] using Annotated.value_at graph env 1907 (.add 1906 1046)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1908 (env : ℕ → ℝ) :
    Annotated.value graph env 1908 = Annotated.value graph env 279 * Annotated.value graph env 1905 := by
  simpa [Instr.value] using Annotated.value_at graph env 1908 (.mul 279 1905)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1909 (env : ℕ → ℝ) :
    Annotated.value graph env 1909 = Annotated.value graph env 1048 + Annotated.value graph env 1908 := by
  simpa [Instr.value] using Annotated.value_at graph env 1909 (.add 1048 1908)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1910 (env : ℕ → ℝ) :
    Annotated.value graph env 1910 = Annotated.value graph env 1903 + Annotated.value graph env 1907 := by
  simpa [Instr.value] using Annotated.value_at graph env 1910 (.add 1903 1907)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1911 (env : ℕ → ℝ) :
    Annotated.value graph env 1911 = Annotated.value graph env 1904 + Annotated.value graph env 1909 := by
  simpa [Instr.value] using Annotated.value_at graph env 1911 (.add 1904 1909)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1912 (env : ℕ → ℝ) :
    Annotated.value graph env 1912 = Annotated.value graph env 1584 * Annotated.value graph env 1053 := by
  simpa [Instr.value] using Annotated.value_at graph env 1912 (.mul 1584 1053)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1913 (env : ℕ → ℝ) :
    Annotated.value graph env 1913 = Annotated.value graph env 339 * Annotated.value graph env 1912 := by
  simpa [Instr.value] using Annotated.value_at graph env 1913 (.mul 339 1912)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1914 (env : ℕ → ℝ) :
    Annotated.value graph env 1914 = Annotated.value graph env 1913 + Annotated.value graph env 1057 := by
  simpa [Instr.value] using Annotated.value_at graph env 1914 (.add 1913 1057)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1915 (env : ℕ → ℝ) :
    Annotated.value graph env 1915 = Annotated.value graph env 342 * Annotated.value graph env 1912 := by
  simpa [Instr.value] using Annotated.value_at graph env 1915 (.mul 342 1912)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1916 (env : ℕ → ℝ) :
    Annotated.value graph env 1916 = Annotated.value graph env 1059 + Annotated.value graph env 1915 := by
  simpa [Instr.value] using Annotated.value_at graph env 1916 (.add 1059 1915)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1917 (env : ℕ → ℝ) :
    Annotated.value graph env 1917 = Annotated.value graph env 1910 + Annotated.value graph env 1914 := by
  simpa [Instr.value] using Annotated.value_at graph env 1917 (.add 1910 1914)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1918 (env : ℕ → ℝ) :
    Annotated.value graph env 1918 = Annotated.value graph env 1911 + Annotated.value graph env 1916 := by
  simpa [Instr.value] using Annotated.value_at graph env 1918 (.add 1911 1916)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1919 (env : ℕ → ℝ) :
    Annotated.value graph env 1919 = Annotated.value graph env 1597 * Annotated.value graph env 1064 := by
  simpa [Instr.value] using Annotated.value_at graph env 1919 (.mul 1597 1064)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1920 (env : ℕ → ℝ) :
    Annotated.value graph env 1920 = Annotated.value graph env 409 * Annotated.value graph env 1919 := by
  simpa [Instr.value] using Annotated.value_at graph env 1920 (.mul 409 1919)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1921 (env : ℕ → ℝ) :
    Annotated.value graph env 1921 = Annotated.value graph env 1920 + Annotated.value graph env 1068 := by
  simpa [Instr.value] using Annotated.value_at graph env 1921 (.add 1920 1068)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1922 (env : ℕ → ℝ) :
    Annotated.value graph env 1922 = Annotated.value graph env 412 * Annotated.value graph env 1919 := by
  simpa [Instr.value] using Annotated.value_at graph env 1922 (.mul 412 1919)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1923 (env : ℕ → ℝ) :
    Annotated.value graph env 1923 = Annotated.value graph env 1070 + Annotated.value graph env 1922 := by
  simpa [Instr.value] using Annotated.value_at graph env 1923 (.add 1070 1922)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1924 (env : ℕ → ℝ) :
    Annotated.value graph env 1924 = Annotated.value graph env 1917 + Annotated.value graph env 1921 := by
  simpa [Instr.value] using Annotated.value_at graph env 1924 (.add 1917 1921)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1925 (env : ℕ → ℝ) :
    Annotated.value graph env 1925 = Annotated.value graph env 1918 + Annotated.value graph env 1923 := by
  simpa [Instr.value] using Annotated.value_at graph env 1925 (.add 1918 1923)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1926 (env : ℕ → ℝ) :
    Annotated.value graph env 1926 = Annotated.value graph env 1610 * Annotated.value graph env 1075 := by
  simpa [Instr.value] using Annotated.value_at graph env 1926 (.mul 1610 1075)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1927 (env : ℕ → ℝ) :
    Annotated.value graph env 1927 = Annotated.value graph env 486 * Annotated.value graph env 1926 := by
  simpa [Instr.value] using Annotated.value_at graph env 1927 (.mul 486 1926)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1928 (env : ℕ → ℝ) :
    Annotated.value graph env 1928 = Annotated.value graph env 1927 + Annotated.value graph env 1079 := by
  simpa [Instr.value] using Annotated.value_at graph env 1928 (.add 1927 1079)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1929 (env : ℕ → ℝ) :
    Annotated.value graph env 1929 = Annotated.value graph env 489 * Annotated.value graph env 1926 := by
  simpa [Instr.value] using Annotated.value_at graph env 1929 (.mul 489 1926)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1930 (env : ℕ → ℝ) :
    Annotated.value graph env 1930 = Annotated.value graph env 1081 + Annotated.value graph env 1929 := by
  simpa [Instr.value] using Annotated.value_at graph env 1930 (.add 1081 1929)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1931 (env : ℕ → ℝ) :
    Annotated.value graph env 1931 = Annotated.value graph env 1924 + Annotated.value graph env 1928 := by
  simpa [Instr.value] using Annotated.value_at graph env 1931 (.add 1924 1928)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1932 (env : ℕ → ℝ) :
    Annotated.value graph env 1932 = Annotated.value graph env 1925 + Annotated.value graph env 1930 := by
  simpa [Instr.value] using Annotated.value_at graph env 1932 (.add 1925 1930)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1933 (env : ℕ → ℝ) :
    Annotated.value graph env 1933 = env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 1933 (.input 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1934 (env : ℕ → ℝ) :
    Annotated.value graph env 1934 = Annotated.value graph env 1931 + Annotated.value graph env 1933 := by
  simpa [Instr.value] using Annotated.value_at graph env 1934 (.add 1931 1933)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1935 (env : ℕ → ℝ) :
    Annotated.value graph env 1935 = env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1935 (.input 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1936 (env : ℕ → ℝ) :
    Annotated.value graph env 1936 = Annotated.value graph env 1932 + Annotated.value graph env 1935 := by
  simpa [Instr.value] using Annotated.value_at graph env 1936 (.add 1932 1935)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1937 (env : ℕ → ℝ) :
    Annotated.value graph env 1937 = Annotated.value graph env 1502 * Annotated.value graph env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 1937 (.mul 1502 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1938 (env : ℕ → ℝ) :
    Annotated.value graph env 1938 = Annotated.value graph env 52 * Annotated.value graph env 1937 := by
  simpa [Instr.value] using Annotated.value_at graph env 1938 (.mul 52 1937)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1939 (env : ℕ → ℝ) :
    Annotated.value graph env 1939 = Annotated.value graph env 1938 + Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 1939 (.add 1938 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1940 (env : ℕ → ℝ) :
    Annotated.value graph env 1940 = Annotated.value graph env 55 * Annotated.value graph env 1937 := by
  simpa [Instr.value] using Annotated.value_at graph env 1940 (.mul 55 1937)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1941 (env : ℕ → ℝ) :
    Annotated.value graph env 1941 = Annotated.value graph env 777 + Annotated.value graph env 1940 := by
  simpa [Instr.value] using Annotated.value_at graph env 1941 (.add 777 1940)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1942 (env : ℕ → ℝ) :
    Annotated.value graph env 1942 = Annotated.value graph env 1100 + Annotated.value graph env 1939 := by
  simpa [Instr.value] using Annotated.value_at graph env 1942 (.add 1100 1939)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1943 (env : ℕ → ℝ) :
    Annotated.value graph env 1943 = Annotated.value graph env 1101 + Annotated.value graph env 1941 := by
  simpa [Instr.value] using Annotated.value_at graph env 1943 (.add 1101 1941)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1944 (env : ℕ → ℝ) :
    Annotated.value graph env 1944 = Annotated.value graph env 1512 * Annotated.value graph env 782 := by
  simpa [Instr.value] using Annotated.value_at graph env 1944 (.mul 1512 782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1945 (env : ℕ → ℝ) :
    Annotated.value graph env 1945 = Annotated.value graph env 73 * Annotated.value graph env 1944 := by
  simpa [Instr.value] using Annotated.value_at graph env 1945 (.mul 73 1944)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1946 (env : ℕ → ℝ) :
    Annotated.value graph env 1946 = Annotated.value graph env 1945 + Annotated.value graph env 786 := by
  simpa [Instr.value] using Annotated.value_at graph env 1946 (.add 1945 786)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1947 (env : ℕ → ℝ) :
    Annotated.value graph env 1947 = Annotated.value graph env 76 * Annotated.value graph env 1944 := by
  simpa [Instr.value] using Annotated.value_at graph env 1947 (.mul 76 1944)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1948 (env : ℕ → ℝ) :
    Annotated.value graph env 1948 = Annotated.value graph env 788 + Annotated.value graph env 1947 := by
  simpa [Instr.value] using Annotated.value_at graph env 1948 (.add 788 1947)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1949 (env : ℕ → ℝ) :
    Annotated.value graph env 1949 = Annotated.value graph env 1942 + Annotated.value graph env 1946 := by
  simpa [Instr.value] using Annotated.value_at graph env 1949 (.add 1942 1946)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1950 (env : ℕ → ℝ) :
    Annotated.value graph env 1950 = Annotated.value graph env 1943 + Annotated.value graph env 1948 := by
  simpa [Instr.value] using Annotated.value_at graph env 1950 (.add 1943 1948)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1951 (env : ℕ → ℝ) :
    Annotated.value graph env 1951 = Annotated.value graph env 1524 * Annotated.value graph env 793 := by
  simpa [Instr.value] using Annotated.value_at graph env 1951 (.mul 1524 793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1952 (env : ℕ → ℝ) :
    Annotated.value graph env 1952 = Annotated.value graph env 101 * Annotated.value graph env 1951 := by
  simpa [Instr.value] using Annotated.value_at graph env 1952 (.mul 101 1951)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1953 (env : ℕ → ℝ) :
    Annotated.value graph env 1953 = Annotated.value graph env 1952 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 1953 (.add 1952 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1954 (env : ℕ → ℝ) :
    Annotated.value graph env 1954 = Annotated.value graph env 104 * Annotated.value graph env 1951 := by
  simpa [Instr.value] using Annotated.value_at graph env 1954 (.mul 104 1951)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1955 (env : ℕ → ℝ) :
    Annotated.value graph env 1955 = Annotated.value graph env 799 + Annotated.value graph env 1954 := by
  simpa [Instr.value] using Annotated.value_at graph env 1955 (.add 799 1954)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1956 (env : ℕ → ℝ) :
    Annotated.value graph env 1956 = Annotated.value graph env 1949 + Annotated.value graph env 1953 := by
  simpa [Instr.value] using Annotated.value_at graph env 1956 (.add 1949 1953)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1957 (env : ℕ → ℝ) :
    Annotated.value graph env 1957 = Annotated.value graph env 1950 + Annotated.value graph env 1955 := by
  simpa [Instr.value] using Annotated.value_at graph env 1957 (.add 1950 1955)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1958 (env : ℕ → ℝ) :
    Annotated.value graph env 1958 = Annotated.value graph env 1537 * Annotated.value graph env 804 := by
  simpa [Instr.value] using Annotated.value_at graph env 1958 (.mul 1537 804)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1959 (env : ℕ → ℝ) :
    Annotated.value graph env 1959 = Annotated.value graph env 136 * Annotated.value graph env 1958 := by
  simpa [Instr.value] using Annotated.value_at graph env 1959 (.mul 136 1958)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1960 (env : ℕ → ℝ) :
    Annotated.value graph env 1960 = Annotated.value graph env 1959 + Annotated.value graph env 808 := by
  simpa [Instr.value] using Annotated.value_at graph env 1960 (.add 1959 808)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1961 (env : ℕ → ℝ) :
    Annotated.value graph env 1961 = Annotated.value graph env 139 * Annotated.value graph env 1958 := by
  simpa [Instr.value] using Annotated.value_at graph env 1961 (.mul 139 1958)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1962 (env : ℕ → ℝ) :
    Annotated.value graph env 1962 = Annotated.value graph env 810 + Annotated.value graph env 1961 := by
  simpa [Instr.value] using Annotated.value_at graph env 1962 (.add 810 1961)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1963 (env : ℕ → ℝ) :
    Annotated.value graph env 1963 = Annotated.value graph env 1956 + Annotated.value graph env 1960 := by
  simpa [Instr.value] using Annotated.value_at graph env 1963 (.add 1956 1960)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1964 (env : ℕ → ℝ) :
    Annotated.value graph env 1964 = Annotated.value graph env 1957 + Annotated.value graph env 1962 := by
  simpa [Instr.value] using Annotated.value_at graph env 1964 (.add 1957 1962)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1965 (env : ℕ → ℝ) :
    Annotated.value graph env 1965 = Annotated.value graph env 1550 * Annotated.value graph env 815 := by
  simpa [Instr.value] using Annotated.value_at graph env 1965 (.mul 1550 815)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1966 (env : ℕ → ℝ) :
    Annotated.value graph env 1966 = Annotated.value graph env 178 * Annotated.value graph env 1965 := by
  simpa [Instr.value] using Annotated.value_at graph env 1966 (.mul 178 1965)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1967 (env : ℕ → ℝ) :
    Annotated.value graph env 1967 = Annotated.value graph env 1966 + Annotated.value graph env 819 := by
  simpa [Instr.value] using Annotated.value_at graph env 1967 (.add 1966 819)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1968 (env : ℕ → ℝ) :
    Annotated.value graph env 1968 = Annotated.value graph env 181 * Annotated.value graph env 1965 := by
  simpa [Instr.value] using Annotated.value_at graph env 1968 (.mul 181 1965)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1969 (env : ℕ → ℝ) :
    Annotated.value graph env 1969 = Annotated.value graph env 821 + Annotated.value graph env 1968 := by
  simpa [Instr.value] using Annotated.value_at graph env 1969 (.add 821 1968)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1970 (env : ℕ → ℝ) :
    Annotated.value graph env 1970 = Annotated.value graph env 1963 + Annotated.value graph env 1967 := by
  simpa [Instr.value] using Annotated.value_at graph env 1970 (.add 1963 1967)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1971 (env : ℕ → ℝ) :
    Annotated.value graph env 1971 = Annotated.value graph env 1964 + Annotated.value graph env 1969 := by
  simpa [Instr.value] using Annotated.value_at graph env 1971 (.add 1964 1969)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1972 (env : ℕ → ℝ) :
    Annotated.value graph env 1972 = Annotated.value graph env 1563 * Annotated.value graph env 826 := by
  simpa [Instr.value] using Annotated.value_at graph env 1972 (.mul 1563 826)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1973 (env : ℕ → ℝ) :
    Annotated.value graph env 1973 = Annotated.value graph env 227 * Annotated.value graph env 1972 := by
  simpa [Instr.value] using Annotated.value_at graph env 1973 (.mul 227 1972)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1974 (env : ℕ → ℝ) :
    Annotated.value graph env 1974 = Annotated.value graph env 1973 + Annotated.value graph env 830 := by
  simpa [Instr.value] using Annotated.value_at graph env 1974 (.add 1973 830)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1975 (env : ℕ → ℝ) :
    Annotated.value graph env 1975 = Annotated.value graph env 230 * Annotated.value graph env 1972 := by
  simpa [Instr.value] using Annotated.value_at graph env 1975 (.mul 230 1972)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1976 (env : ℕ → ℝ) :
    Annotated.value graph env 1976 = Annotated.value graph env 832 + Annotated.value graph env 1975 := by
  simpa [Instr.value] using Annotated.value_at graph env 1976 (.add 832 1975)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1977 (env : ℕ → ℝ) :
    Annotated.value graph env 1977 = Annotated.value graph env 1970 + Annotated.value graph env 1974 := by
  simpa [Instr.value] using Annotated.value_at graph env 1977 (.add 1970 1974)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1978 (env : ℕ → ℝ) :
    Annotated.value graph env 1978 = Annotated.value graph env 1971 + Annotated.value graph env 1976 := by
  simpa [Instr.value] using Annotated.value_at graph env 1978 (.add 1971 1976)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1979 (env : ℕ → ℝ) :
    Annotated.value graph env 1979 = Annotated.value graph env 1576 * Annotated.value graph env 837 := by
  simpa [Instr.value] using Annotated.value_at graph env 1979 (.mul 1576 837)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1980 (env : ℕ → ℝ) :
    Annotated.value graph env 1980 = Annotated.value graph env 283 * Annotated.value graph env 1979 := by
  simpa [Instr.value] using Annotated.value_at graph env 1980 (.mul 283 1979)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1981 (env : ℕ → ℝ) :
    Annotated.value graph env 1981 = Annotated.value graph env 1980 + Annotated.value graph env 841 := by
  simpa [Instr.value] using Annotated.value_at graph env 1981 (.add 1980 841)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1982 (env : ℕ → ℝ) :
    Annotated.value graph env 1982 = Annotated.value graph env 286 * Annotated.value graph env 1979 := by
  simpa [Instr.value] using Annotated.value_at graph env 1982 (.mul 286 1979)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1983 (env : ℕ → ℝ) :
    Annotated.value graph env 1983 = Annotated.value graph env 843 + Annotated.value graph env 1982 := by
  simpa [Instr.value] using Annotated.value_at graph env 1983 (.add 843 1982)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1984 (env : ℕ → ℝ) :
    Annotated.value graph env 1984 = Annotated.value graph env 1977 + Annotated.value graph env 1981 := by
  simpa [Instr.value] using Annotated.value_at graph env 1984 (.add 1977 1981)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1985 (env : ℕ → ℝ) :
    Annotated.value graph env 1985 = Annotated.value graph env 1978 + Annotated.value graph env 1983 := by
  simpa [Instr.value] using Annotated.value_at graph env 1985 (.add 1978 1983)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1986 (env : ℕ → ℝ) :
    Annotated.value graph env 1986 = Annotated.value graph env 1589 * Annotated.value graph env 848 := by
  simpa [Instr.value] using Annotated.value_at graph env 1986 (.mul 1589 848)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1987 (env : ℕ → ℝ) :
    Annotated.value graph env 1987 = Annotated.value graph env 346 * Annotated.value graph env 1986 := by
  simpa [Instr.value] using Annotated.value_at graph env 1987 (.mul 346 1986)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1988 (env : ℕ → ℝ) :
    Annotated.value graph env 1988 = Annotated.value graph env 1987 + Annotated.value graph env 852 := by
  simpa [Instr.value] using Annotated.value_at graph env 1988 (.add 1987 852)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1989 (env : ℕ → ℝ) :
    Annotated.value graph env 1989 = Annotated.value graph env 349 * Annotated.value graph env 1986 := by
  simpa [Instr.value] using Annotated.value_at graph env 1989 (.mul 349 1986)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1990 (env : ℕ → ℝ) :
    Annotated.value graph env 1990 = Annotated.value graph env 854 + Annotated.value graph env 1989 := by
  simpa [Instr.value] using Annotated.value_at graph env 1990 (.add 854 1989)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1991 (env : ℕ → ℝ) :
    Annotated.value graph env 1991 = Annotated.value graph env 1984 + Annotated.value graph env 1988 := by
  simpa [Instr.value] using Annotated.value_at graph env 1991 (.add 1984 1988)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1992 (env : ℕ → ℝ) :
    Annotated.value graph env 1992 = Annotated.value graph env 1985 + Annotated.value graph env 1990 := by
  simpa [Instr.value] using Annotated.value_at graph env 1992 (.add 1985 1990)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1993 (env : ℕ → ℝ) :
    Annotated.value graph env 1993 = Annotated.value graph env 1602 * Annotated.value graph env 859 := by
  simpa [Instr.value] using Annotated.value_at graph env 1993 (.mul 1602 859)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1994 (env : ℕ → ℝ) :
    Annotated.value graph env 1994 = Annotated.value graph env 416 * Annotated.value graph env 1993 := by
  simpa [Instr.value] using Annotated.value_at graph env 1994 (.mul 416 1993)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1995 (env : ℕ → ℝ) :
    Annotated.value graph env 1995 = Annotated.value graph env 1994 + Annotated.value graph env 863 := by
  simpa [Instr.value] using Annotated.value_at graph env 1995 (.add 1994 863)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1996 (env : ℕ → ℝ) :
    Annotated.value graph env 1996 = Annotated.value graph env 419 * Annotated.value graph env 1993 := by
  simpa [Instr.value] using Annotated.value_at graph env 1996 (.mul 419 1993)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1997 (env : ℕ → ℝ) :
    Annotated.value graph env 1997 = Annotated.value graph env 865 + Annotated.value graph env 1996 := by
  simpa [Instr.value] using Annotated.value_at graph env 1997 (.add 865 1996)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1998 (env : ℕ → ℝ) :
    Annotated.value graph env 1998 = Annotated.value graph env 1991 + Annotated.value graph env 1995 := by
  simpa [Instr.value] using Annotated.value_at graph env 1998 (.add 1991 1995)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1999 (env : ℕ → ℝ) :
    Annotated.value graph env 1999 = Annotated.value graph env 1992 + Annotated.value graph env 1997 := by
  simpa [Instr.value] using Annotated.value_at graph env 1999 (.add 1992 1997)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2000 (env : ℕ → ℝ) :
    Annotated.value graph env 2000 = Annotated.value graph env 1615 * Annotated.value graph env 870 := by
  simpa [Instr.value] using Annotated.value_at graph env 2000 (.mul 1615 870)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2001 (env : ℕ → ℝ) :
    Annotated.value graph env 2001 = Annotated.value graph env 493 * Annotated.value graph env 2000 := by
  simpa [Instr.value] using Annotated.value_at graph env 2001 (.mul 493 2000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2002 (env : ℕ → ℝ) :
    Annotated.value graph env 2002 = Annotated.value graph env 2001 + Annotated.value graph env 874 := by
  simpa [Instr.value] using Annotated.value_at graph env 2002 (.add 2001 874)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2003 (env : ℕ → ℝ) :
    Annotated.value graph env 2003 = Annotated.value graph env 496 * Annotated.value graph env 2000 := by
  simpa [Instr.value] using Annotated.value_at graph env 2003 (.mul 496 2000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2004 (env : ℕ → ℝ) :
    Annotated.value graph env 2004 = Annotated.value graph env 876 + Annotated.value graph env 2003 := by
  simpa [Instr.value] using Annotated.value_at graph env 2004 (.add 876 2003)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2005 (env : ℕ → ℝ) :
    Annotated.value graph env 2005 = Annotated.value graph env 1998 + Annotated.value graph env 2002 := by
  simpa [Instr.value] using Annotated.value_at graph env 2005 (.add 1998 2002)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2006 (env : ℕ → ℝ) :
    Annotated.value graph env 2006 = Annotated.value graph env 1999 + Annotated.value graph env 2004 := by
  simpa [Instr.value] using Annotated.value_at graph env 2006 (.add 1999 2004)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2007 (env : ℕ → ℝ) :
    Annotated.value graph env 2007 = env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 2007 (.input 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2008 (env : ℕ → ℝ) :
    Annotated.value graph env 2008 = Annotated.value graph env 2005 + Annotated.value graph env 2007 := by
  simpa [Instr.value] using Annotated.value_at graph env 2008 (.add 2005 2007)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2009 (env : ℕ → ℝ) :
    Annotated.value graph env 2009 = env 24 := by
  simpa [Instr.value] using Annotated.value_at graph env 2009 (.input 24)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2010 (env : ℕ → ℝ) :
    Annotated.value graph env 2010 = Annotated.value graph env 2006 + Annotated.value graph env 2009 := by
  simpa [Instr.value] using Annotated.value_at graph env 2010 (.add 2006 2009)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2011 (env : ℕ → ℝ) :
    Annotated.value graph env 2011 = Annotated.value graph env 1505 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2011 (.mul 1505 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2012 (env : ℕ → ℝ) :
    Annotated.value graph env 2012 = Annotated.value graph env 59 * Annotated.value graph env 2011 := by
  simpa [Instr.value] using Annotated.value_at graph env 2012 (.mul 59 2011)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2013 (env : ℕ → ℝ) :
    Annotated.value graph env 2013 = Annotated.value graph env 2012 + Annotated.value graph env 659 := by
  simpa [Instr.value] using Annotated.value_at graph env 2013 (.add 2012 659)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2014 (env : ℕ → ℝ) :
    Annotated.value graph env 2014 = Annotated.value graph env 62 * Annotated.value graph env 2011 := by
  simpa [Instr.value] using Annotated.value_at graph env 2014 (.mul 62 2011)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2015 (env : ℕ → ℝ) :
    Annotated.value graph env 2015 = Annotated.value graph env 661 + Annotated.value graph env 2014 := by
  simpa [Instr.value] using Annotated.value_at graph env 2015 (.add 661 2014)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2016 (env : ℕ → ℝ) :
    Annotated.value graph env 2016 = Annotated.value graph env 1180 + Annotated.value graph env 2013 := by
  simpa [Instr.value] using Annotated.value_at graph env 2016 (.add 1180 2013)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2017 (env : ℕ → ℝ) :
    Annotated.value graph env 2017 = Annotated.value graph env 1181 + Annotated.value graph env 2015 := by
  simpa [Instr.value] using Annotated.value_at graph env 2017 (.add 1181 2015)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2018 (env : ℕ → ℝ) :
    Annotated.value graph env 2018 = Annotated.value graph env 1516 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2018 (.mul 1516 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2019 (env : ℕ → ℝ) :
    Annotated.value graph env 2019 = Annotated.value graph env 80 * Annotated.value graph env 2018 := by
  simpa [Instr.value] using Annotated.value_at graph env 2019 (.mul 80 2018)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2020 (env : ℕ → ℝ) :
    Annotated.value graph env 2020 = Annotated.value graph env 2019 + Annotated.value graph env 669 := by
  simpa [Instr.value] using Annotated.value_at graph env 2020 (.add 2019 669)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2021 (env : ℕ → ℝ) :
    Annotated.value graph env 2021 = Annotated.value graph env 83 * Annotated.value graph env 2018 := by
  simpa [Instr.value] using Annotated.value_at graph env 2021 (.mul 83 2018)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2022 (env : ℕ → ℝ) :
    Annotated.value graph env 2022 = Annotated.value graph env 671 + Annotated.value graph env 2021 := by
  simpa [Instr.value] using Annotated.value_at graph env 2022 (.add 671 2021)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2023 (env : ℕ → ℝ) :
    Annotated.value graph env 2023 = Annotated.value graph env 2016 + Annotated.value graph env 2020 := by
  simpa [Instr.value] using Annotated.value_at graph env 2023 (.add 2016 2020)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2024 (env : ℕ → ℝ) :
    Annotated.value graph env 2024 = Annotated.value graph env 2017 + Annotated.value graph env 2022 := by
  simpa [Instr.value] using Annotated.value_at graph env 2024 (.add 2017 2022)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2025 (env : ℕ → ℝ) :
    Annotated.value graph env 2025 = Annotated.value graph env 1529 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2025 (.mul 1529 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2026 (env : ℕ → ℝ) :
    Annotated.value graph env 2026 = Annotated.value graph env 108 * Annotated.value graph env 2025 := by
  simpa [Instr.value] using Annotated.value_at graph env 2026 (.mul 108 2025)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2027 (env : ℕ → ℝ) :
    Annotated.value graph env 2027 = Annotated.value graph env 2026 + Annotated.value graph env 679 := by
  simpa [Instr.value] using Annotated.value_at graph env 2027 (.add 2026 679)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2028 (env : ℕ → ℝ) :
    Annotated.value graph env 2028 = Annotated.value graph env 111 * Annotated.value graph env 2025 := by
  simpa [Instr.value] using Annotated.value_at graph env 2028 (.mul 111 2025)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2029 (env : ℕ → ℝ) :
    Annotated.value graph env 2029 = Annotated.value graph env 681 + Annotated.value graph env 2028 := by
  simpa [Instr.value] using Annotated.value_at graph env 2029 (.add 681 2028)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2030 (env : ℕ → ℝ) :
    Annotated.value graph env 2030 = Annotated.value graph env 2023 + Annotated.value graph env 2027 := by
  simpa [Instr.value] using Annotated.value_at graph env 2030 (.add 2023 2027)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2031 (env : ℕ → ℝ) :
    Annotated.value graph env 2031 = Annotated.value graph env 2024 + Annotated.value graph env 2029 := by
  simpa [Instr.value] using Annotated.value_at graph env 2031 (.add 2024 2029)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2032 (env : ℕ → ℝ) :
    Annotated.value graph env 2032 = Annotated.value graph env 1542 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2032 (.mul 1542 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2033 (env : ℕ → ℝ) :
    Annotated.value graph env 2033 = Annotated.value graph env 143 * Annotated.value graph env 2032 := by
  simpa [Instr.value] using Annotated.value_at graph env 2033 (.mul 143 2032)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2034 (env : ℕ → ℝ) :
    Annotated.value graph env 2034 = Annotated.value graph env 2033 + Annotated.value graph env 689 := by
  simpa [Instr.value] using Annotated.value_at graph env 2034 (.add 2033 689)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2035 (env : ℕ → ℝ) :
    Annotated.value graph env 2035 = Annotated.value graph env 146 * Annotated.value graph env 2032 := by
  simpa [Instr.value] using Annotated.value_at graph env 2035 (.mul 146 2032)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2036 (env : ℕ → ℝ) :
    Annotated.value graph env 2036 = Annotated.value graph env 691 + Annotated.value graph env 2035 := by
  simpa [Instr.value] using Annotated.value_at graph env 2036 (.add 691 2035)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2037 (env : ℕ → ℝ) :
    Annotated.value graph env 2037 = Annotated.value graph env 2030 + Annotated.value graph env 2034 := by
  simpa [Instr.value] using Annotated.value_at graph env 2037 (.add 2030 2034)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2038 (env : ℕ → ℝ) :
    Annotated.value graph env 2038 = Annotated.value graph env 2031 + Annotated.value graph env 2036 := by
  simpa [Instr.value] using Annotated.value_at graph env 2038 (.add 2031 2036)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2039 (env : ℕ → ℝ) :
    Annotated.value graph env 2039 = Annotated.value graph env 1555 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2039 (.mul 1555 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2040 (env : ℕ → ℝ) :
    Annotated.value graph env 2040 = Annotated.value graph env 185 * Annotated.value graph env 2039 := by
  simpa [Instr.value] using Annotated.value_at graph env 2040 (.mul 185 2039)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2041 (env : ℕ → ℝ) :
    Annotated.value graph env 2041 = Annotated.value graph env 2040 + Annotated.value graph env 699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2041 (.add 2040 699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2042 (env : ℕ → ℝ) :
    Annotated.value graph env 2042 = Annotated.value graph env 188 * Annotated.value graph env 2039 := by
  simpa [Instr.value] using Annotated.value_at graph env 2042 (.mul 188 2039)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2043 (env : ℕ → ℝ) :
    Annotated.value graph env 2043 = Annotated.value graph env 701 + Annotated.value graph env 2042 := by
  simpa [Instr.value] using Annotated.value_at graph env 2043 (.add 701 2042)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2044 (env : ℕ → ℝ) :
    Annotated.value graph env 2044 = Annotated.value graph env 2037 + Annotated.value graph env 2041 := by
  simpa [Instr.value] using Annotated.value_at graph env 2044 (.add 2037 2041)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2045 (env : ℕ → ℝ) :
    Annotated.value graph env 2045 = Annotated.value graph env 2038 + Annotated.value graph env 2043 := by
  simpa [Instr.value] using Annotated.value_at graph env 2045 (.add 2038 2043)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2046 (env : ℕ → ℝ) :
    Annotated.value graph env 2046 = Annotated.value graph env 1568 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2046 (.mul 1568 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2047 (env : ℕ → ℝ) :
    Annotated.value graph env 2047 = Annotated.value graph env 234 * Annotated.value graph env 2046 := by
  simpa [Instr.value] using Annotated.value_at graph env 2047 (.mul 234 2046)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2048 (env : ℕ → ℝ) :
    Annotated.value graph env 2048 = Annotated.value graph env 2047 + Annotated.value graph env 709 := by
  simpa [Instr.value] using Annotated.value_at graph env 2048 (.add 2047 709)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2049 (env : ℕ → ℝ) :
    Annotated.value graph env 2049 = Annotated.value graph env 237 * Annotated.value graph env 2046 := by
  simpa [Instr.value] using Annotated.value_at graph env 2049 (.mul 237 2046)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2050 (env : ℕ → ℝ) :
    Annotated.value graph env 2050 = Annotated.value graph env 711 + Annotated.value graph env 2049 := by
  simpa [Instr.value] using Annotated.value_at graph env 2050 (.add 711 2049)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2051 (env : ℕ → ℝ) :
    Annotated.value graph env 2051 = Annotated.value graph env 2044 + Annotated.value graph env 2048 := by
  simpa [Instr.value] using Annotated.value_at graph env 2051 (.add 2044 2048)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2052 (env : ℕ → ℝ) :
    Annotated.value graph env 2052 = Annotated.value graph env 2045 + Annotated.value graph env 2050 := by
  simpa [Instr.value] using Annotated.value_at graph env 2052 (.add 2045 2050)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2053 (env : ℕ → ℝ) :
    Annotated.value graph env 2053 = Annotated.value graph env 1581 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2053 (.mul 1581 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2054 (env : ℕ → ℝ) :
    Annotated.value graph env 2054 = Annotated.value graph env 290 * Annotated.value graph env 2053 := by
  simpa [Instr.value] using Annotated.value_at graph env 2054 (.mul 290 2053)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2055 (env : ℕ → ℝ) :
    Annotated.value graph env 2055 = Annotated.value graph env 2054 + Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 2055 (.add 2054 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2056 (env : ℕ → ℝ) :
    Annotated.value graph env 2056 = Annotated.value graph env 293 * Annotated.value graph env 2053 := by
  simpa [Instr.value] using Annotated.value_at graph env 2056 (.mul 293 2053)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2057 (env : ℕ → ℝ) :
    Annotated.value graph env 2057 = Annotated.value graph env 721 + Annotated.value graph env 2056 := by
  simpa [Instr.value] using Annotated.value_at graph env 2057 (.add 721 2056)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2058 (env : ℕ → ℝ) :
    Annotated.value graph env 2058 = Annotated.value graph env 2051 + Annotated.value graph env 2055 := by
  simpa [Instr.value] using Annotated.value_at graph env 2058 (.add 2051 2055)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2059 (env : ℕ → ℝ) :
    Annotated.value graph env 2059 = Annotated.value graph env 2052 + Annotated.value graph env 2057 := by
  simpa [Instr.value] using Annotated.value_at graph env 2059 (.add 2052 2057)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2060 (env : ℕ → ℝ) :
    Annotated.value graph env 2060 = Annotated.value graph env 1594 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2060 (.mul 1594 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2061 (env : ℕ → ℝ) :
    Annotated.value graph env 2061 = Annotated.value graph env 353 * Annotated.value graph env 2060 := by
  simpa [Instr.value] using Annotated.value_at graph env 2061 (.mul 353 2060)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2062 (env : ℕ → ℝ) :
    Annotated.value graph env 2062 = Annotated.value graph env 2061 + Annotated.value graph env 729 := by
  simpa [Instr.value] using Annotated.value_at graph env 2062 (.add 2061 729)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2063 (env : ℕ → ℝ) :
    Annotated.value graph env 2063 = Annotated.value graph env 356 * Annotated.value graph env 2060 := by
  simpa [Instr.value] using Annotated.value_at graph env 2063 (.mul 356 2060)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2064 (env : ℕ → ℝ) :
    Annotated.value graph env 2064 = Annotated.value graph env 731 + Annotated.value graph env 2063 := by
  simpa [Instr.value] using Annotated.value_at graph env 2064 (.add 731 2063)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2065 (env : ℕ → ℝ) :
    Annotated.value graph env 2065 = Annotated.value graph env 2058 + Annotated.value graph env 2062 := by
  simpa [Instr.value] using Annotated.value_at graph env 2065 (.add 2058 2062)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2066 (env : ℕ → ℝ) :
    Annotated.value graph env 2066 = Annotated.value graph env 2059 + Annotated.value graph env 2064 := by
  simpa [Instr.value] using Annotated.value_at graph env 2066 (.add 2059 2064)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2067 (env : ℕ → ℝ) :
    Annotated.value graph env 2067 = Annotated.value graph env 1607 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2067 (.mul 1607 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2068 (env : ℕ → ℝ) :
    Annotated.value graph env 2068 = Annotated.value graph env 423 * Annotated.value graph env 2067 := by
  simpa [Instr.value] using Annotated.value_at graph env 2068 (.mul 423 2067)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2069 (env : ℕ → ℝ) :
    Annotated.value graph env 2069 = Annotated.value graph env 2068 + Annotated.value graph env 739 := by
  simpa [Instr.value] using Annotated.value_at graph env 2069 (.add 2068 739)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2070 (env : ℕ → ℝ) :
    Annotated.value graph env 2070 = Annotated.value graph env 426 * Annotated.value graph env 2067 := by
  simpa [Instr.value] using Annotated.value_at graph env 2070 (.mul 426 2067)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2071 (env : ℕ → ℝ) :
    Annotated.value graph env 2071 = Annotated.value graph env 741 + Annotated.value graph env 2070 := by
  simpa [Instr.value] using Annotated.value_at graph env 2071 (.add 741 2070)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2072 (env : ℕ → ℝ) :
    Annotated.value graph env 2072 = Annotated.value graph env 2065 + Annotated.value graph env 2069 := by
  simpa [Instr.value] using Annotated.value_at graph env 2072 (.add 2065 2069)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2073 (env : ℕ → ℝ) :
    Annotated.value graph env 2073 = Annotated.value graph env 2066 + Annotated.value graph env 2071 := by
  simpa [Instr.value] using Annotated.value_at graph env 2073 (.add 2066 2071)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2074 (env : ℕ → ℝ) :
    Annotated.value graph env 2074 = Annotated.value graph env 1620 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 2074 (.mul 1620 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2075 (env : ℕ → ℝ) :
    Annotated.value graph env 2075 = Annotated.value graph env 500 * Annotated.value graph env 2074 := by
  simpa [Instr.value] using Annotated.value_at graph env 2075 (.mul 500 2074)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2076 (env : ℕ → ℝ) :
    Annotated.value graph env 2076 = Annotated.value graph env 2075 + Annotated.value graph env 749 := by
  simpa [Instr.value] using Annotated.value_at graph env 2076 (.add 2075 749)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2077 (env : ℕ → ℝ) :
    Annotated.value graph env 2077 = Annotated.value graph env 503 * Annotated.value graph env 2074 := by
  simpa [Instr.value] using Annotated.value_at graph env 2077 (.mul 503 2074)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2078 (env : ℕ → ℝ) :
    Annotated.value graph env 2078 = Annotated.value graph env 751 + Annotated.value graph env 2077 := by
  simpa [Instr.value] using Annotated.value_at graph env 2078 (.add 751 2077)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2079 (env : ℕ → ℝ) :
    Annotated.value graph env 2079 = Annotated.value graph env 2072 + Annotated.value graph env 2076 := by
  simpa [Instr.value] using Annotated.value_at graph env 2079 (.add 2072 2076)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2080 (env : ℕ → ℝ) :
    Annotated.value graph env 2080 = Annotated.value graph env 2073 + Annotated.value graph env 2078 := by
  simpa [Instr.value] using Annotated.value_at graph env 2080 (.add 2073 2078)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2081 (env : ℕ → ℝ) :
    Annotated.value graph env 2081 = env 25 := by
  simpa [Instr.value] using Annotated.value_at graph env 2081 (.input 25)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2082 (env : ℕ → ℝ) :
    Annotated.value graph env 2082 = Annotated.value graph env 2079 + Annotated.value graph env 2081 := by
  simpa [Instr.value] using Annotated.value_at graph env 2082 (.add 2079 2081)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2083 (env : ℕ → ℝ) :
    Annotated.value graph env 2083 = env 26 := by
  simpa [Instr.value] using Annotated.value_at graph env 2083 (.input 26)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2084 (env : ℕ → ℝ) :
    Annotated.value graph env 2084 = Annotated.value graph env 2080 + Annotated.value graph env 2083 := by
  simpa [Instr.value] using Annotated.value_at graph env 2084 (.add 2080 2083)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2085 (env : ℕ → ℝ) :
    Annotated.value graph env 2085 = Annotated.value graph env 1779 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 2085 (.mul 1779 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2086 (env : ℕ → ℝ) :
    Annotated.value graph env 2086 = Annotated.value graph env 1781 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 2086 (.mul 1781 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2087 (env : ℕ → ℝ) :
    Annotated.value graph env 2087 = -Annotated.value graph env 2086 := by
  simpa [Instr.value] using Annotated.value_at graph env 2087 (.neg 2086)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2088 (env : ℕ → ℝ) :
    Annotated.value graph env 2088 = Annotated.value graph env 2085 + Annotated.value graph env 2087 := by
  simpa [Instr.value] using Annotated.value_at graph env 2088 (.add 2085 2087)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2089 (env : ℕ → ℝ) :
    Annotated.value graph env 2089 = Annotated.value graph env 1779 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 2089 (.mul 1779 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2090 (env : ℕ → ℝ) :
    Annotated.value graph env 2090 = Annotated.value graph env 1781 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 2090 (.mul 1781 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2091 (env : ℕ → ℝ) :
    Annotated.value graph env 2091 = Annotated.value graph env 2089 + Annotated.value graph env 2090 := by
  simpa [Instr.value] using Annotated.value_at graph env 2091 (.add 2089 2090)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2092 (env : ℕ → ℝ) :
    Annotated.value graph env 2092 = Annotated.value graph env 1779 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2092 (.mul 1779 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2093 (env : ℕ → ℝ) :
    Annotated.value graph env 2093 = Annotated.value graph env 1781 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2093 (.mul 1781 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2094 (env : ℕ → ℝ) :
    Annotated.value graph env 2094 = -Annotated.value graph env 2093 := by
  simpa [Instr.value] using Annotated.value_at graph env 2094 (.neg 2093)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2095 (env : ℕ → ℝ) :
    Annotated.value graph env 2095 = Annotated.value graph env 2092 + Annotated.value graph env 2094 := by
  simpa [Instr.value] using Annotated.value_at graph env 2095 (.add 2092 2094)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2096 (env : ℕ → ℝ) :
    Annotated.value graph env 2096 = Annotated.value graph env 1779 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2096 (.mul 1779 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2097 (env : ℕ → ℝ) :
    Annotated.value graph env 2097 = Annotated.value graph env 1781 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2097 (.mul 1781 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2098 (env : ℕ → ℝ) :
    Annotated.value graph env 2098 = Annotated.value graph env 2096 + Annotated.value graph env 2097 := by
  simpa [Instr.value] using Annotated.value_at graph env 2098 (.add 2096 2097)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2099 (env : ℕ → ℝ) :
    Annotated.value graph env 2099 = Annotated.value graph env 2095 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 2099 (.mul 2095 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2100 (env : ℕ → ℝ) :
    Annotated.value graph env 2100 = Annotated.value graph env 2098 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2100 (.mul 2098 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2101 (env : ℕ → ℝ) :
    Annotated.value graph env 2101 = -Annotated.value graph env 2100 := by
  simpa [Instr.value] using Annotated.value_at graph env 2101 (.neg 2100)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2102 (env : ℕ → ℝ) :
    Annotated.value graph env 2102 = Annotated.value graph env 2099 + Annotated.value graph env 2101 := by
  simpa [Instr.value] using Annotated.value_at graph env 2102 (.add 2099 2101)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2103 (env : ℕ → ℝ) :
    Annotated.value graph env 2103 = Annotated.value graph env 2095 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2103 (.mul 2095 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2104 (env : ℕ → ℝ) :
    Annotated.value graph env 2104 = Annotated.value graph env 2098 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 2104 (.mul 2098 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2105 (env : ℕ → ℝ) :
    Annotated.value graph env 2105 = Annotated.value graph env 2103 + Annotated.value graph env 2104 := by
  simpa [Instr.value] using Annotated.value_at graph env 2105 (.add 2103 2104)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2106 (env : ℕ → ℝ) :
    Annotated.value graph env 2106 = Annotated.value graph env 1934 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 2106 (.mul 1934 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2107 (env : ℕ → ℝ) :
    Annotated.value graph env 2107 = Annotated.value graph env 1936 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 2107 (.mul 1936 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2108 (env : ℕ → ℝ) :
    Annotated.value graph env 2108 = -Annotated.value graph env 2107 := by
  simpa [Instr.value] using Annotated.value_at graph env 2108 (.neg 2107)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2109 (env : ℕ → ℝ) :
    Annotated.value graph env 2109 = Annotated.value graph env 2106 + Annotated.value graph env 2108 := by
  simpa [Instr.value] using Annotated.value_at graph env 2109 (.add 2106 2108)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2110 (env : ℕ → ℝ) :
    Annotated.value graph env 2110 = Annotated.value graph env 1934 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 2110 (.mul 1934 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2111 (env : ℕ → ℝ) :
    Annotated.value graph env 2111 = Annotated.value graph env 1936 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 2111 (.mul 1936 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2112 (env : ℕ → ℝ) :
    Annotated.value graph env 2112 = Annotated.value graph env 2110 + Annotated.value graph env 2111 := by
  simpa [Instr.value] using Annotated.value_at graph env 2112 (.add 2110 2111)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2113 (env : ℕ → ℝ) :
    Annotated.value graph env 2113 = Annotated.value graph env 2109 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 2113 (.mul 2109 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2114 (env : ℕ → ℝ) :
    Annotated.value graph env 2114 = Annotated.value graph env 2112 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 2114 (.mul 2112 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2115 (env : ℕ → ℝ) :
    Annotated.value graph env 2115 = -Annotated.value graph env 2114 := by
  simpa [Instr.value] using Annotated.value_at graph env 2115 (.neg 2114)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2116 (env : ℕ → ℝ) :
    Annotated.value graph env 2116 = Annotated.value graph env 2113 + Annotated.value graph env 2115 := by
  simpa [Instr.value] using Annotated.value_at graph env 2116 (.add 2113 2115)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2117 (env : ℕ → ℝ) :
    Annotated.value graph env 2117 = Annotated.value graph env 2109 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 2117 (.mul 2109 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2118 (env : ℕ → ℝ) :
    Annotated.value graph env 2118 = Annotated.value graph env 2112 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 2118 (.mul 2112 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2119 (env : ℕ → ℝ) :
    Annotated.value graph env 2119 = Annotated.value graph env 2117 + Annotated.value graph env 2118 := by
  simpa [Instr.value] using Annotated.value_at graph env 2119 (.add 2117 2118)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2120 (env : ℕ → ℝ) :
    Annotated.value graph env 2120 = Annotated.value graph env 2109 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2120 (.mul 2109 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2121 (env : ℕ → ℝ) :
    Annotated.value graph env 2121 = Annotated.value graph env 2112 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2121 (.mul 2112 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2122 (env : ℕ → ℝ) :
    Annotated.value graph env 2122 = -Annotated.value graph env 2121 := by
  simpa [Instr.value] using Annotated.value_at graph env 2122 (.neg 2121)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2123 (env : ℕ → ℝ) :
    Annotated.value graph env 2123 = Annotated.value graph env 2120 + Annotated.value graph env 2122 := by
  simpa [Instr.value] using Annotated.value_at graph env 2123 (.add 2120 2122)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2124 (env : ℕ → ℝ) :
    Annotated.value graph env 2124 = Annotated.value graph env 2109 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2124 (.mul 2109 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2125 (env : ℕ → ℝ) :
    Annotated.value graph env 2125 = Annotated.value graph env 2112 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2125 (.mul 2112 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2126 (env : ℕ → ℝ) :
    Annotated.value graph env 2126 = Annotated.value graph env 2124 + Annotated.value graph env 2125 := by
  simpa [Instr.value] using Annotated.value_at graph env 2126 (.add 2124 2125)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2127 (env : ℕ → ℝ) :
    Annotated.value graph env 2127 = Annotated.value graph env 2123 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 2127 (.mul 2123 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2128 (env : ℕ → ℝ) :
    Annotated.value graph env 2128 = Annotated.value graph env 2126 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2128 (.mul 2126 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2129 (env : ℕ → ℝ) :
    Annotated.value graph env 2129 = -Annotated.value graph env 2128 := by
  simpa [Instr.value] using Annotated.value_at graph env 2129 (.neg 2128)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2130 (env : ℕ → ℝ) :
    Annotated.value graph env 2130 = Annotated.value graph env 2127 + Annotated.value graph env 2129 := by
  simpa [Instr.value] using Annotated.value_at graph env 2130 (.add 2127 2129)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2131 (env : ℕ → ℝ) :
    Annotated.value graph env 2131 = Annotated.value graph env 2123 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2131 (.mul 2123 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2132 (env : ℕ → ℝ) :
    Annotated.value graph env 2132 = Annotated.value graph env 2126 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 2132 (.mul 2126 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2133 (env : ℕ → ℝ) :
    Annotated.value graph env 2133 = Annotated.value graph env 2131 + Annotated.value graph env 2132 := by
  simpa [Instr.value] using Annotated.value_at graph env 2133 (.add 2131 2132)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2134 (env : ℕ → ℝ) :
    Annotated.value graph env 2134 = Annotated.value graph env 2130 + Annotated.value graph env 2095 := by
  simpa [Instr.value] using Annotated.value_at graph env 2134 (.add 2130 2095)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2135 (env : ℕ → ℝ) :
    Annotated.value graph env 2135 = Annotated.value graph env 2133 + Annotated.value graph env 2098 := by
  simpa [Instr.value] using Annotated.value_at graph env 2135 (.add 2133 2098)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2136 (env : ℕ → ℝ) :
    Annotated.value graph env 2136 = Annotated.value graph env 1934 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2136 (.mul 1934 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2137 (env : ℕ → ℝ) :
    Annotated.value graph env 2137 = Annotated.value graph env 1936 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2137 (.mul 1936 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2138 (env : ℕ → ℝ) :
    Annotated.value graph env 2138 = -Annotated.value graph env 2137 := by
  simpa [Instr.value] using Annotated.value_at graph env 2138 (.neg 2137)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2139 (env : ℕ → ℝ) :
    Annotated.value graph env 2139 = Annotated.value graph env 2136 + Annotated.value graph env 2138 := by
  simpa [Instr.value] using Annotated.value_at graph env 2139 (.add 2136 2138)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2140 (env : ℕ → ℝ) :
    Annotated.value graph env 2140 = Annotated.value graph env 1934 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2140 (.mul 1934 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2141 (env : ℕ → ℝ) :
    Annotated.value graph env 2141 = Annotated.value graph env 1936 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2141 (.mul 1936 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2142 (env : ℕ → ℝ) :
    Annotated.value graph env 2142 = Annotated.value graph env 2140 + Annotated.value graph env 2141 := by
  simpa [Instr.value] using Annotated.value_at graph env 2142 (.add 2140 2141)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2143 (env : ℕ → ℝ) :
    Annotated.value graph env 2143 = Annotated.value graph env 2139 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2143 (.mul 2139 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2144 (env : ℕ → ℝ) :
    Annotated.value graph env 2144 = Annotated.value graph env 2142 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2144 (.mul 2142 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2145 (env : ℕ → ℝ) :
    Annotated.value graph env 2145 = -Annotated.value graph env 2144 := by
  simpa [Instr.value] using Annotated.value_at graph env 2145 (.neg 2144)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2146 (env : ℕ → ℝ) :
    Annotated.value graph env 2146 = Annotated.value graph env 2143 + Annotated.value graph env 2145 := by
  simpa [Instr.value] using Annotated.value_at graph env 2146 (.add 2143 2145)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2147 (env : ℕ → ℝ) :
    Annotated.value graph env 2147 = Annotated.value graph env 2139 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2147 (.mul 2139 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2148 (env : ℕ → ℝ) :
    Annotated.value graph env 2148 = Annotated.value graph env 2142 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2148 (.mul 2142 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2149 (env : ℕ → ℝ) :
    Annotated.value graph env 2149 = Annotated.value graph env 2147 + Annotated.value graph env 2148 := by
  simpa [Instr.value] using Annotated.value_at graph env 2149 (.add 2147 2148)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2150 (env : ℕ → ℝ) :
    Annotated.value graph env 2150 = Annotated.value graph env 2146 * Annotated.value graph env 1321 := by
  simpa [Instr.value] using Annotated.value_at graph env 2150 (.mul 2146 1321)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2151 (env : ℕ → ℝ) :
    Annotated.value graph env 2151 = Annotated.value graph env 2149 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2151 (.mul 2149 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2152 (env : ℕ → ℝ) :
    Annotated.value graph env 2152 = -Annotated.value graph env 2151 := by
  simpa [Instr.value] using Annotated.value_at graph env 2152 (.neg 2151)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2153 (env : ℕ → ℝ) :
    Annotated.value graph env 2153 = Annotated.value graph env 2150 + Annotated.value graph env 2152 := by
  simpa [Instr.value] using Annotated.value_at graph env 2153 (.add 2150 2152)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2154 (env : ℕ → ℝ) :
    Annotated.value graph env 2154 = Annotated.value graph env 2146 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2154 (.mul 2146 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2155 (env : ℕ → ℝ) :
    Annotated.value graph env 2155 = Annotated.value graph env 2149 * Annotated.value graph env 1321 := by
  simpa [Instr.value] using Annotated.value_at graph env 2155 (.mul 2149 1321)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2156 (env : ℕ → ℝ) :
    Annotated.value graph env 2156 = Annotated.value graph env 2154 + Annotated.value graph env 2155 := by
  simpa [Instr.value] using Annotated.value_at graph env 2156 (.add 2154 2155)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2157 (env : ℕ → ℝ) :
    Annotated.value graph env 2157 = Annotated.value graph env 1779 * Annotated.value graph env 30 := by
  simpa [Instr.value] using Annotated.value_at graph env 2157 (.mul 1779 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2158 (env : ℕ → ℝ) :
    Annotated.value graph env 2158 = Annotated.value graph env 1781 * Annotated.value graph env 34 := by
  simpa [Instr.value] using Annotated.value_at graph env 2158 (.mul 1781 34)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2159 (env : ℕ → ℝ) :
    Annotated.value graph env 2159 = -Annotated.value graph env 2158 := by
  simpa [Instr.value] using Annotated.value_at graph env 2159 (.neg 2158)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2160 (env : ℕ → ℝ) :
    Annotated.value graph env 2160 = Annotated.value graph env 2157 + Annotated.value graph env 2159 := by
  simpa [Instr.value] using Annotated.value_at graph env 2160 (.add 2157 2159)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2161 (env : ℕ → ℝ) :
    Annotated.value graph env 2161 = Annotated.value graph env 1779 * Annotated.value graph env 34 := by
  simpa [Instr.value] using Annotated.value_at graph env 2161 (.mul 1779 34)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2162 (env : ℕ → ℝ) :
    Annotated.value graph env 2162 = Annotated.value graph env 1781 * Annotated.value graph env 30 := by
  simpa [Instr.value] using Annotated.value_at graph env 2162 (.mul 1781 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2163 (env : ℕ → ℝ) :
    Annotated.value graph env 2163 = Annotated.value graph env 2161 + Annotated.value graph env 2162 := by
  simpa [Instr.value] using Annotated.value_at graph env 2163 (.add 2161 2162)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2164 (env : ℕ → ℝ) :
    Annotated.value graph env 2164 = Annotated.value graph env 2160 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 2164 (.mul 2160 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2165 (env : ℕ → ℝ) :
    Annotated.value graph env 2165 = Annotated.value graph env 2163 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2165 (.mul 2163 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2166 (env : ℕ → ℝ) :
    Annotated.value graph env 2166 = -Annotated.value graph env 2165 := by
  simpa [Instr.value] using Annotated.value_at graph env 2166 (.neg 2165)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2167 (env : ℕ → ℝ) :
    Annotated.value graph env 2167 = Annotated.value graph env 2164 + Annotated.value graph env 2166 := by
  simpa [Instr.value] using Annotated.value_at graph env 2167 (.add 2164 2166)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2168 (env : ℕ → ℝ) :
    Annotated.value graph env 2168 = Annotated.value graph env 2160 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2168 (.mul 2160 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2169 (env : ℕ → ℝ) :
    Annotated.value graph env 2169 = Annotated.value graph env 2163 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 2169 (.mul 2163 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2170 (env : ℕ → ℝ) :
    Annotated.value graph env 2170 = Annotated.value graph env 2168 + Annotated.value graph env 2169 := by
  simpa [Instr.value] using Annotated.value_at graph env 2170 (.add 2168 2169)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2171 (env : ℕ → ℝ) :
    Annotated.value graph env 2171 = Annotated.value graph env 2153 + Annotated.value graph env 2167 := by
  simpa [Instr.value] using Annotated.value_at graph env 2171 (.add 2153 2167)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2172 (env : ℕ → ℝ) :
    Annotated.value graph env 2172 = Annotated.value graph env 2156 + Annotated.value graph env 2170 := by
  simpa [Instr.value] using Annotated.value_at graph env 2172 (.add 2156 2170)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2173 (env : ℕ → ℝ) :
    Annotated.value graph env 2173 = Annotated.value graph env 2008 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 2173 (.mul 2008 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2174 (env : ℕ → ℝ) :
    Annotated.value graph env 2174 = Annotated.value graph env 2010 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 2174 (.mul 2010 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2175 (env : ℕ → ℝ) :
    Annotated.value graph env 2175 = -Annotated.value graph env 2174 := by
  simpa [Instr.value] using Annotated.value_at graph env 2175 (.neg 2174)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2176 (env : ℕ → ℝ) :
    Annotated.value graph env 2176 = Annotated.value graph env 2173 + Annotated.value graph env 2175 := by
  simpa [Instr.value] using Annotated.value_at graph env 2176 (.add 2173 2175)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2177 (env : ℕ → ℝ) :
    Annotated.value graph env 2177 = Annotated.value graph env 2008 * Annotated.value graph env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 2177 (.mul 2008 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2178 (env : ℕ → ℝ) :
    Annotated.value graph env 2178 = Annotated.value graph env 2010 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 2178 (.mul 2010 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2179 (env : ℕ → ℝ) :
    Annotated.value graph env 2179 = Annotated.value graph env 2177 + Annotated.value graph env 2178 := by
  simpa [Instr.value] using Annotated.value_at graph env 2179 (.add 2177 2178)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2180 (env : ℕ → ℝ) :
    Annotated.value graph env 2180 = Annotated.value graph env 2008 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2180 (.mul 2008 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2181 (env : ℕ → ℝ) :
    Annotated.value graph env 2181 = Annotated.value graph env 2010 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2181 (.mul 2010 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2182 (env : ℕ → ℝ) :
    Annotated.value graph env 2182 = -Annotated.value graph env 2181 := by
  simpa [Instr.value] using Annotated.value_at graph env 2182 (.neg 2181)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2183 (env : ℕ → ℝ) :
    Annotated.value graph env 2183 = Annotated.value graph env 2180 + Annotated.value graph env 2182 := by
  simpa [Instr.value] using Annotated.value_at graph env 2183 (.add 2180 2182)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2184 (env : ℕ → ℝ) :
    Annotated.value graph env 2184 = Annotated.value graph env 2008 * Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 2184 (.mul 2008 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2185 (env : ℕ → ℝ) :
    Annotated.value graph env 2185 = Annotated.value graph env 2010 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 2185 (.mul 2010 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2186 (env : ℕ → ℝ) :
    Annotated.value graph env 2186 = Annotated.value graph env 2184 + Annotated.value graph env 2185 := by
  simpa [Instr.value] using Annotated.value_at graph env 2186 (.add 2184 2185)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2187 (env : ℕ → ℝ) :
    Annotated.value graph env 2187 = Annotated.value graph env 2183 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 2187 (.mul 2183 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2188 (env : ℕ → ℝ) :
    Annotated.value graph env 2188 = Annotated.value graph env 2186 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2188 (.mul 2186 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2189 (env : ℕ → ℝ) :
    Annotated.value graph env 2189 = -Annotated.value graph env 2188 := by
  simpa [Instr.value] using Annotated.value_at graph env 2189 (.neg 2188)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2190 (env : ℕ → ℝ) :
    Annotated.value graph env 2190 = Annotated.value graph env 2187 + Annotated.value graph env 2189 := by
  simpa [Instr.value] using Annotated.value_at graph env 2190 (.add 2187 2189)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2191 (env : ℕ → ℝ) :
    Annotated.value graph env 2191 = Annotated.value graph env 2183 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2191 (.mul 2183 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2192 (env : ℕ → ℝ) :
    Annotated.value graph env 2192 = Annotated.value graph env 2186 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 2192 (.mul 2186 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2193 (env : ℕ → ℝ) :
    Annotated.value graph env 2193 = Annotated.value graph env 2191 + Annotated.value graph env 2192 := by
  simpa [Instr.value] using Annotated.value_at graph env 2193 (.add 2191 2192)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2194 (env : ℕ → ℝ) :
    Annotated.value graph env 2194 = Annotated.value graph env 1699 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2194 (.pow 1699 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2195 (env : ℕ → ℝ) :
    Annotated.value graph env 2195 = Annotated.value graph env 1701 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2195 (.pow 1701 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2196 (env : ℕ → ℝ) :
    Annotated.value graph env 2196 = Annotated.value graph env 2194 + Annotated.value graph env 2195 := by
  simpa [Instr.value] using Annotated.value_at graph env 2196 (.add 2194 2195)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2197 (env : ℕ → ℝ) :
    Annotated.value graph env 2197 = Annotated.value graph env 1494 * Annotated.value graph env 2196 := by
  simpa [Instr.value] using Annotated.value_at graph env 2197 (.mul 1494 2196)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2198 (env : ℕ → ℝ) :
    Annotated.value graph env 2198 = Annotated.value graph env 2 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 2198 (.mul 2 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2199 (env : ℕ → ℝ) :
    Annotated.value graph env 2199 = -Annotated.value graph env 1701 := by
  simpa [Instr.value] using Annotated.value_at graph env 2199 (.neg 1701)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2200 (env : ℕ → ℝ) :
    Annotated.value graph env 2200 = Annotated.value graph env 2088 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2200 (.mul 2088 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2201 (env : ℕ → ℝ) :
    Annotated.value graph env 2201 = Annotated.value graph env 2091 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2201 (.mul 2091 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2202 (env : ℕ → ℝ) :
    Annotated.value graph env 2202 = -Annotated.value graph env 2201 := by
  simpa [Instr.value] using Annotated.value_at graph env 2202 (.neg 2201)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2203 (env : ℕ → ℝ) :
    Annotated.value graph env 2203 = Annotated.value graph env 2200 + Annotated.value graph env 2202 := by
  simpa [Instr.value] using Annotated.value_at graph env 2203 (.add 2200 2202)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2204 (env : ℕ → ℝ) :
    Annotated.value graph env 2204 = Annotated.value graph env 2088 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2204 (.mul 2088 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2205 (env : ℕ → ℝ) :
    Annotated.value graph env 2205 = Annotated.value graph env 2091 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2205 (.mul 2091 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2206 (env : ℕ → ℝ) :
    Annotated.value graph env 2206 = Annotated.value graph env 2204 + Annotated.value graph env 2205 := by
  simpa [Instr.value] using Annotated.value_at graph env 2206 (.add 2204 2205)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2207 (env : ℕ → ℝ) :
    Annotated.value graph env 2207 = Annotated.value graph env 2198 * Annotated.value graph env 2203 := by
  simpa [Instr.value] using Annotated.value_at graph env 2207 (.mul 2198 2203)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2208 (env : ℕ → ℝ) :
    Annotated.value graph env 2208 = Annotated.value graph env 2102 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2208 (.mul 2102 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2209 (env : ℕ → ℝ) :
    Annotated.value graph env 2209 = Annotated.value graph env 2105 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2209 (.mul 2105 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2210 (env : ℕ → ℝ) :
    Annotated.value graph env 2210 = -Annotated.value graph env 2209 := by
  simpa [Instr.value] using Annotated.value_at graph env 2210 (.neg 2209)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2211 (env : ℕ → ℝ) :
    Annotated.value graph env 2211 = Annotated.value graph env 2208 + Annotated.value graph env 2210 := by
  simpa [Instr.value] using Annotated.value_at graph env 2211 (.add 2208 2210)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2212 (env : ℕ → ℝ) :
    Annotated.value graph env 2212 = Annotated.value graph env 2102 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2212 (.mul 2102 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2213 (env : ℕ → ℝ) :
    Annotated.value graph env 2213 = Annotated.value graph env 2105 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2213 (.mul 2105 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2214 (env : ℕ → ℝ) :
    Annotated.value graph env 2214 = Annotated.value graph env 2212 + Annotated.value graph env 2213 := by
  simpa [Instr.value] using Annotated.value_at graph env 2214 (.add 2212 2213)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2215 (env : ℕ → ℝ) :
    Annotated.value graph env 2215 = Annotated.value graph env 2198 * Annotated.value graph env 2211 := by
  simpa [Instr.value] using Annotated.value_at graph env 2215 (.mul 2198 2211)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2216 (env : ℕ → ℝ) :
    Annotated.value graph env 2216 = Annotated.value graph env 2196 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 2216 (.mul 2196 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2217 (env : ℕ → ℝ) :
    Annotated.value graph env 2217 = Annotated.value graph env 1853 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2217 (.mul 1853 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2218 (env : ℕ → ℝ) :
    Annotated.value graph env 2218 = Annotated.value graph env 1855 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2218 (.mul 1855 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2219 (env : ℕ → ℝ) :
    Annotated.value graph env 2219 = -Annotated.value graph env 2218 := by
  simpa [Instr.value] using Annotated.value_at graph env 2219 (.neg 2218)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2220 (env : ℕ → ℝ) :
    Annotated.value graph env 2220 = Annotated.value graph env 2217 + Annotated.value graph env 2219 := by
  simpa [Instr.value] using Annotated.value_at graph env 2220 (.add 2217 2219)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2221 (env : ℕ → ℝ) :
    Annotated.value graph env 2221 = Annotated.value graph env 1853 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2221 (.mul 1853 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2222 (env : ℕ → ℝ) :
    Annotated.value graph env 2222 = Annotated.value graph env 1855 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2222 (.mul 1855 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2223 (env : ℕ → ℝ) :
    Annotated.value graph env 2223 = Annotated.value graph env 2221 + Annotated.value graph env 2222 := by
  simpa [Instr.value] using Annotated.value_at graph env 2223 (.add 2221 2222)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2224 (env : ℕ → ℝ) :
    Annotated.value graph env 2224 = Annotated.value graph env 2198 * Annotated.value graph env 2220 := by
  simpa [Instr.value] using Annotated.value_at graph env 2224 (.mul 2198 2220)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2225 (env : ℕ → ℝ) :
    Annotated.value graph env 2225 = Annotated.value graph env 2216 + Annotated.value graph env 2224 := by
  simpa [Instr.value] using Annotated.value_at graph env 2225 (.add 2216 2224)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2226 (env : ℕ → ℝ) :
    Annotated.value graph env 2226 = Annotated.value graph env 2116 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2226 (.mul 2116 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2227 (env : ℕ → ℝ) :
    Annotated.value graph env 2227 = Annotated.value graph env 2119 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2227 (.mul 2119 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2228 (env : ℕ → ℝ) :
    Annotated.value graph env 2228 = -Annotated.value graph env 2227 := by
  simpa [Instr.value] using Annotated.value_at graph env 2228 (.neg 2227)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2229 (env : ℕ → ℝ) :
    Annotated.value graph env 2229 = Annotated.value graph env 2226 + Annotated.value graph env 2228 := by
  simpa [Instr.value] using Annotated.value_at graph env 2229 (.add 2226 2228)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2230 (env : ℕ → ℝ) :
    Annotated.value graph env 2230 = Annotated.value graph env 2116 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2230 (.mul 2116 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2231 (env : ℕ → ℝ) :
    Annotated.value graph env 2231 = Annotated.value graph env 2119 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2231 (.mul 2119 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2232 (env : ℕ → ℝ) :
    Annotated.value graph env 2232 = Annotated.value graph env 2230 + Annotated.value graph env 2231 := by
  simpa [Instr.value] using Annotated.value_at graph env 2232 (.add 2230 2231)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2233 (env : ℕ → ℝ) :
    Annotated.value graph env 2233 = Annotated.value graph env 2088 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2233 (.pow 2088 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2234 (env : ℕ → ℝ) :
    Annotated.value graph env 2234 = Annotated.value graph env 2091 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2234 (.pow 2091 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2235 (env : ℕ → ℝ) :
    Annotated.value graph env 2235 = Annotated.value graph env 2233 + Annotated.value graph env 2234 := by
  simpa [Instr.value] using Annotated.value_at graph env 2235 (.add 2233 2234)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2236 (env : ℕ → ℝ) :
    Annotated.value graph env 2236 = Annotated.value graph env 2229 + Annotated.value graph env 2235 := by
  simpa [Instr.value] using Annotated.value_at graph env 2236 (.add 2229 2235)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2237 (env : ℕ → ℝ) :
    Annotated.value graph env 2237 = Annotated.value graph env 2198 * Annotated.value graph env 2236 := by
  simpa [Instr.value] using Annotated.value_at graph env 2237 (.mul 2198 2236)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2238 (env : ℕ → ℝ) :
    Annotated.value graph env 2238 = Annotated.value graph env 2134 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2238 (.mul 2134 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2239 (env : ℕ → ℝ) :
    Annotated.value graph env 2239 = Annotated.value graph env 2135 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2239 (.mul 2135 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2240 (env : ℕ → ℝ) :
    Annotated.value graph env 2240 = -Annotated.value graph env 2239 := by
  simpa [Instr.value] using Annotated.value_at graph env 2240 (.neg 2239)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2241 (env : ℕ → ℝ) :
    Annotated.value graph env 2241 = Annotated.value graph env 2238 + Annotated.value graph env 2240 := by
  simpa [Instr.value] using Annotated.value_at graph env 2241 (.add 2238 2240)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2242 (env : ℕ → ℝ) :
    Annotated.value graph env 2242 = Annotated.value graph env 2134 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2242 (.mul 2134 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2243 (env : ℕ → ℝ) :
    Annotated.value graph env 2243 = Annotated.value graph env 2135 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2243 (.mul 2135 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2244 (env : ℕ → ℝ) :
    Annotated.value graph env 2244 = Annotated.value graph env 2242 + Annotated.value graph env 2243 := by
  simpa [Instr.value] using Annotated.value_at graph env 2244 (.add 2242 2243)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2245 (env : ℕ → ℝ) :
    Annotated.value graph env 2245 = -Annotated.value graph env 2105 := by
  simpa [Instr.value] using Annotated.value_at graph env 2245 (.neg 2105)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2246 (env : ℕ → ℝ) :
    Annotated.value graph env 2246 = Annotated.value graph env 2088 * Annotated.value graph env 2102 := by
  simpa [Instr.value] using Annotated.value_at graph env 2246 (.mul 2088 2102)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2247 (env : ℕ → ℝ) :
    Annotated.value graph env 2247 = Annotated.value graph env 2091 * Annotated.value graph env 2245 := by
  simpa [Instr.value] using Annotated.value_at graph env 2247 (.mul 2091 2245)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2248 (env : ℕ → ℝ) :
    Annotated.value graph env 2248 = -Annotated.value graph env 2247 := by
  simpa [Instr.value] using Annotated.value_at graph env 2248 (.neg 2247)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2249 (env : ℕ → ℝ) :
    Annotated.value graph env 2249 = Annotated.value graph env 2246 + Annotated.value graph env 2248 := by
  simpa [Instr.value] using Annotated.value_at graph env 2249 (.add 2246 2248)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2250 (env : ℕ → ℝ) :
    Annotated.value graph env 2250 = Annotated.value graph env 2088 * Annotated.value graph env 2245 := by
  simpa [Instr.value] using Annotated.value_at graph env 2250 (.mul 2088 2245)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2251 (env : ℕ → ℝ) :
    Annotated.value graph env 2251 = Annotated.value graph env 2091 * Annotated.value graph env 2102 := by
  simpa [Instr.value] using Annotated.value_at graph env 2251 (.mul 2091 2102)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2252 (env : ℕ → ℝ) :
    Annotated.value graph env 2252 = Annotated.value graph env 2250 + Annotated.value graph env 2251 := by
  simpa [Instr.value] using Annotated.value_at graph env 2252 (.add 2250 2251)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2253 (env : ℕ → ℝ) :
    Annotated.value graph env 2253 = Annotated.value graph env 2241 + Annotated.value graph env 2249 := by
  simpa [Instr.value] using Annotated.value_at graph env 2253 (.add 2241 2249)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2254 (env : ℕ → ℝ) :
    Annotated.value graph env 2254 = Annotated.value graph env 2244 + Annotated.value graph env 2252 := by
  simpa [Instr.value] using Annotated.value_at graph env 2254 (.add 2244 2252)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2255 (env : ℕ → ℝ) :
    Annotated.value graph env 2255 = Annotated.value graph env 2198 * Annotated.value graph env 2253 := by
  simpa [Instr.value] using Annotated.value_at graph env 2255 (.mul 2198 2253)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2256 (env : ℕ → ℝ) :
    Annotated.value graph env 2256 = Annotated.value graph env 2171 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2256 (.mul 2171 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2257 (env : ℕ → ℝ) :
    Annotated.value graph env 2257 = Annotated.value graph env 2172 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2257 (.mul 2172 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2258 (env : ℕ → ℝ) :
    Annotated.value graph env 2258 = -Annotated.value graph env 2257 := by
  simpa [Instr.value] using Annotated.value_at graph env 2258 (.neg 2257)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2259 (env : ℕ → ℝ) :
    Annotated.value graph env 2259 = Annotated.value graph env 2256 + Annotated.value graph env 2258 := by
  simpa [Instr.value] using Annotated.value_at graph env 2259 (.add 2256 2258)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2260 (env : ℕ → ℝ) :
    Annotated.value graph env 2260 = Annotated.value graph env 2171 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2260 (.mul 2171 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2261 (env : ℕ → ℝ) :
    Annotated.value graph env 2261 = Annotated.value graph env 2172 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2261 (.mul 2172 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2262 (env : ℕ → ℝ) :
    Annotated.value graph env 2262 = Annotated.value graph env 2260 + Annotated.value graph env 2261 := by
  simpa [Instr.value] using Annotated.value_at graph env 2262 (.add 2260 2261)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2263 (env : ℕ → ℝ) :
    Annotated.value graph env 2263 = Annotated.value graph env 2102 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2263 (.pow 2102 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2264 (env : ℕ → ℝ) :
    Annotated.value graph env 2264 = Annotated.value graph env 2105 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2264 (.pow 2105 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2265 (env : ℕ → ℝ) :
    Annotated.value graph env 2265 = Annotated.value graph env 2263 + Annotated.value graph env 2264 := by
  simpa [Instr.value] using Annotated.value_at graph env 2265 (.add 2263 2264)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2266 (env : ℕ → ℝ) :
    Annotated.value graph env 2266 = Annotated.value graph env 2259 + Annotated.value graph env 2265 := by
  simpa [Instr.value] using Annotated.value_at graph env 2266 (.add 2259 2265)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2267 (env : ℕ → ℝ) :
    Annotated.value graph env 2267 = Annotated.value graph env 2198 * Annotated.value graph env 2266 := by
  simpa [Instr.value] using Annotated.value_at graph env 2267 (.mul 2198 2266)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2268 (env : ℕ → ℝ) :
    Annotated.value graph env 2268 = Annotated.value graph env 2203 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 2268 (.mul 2203 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2269 (env : ℕ → ℝ) :
    Annotated.value graph env 2269 = Annotated.value graph env 2176 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2269 (.mul 2176 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2270 (env : ℕ → ℝ) :
    Annotated.value graph env 2270 = Annotated.value graph env 2179 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2270 (.mul 2179 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2271 (env : ℕ → ℝ) :
    Annotated.value graph env 2271 = -Annotated.value graph env 2270 := by
  simpa [Instr.value] using Annotated.value_at graph env 2271 (.neg 2270)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2272 (env : ℕ → ℝ) :
    Annotated.value graph env 2272 = Annotated.value graph env 2269 + Annotated.value graph env 2271 := by
  simpa [Instr.value] using Annotated.value_at graph env 2272 (.add 2269 2271)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2273 (env : ℕ → ℝ) :
    Annotated.value graph env 2273 = Annotated.value graph env 2176 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2273 (.mul 2176 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2274 (env : ℕ → ℝ) :
    Annotated.value graph env 2274 = Annotated.value graph env 2179 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2274 (.mul 2179 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2275 (env : ℕ → ℝ) :
    Annotated.value graph env 2275 = Annotated.value graph env 2273 + Annotated.value graph env 2274 := by
  simpa [Instr.value] using Annotated.value_at graph env 2275 (.add 2273 2274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2276 (env : ℕ → ℝ) :
    Annotated.value graph env 2276 = -Annotated.value graph env 1855 := by
  simpa [Instr.value] using Annotated.value_at graph env 2276 (.neg 1855)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2277 (env : ℕ → ℝ) :
    Annotated.value graph env 2277 = Annotated.value graph env 2088 * Annotated.value graph env 1853 := by
  simpa [Instr.value] using Annotated.value_at graph env 2277 (.mul 2088 1853)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2278 (env : ℕ → ℝ) :
    Annotated.value graph env 2278 = Annotated.value graph env 2091 * Annotated.value graph env 2276 := by
  simpa [Instr.value] using Annotated.value_at graph env 2278 (.mul 2091 2276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2279 (env : ℕ → ℝ) :
    Annotated.value graph env 2279 = -Annotated.value graph env 2278 := by
  simpa [Instr.value] using Annotated.value_at graph env 2279 (.neg 2278)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2280 (env : ℕ → ℝ) :
    Annotated.value graph env 2280 = Annotated.value graph env 2277 + Annotated.value graph env 2279 := by
  simpa [Instr.value] using Annotated.value_at graph env 2280 (.add 2277 2279)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2281 (env : ℕ → ℝ) :
    Annotated.value graph env 2281 = Annotated.value graph env 2088 * Annotated.value graph env 2276 := by
  simpa [Instr.value] using Annotated.value_at graph env 2281 (.mul 2088 2276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2282 (env : ℕ → ℝ) :
    Annotated.value graph env 2282 = Annotated.value graph env 2091 * Annotated.value graph env 1853 := by
  simpa [Instr.value] using Annotated.value_at graph env 2282 (.mul 2091 1853)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2283 (env : ℕ → ℝ) :
    Annotated.value graph env 2283 = Annotated.value graph env 2281 + Annotated.value graph env 2282 := by
  simpa [Instr.value] using Annotated.value_at graph env 2283 (.add 2281 2282)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2284 (env : ℕ → ℝ) :
    Annotated.value graph env 2284 = Annotated.value graph env 2272 + Annotated.value graph env 2280 := by
  simpa [Instr.value] using Annotated.value_at graph env 2284 (.add 2272 2280)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2285 (env : ℕ → ℝ) :
    Annotated.value graph env 2285 = Annotated.value graph env 2275 + Annotated.value graph env 2283 := by
  simpa [Instr.value] using Annotated.value_at graph env 2285 (.add 2275 2283)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2286 (env : ℕ → ℝ) :
    Annotated.value graph env 2286 = Annotated.value graph env 2198 * Annotated.value graph env 2284 := by
  simpa [Instr.value] using Annotated.value_at graph env 2286 (.mul 2198 2284)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2287 (env : ℕ → ℝ) :
    Annotated.value graph env 2287 = Annotated.value graph env 2268 + Annotated.value graph env 2286 := by
  simpa [Instr.value] using Annotated.value_at graph env 2287 (.add 2268 2286)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2288 (env : ℕ → ℝ) :
    Annotated.value graph env 2288 = Annotated.value graph env 2211 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 2288 (.mul 2211 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2289 (env : ℕ → ℝ) :
    Annotated.value graph env 2289 = Annotated.value graph env 2190 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2289 (.mul 2190 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2290 (env : ℕ → ℝ) :
    Annotated.value graph env 2290 = Annotated.value graph env 2193 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2290 (.mul 2193 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2291 (env : ℕ → ℝ) :
    Annotated.value graph env 2291 = -Annotated.value graph env 2290 := by
  simpa [Instr.value] using Annotated.value_at graph env 2291 (.neg 2290)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2292 (env : ℕ → ℝ) :
    Annotated.value graph env 2292 = Annotated.value graph env 2289 + Annotated.value graph env 2291 := by
  simpa [Instr.value] using Annotated.value_at graph env 2292 (.add 2289 2291)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2293 (env : ℕ → ℝ) :
    Annotated.value graph env 2293 = Annotated.value graph env 2190 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2293 (.mul 2190 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2294 (env : ℕ → ℝ) :
    Annotated.value graph env 2294 = Annotated.value graph env 2193 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2294 (.mul 2193 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2295 (env : ℕ → ℝ) :
    Annotated.value graph env 2295 = Annotated.value graph env 2293 + Annotated.value graph env 2294 := by
  simpa [Instr.value] using Annotated.value_at graph env 2295 (.add 2293 2294)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2296 (env : ℕ → ℝ) :
    Annotated.value graph env 2296 = Annotated.value graph env 2102 * Annotated.value graph env 1853 := by
  simpa [Instr.value] using Annotated.value_at graph env 2296 (.mul 2102 1853)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2297 (env : ℕ → ℝ) :
    Annotated.value graph env 2297 = Annotated.value graph env 2105 * Annotated.value graph env 2276 := by
  simpa [Instr.value] using Annotated.value_at graph env 2297 (.mul 2105 2276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2298 (env : ℕ → ℝ) :
    Annotated.value graph env 2298 = -Annotated.value graph env 2297 := by
  simpa [Instr.value] using Annotated.value_at graph env 2298 (.neg 2297)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2299 (env : ℕ → ℝ) :
    Annotated.value graph env 2299 = Annotated.value graph env 2296 + Annotated.value graph env 2298 := by
  simpa [Instr.value] using Annotated.value_at graph env 2299 (.add 2296 2298)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2300 (env : ℕ → ℝ) :
    Annotated.value graph env 2300 = Annotated.value graph env 2102 * Annotated.value graph env 2276 := by
  simpa [Instr.value] using Annotated.value_at graph env 2300 (.mul 2102 2276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2301 (env : ℕ → ℝ) :
    Annotated.value graph env 2301 = Annotated.value graph env 2105 * Annotated.value graph env 1853 := by
  simpa [Instr.value] using Annotated.value_at graph env 2301 (.mul 2105 1853)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2302 (env : ℕ → ℝ) :
    Annotated.value graph env 2302 = Annotated.value graph env 2300 + Annotated.value graph env 2301 := by
  simpa [Instr.value] using Annotated.value_at graph env 2302 (.add 2300 2301)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2303 (env : ℕ → ℝ) :
    Annotated.value graph env 2303 = Annotated.value graph env 2292 + Annotated.value graph env 2299 := by
  simpa [Instr.value] using Annotated.value_at graph env 2303 (.add 2292 2299)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2304 (env : ℕ → ℝ) :
    Annotated.value graph env 2304 = Annotated.value graph env 2295 + Annotated.value graph env 2302 := by
  simpa [Instr.value] using Annotated.value_at graph env 2304 (.add 2295 2302)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2305 (env : ℕ → ℝ) :
    Annotated.value graph env 2305 = Annotated.value graph env 2198 * Annotated.value graph env 2303 := by
  simpa [Instr.value] using Annotated.value_at graph env 2305 (.mul 2198 2303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2306 (env : ℕ → ℝ) :
    Annotated.value graph env 2306 = Annotated.value graph env 2288 + Annotated.value graph env 2305 := by
  simpa [Instr.value] using Annotated.value_at graph env 2306 (.add 2288 2305)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2307 (env : ℕ → ℝ) :
    Annotated.value graph env 2307 = Annotated.value graph env 2220 * Annotated.value graph env 1479 := by
  simpa [Instr.value] using Annotated.value_at graph env 2307 (.mul 2220 1479)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2308 (env : ℕ → ℝ) :
    Annotated.value graph env 2308 = Annotated.value graph env 2082 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2308 (.mul 2082 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2309 (env : ℕ → ℝ) :
    Annotated.value graph env 2309 = Annotated.value graph env 2084 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2309 (.mul 2084 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2310 (env : ℕ → ℝ) :
    Annotated.value graph env 2310 = -Annotated.value graph env 2309 := by
  simpa [Instr.value] using Annotated.value_at graph env 2310 (.neg 2309)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2311 (env : ℕ → ℝ) :
    Annotated.value graph env 2311 = Annotated.value graph env 2308 + Annotated.value graph env 2310 := by
  simpa [Instr.value] using Annotated.value_at graph env 2311 (.add 2308 2310)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2312 (env : ℕ → ℝ) :
    Annotated.value graph env 2312 = Annotated.value graph env 2082 * Annotated.value graph env 2199 := by
  simpa [Instr.value] using Annotated.value_at graph env 2312 (.mul 2082 2199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2313 (env : ℕ → ℝ) :
    Annotated.value graph env 2313 = Annotated.value graph env 2084 * Annotated.value graph env 1699 := by
  simpa [Instr.value] using Annotated.value_at graph env 2313 (.mul 2084 1699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2314 (env : ℕ → ℝ) :
    Annotated.value graph env 2314 = Annotated.value graph env 2312 + Annotated.value graph env 2313 := by
  simpa [Instr.value] using Annotated.value_at graph env 2314 (.add 2312 2313)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2315 (env : ℕ → ℝ) :
    Annotated.value graph env 2315 = Annotated.value graph env 1853 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2315 (.pow 1853 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2316 (env : ℕ → ℝ) :
    Annotated.value graph env 2316 = Annotated.value graph env 1855 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2316 (.pow 1855 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2317 (env : ℕ → ℝ) :
    Annotated.value graph env 2317 = Annotated.value graph env 2315 + Annotated.value graph env 2316 := by
  simpa [Instr.value] using Annotated.value_at graph env 2317 (.add 2315 2316)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2318 (env : ℕ → ℝ) :
    Annotated.value graph env 2318 = Annotated.value graph env 2311 + Annotated.value graph env 2317 := by
  simpa [Instr.value] using Annotated.value_at graph env 2318 (.add 2311 2317)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2319 (env : ℕ → ℝ) :
    Annotated.value graph env 2319 = Annotated.value graph env 2198 * Annotated.value graph env 2318 := by
  simpa [Instr.value] using Annotated.value_at graph env 2319 (.mul 2198 2318)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2320 (env : ℕ → ℝ) :
    Annotated.value graph env 2320 = Annotated.value graph env 2307 + Annotated.value graph env 2319 := by
  simpa [Instr.value] using Annotated.value_at graph env 2320 (.add 2307 2319)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2321 (env : ℕ → ℝ) :
    Annotated.value graph env 2321 = -Annotated.value graph env 2197 := by
  simpa [Instr.value] using Annotated.value_at graph env 2321 (.neg 2197)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2322 (env : ℕ → ℝ) :
    Annotated.value graph env 2322 = Annotated.value graph env 1369 + Annotated.value graph env 2321 := by
  simpa [Instr.value] using Annotated.value_at graph env 2322 (.add 1369 2321)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2323 (env : ℕ → ℝ) :
    Annotated.value graph env 2323 = Annotated.value graph env 1379 * Annotated.value graph env 2215 := by
  simpa [Instr.value] using Annotated.value_at graph env 2323 (.mul 1379 2215)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2324 (env : ℕ → ℝ) :
    Annotated.value graph env 2324 = Annotated.value graph env 1387 * Annotated.value graph env 2207 := by
  simpa [Instr.value] using Annotated.value_at graph env 2324 (.mul 1387 2207)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2325 (env : ℕ → ℝ) :
    Annotated.value graph env 2325 = -Annotated.value graph env 2324 := by
  simpa [Instr.value] using Annotated.value_at graph env 2325 (.neg 2324)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2326 (env : ℕ → ℝ) :
    Annotated.value graph env 2326 = Annotated.value graph env 2323 + Annotated.value graph env 2325 := by
  simpa [Instr.value] using Annotated.value_at graph env 2326 (.add 2323 2325)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2327 (env : ℕ → ℝ) :
    Annotated.value graph env 2327 = -Annotated.value graph env 2207 := by
  simpa [Instr.value] using Annotated.value_at graph env 2327 (.neg 2207)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2328 (env : ℕ → ℝ) :
    Annotated.value graph env 2328 = Annotated.value graph env 1379 + Annotated.value graph env 2327 := by
  simpa [Instr.value] using Annotated.value_at graph env 2328 (.add 1379 2327)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2329 (env : ℕ → ℝ) :
    Annotated.value graph env 2329 = -Annotated.value graph env 2215 := by
  simpa [Instr.value] using Annotated.value_at graph env 2329 (.neg 2215)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2330 (env : ℕ → ℝ) :
    Annotated.value graph env 2330 = Annotated.value graph env 1387 + Annotated.value graph env 2329 := by
  simpa [Instr.value] using Annotated.value_at graph env 2330 (.add 1387 2329)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2331 (env : ℕ → ℝ) :
    Annotated.value graph env 2331 = -Annotated.value graph env 2225 := by
  simpa [Instr.value] using Annotated.value_at graph env 2331 (.neg 2225)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2332 (env : ℕ → ℝ) :
    Annotated.value graph env 2332 = Annotated.value graph env 1409 * Annotated.value graph env 2215 := by
  simpa [Instr.value] using Annotated.value_at graph env 2332 (.mul 1409 2215)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2333 (env : ℕ → ℝ) :
    Annotated.value graph env 2333 = Annotated.value graph env 1379 * Annotated.value graph env 2255 := by
  simpa [Instr.value] using Annotated.value_at graph env 2333 (.mul 1379 2255)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2334 (env : ℕ → ℝ) :
    Annotated.value graph env 2334 = Annotated.value graph env 2332 + Annotated.value graph env 2333 := by
  simpa [Instr.value] using Annotated.value_at graph env 2334 (.add 2332 2333)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2335 (env : ℕ → ℝ) :
    Annotated.value graph env 2335 = Annotated.value graph env 1427 * Annotated.value graph env 2207 := by
  simpa [Instr.value] using Annotated.value_at graph env 2335 (.mul 1427 2207)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2336 (env : ℕ → ℝ) :
    Annotated.value graph env 2336 = -Annotated.value graph env 2335 := by
  simpa [Instr.value] using Annotated.value_at graph env 2336 (.neg 2335)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2337 (env : ℕ → ℝ) :
    Annotated.value graph env 2337 = Annotated.value graph env 2334 + Annotated.value graph env 2336 := by
  simpa [Instr.value] using Annotated.value_at graph env 2337 (.add 2334 2336)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2338 (env : ℕ → ℝ) :
    Annotated.value graph env 2338 = Annotated.value graph env 1387 * Annotated.value graph env 2237 := by
  simpa [Instr.value] using Annotated.value_at graph env 2338 (.mul 1387 2237)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2339 (env : ℕ → ℝ) :
    Annotated.value graph env 2339 = -Annotated.value graph env 2338 := by
  simpa [Instr.value] using Annotated.value_at graph env 2339 (.neg 2338)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2340 (env : ℕ → ℝ) :
    Annotated.value graph env 2340 = Annotated.value graph env 2337 + Annotated.value graph env 2339 := by
  simpa [Instr.value] using Annotated.value_at graph env 2340 (.add 2337 2339)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2341 (env : ℕ → ℝ) :
    Annotated.value graph env 2341 = Annotated.value graph env 1427 * Annotated.value graph env 2215 := by
  simpa [Instr.value] using Annotated.value_at graph env 2341 (.mul 1427 2215)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2342 (env : ℕ → ℝ) :
    Annotated.value graph env 2342 = Annotated.value graph env 1379 * Annotated.value graph env 2267 := by
  simpa [Instr.value] using Annotated.value_at graph env 2342 (.mul 1379 2267)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2343 (env : ℕ → ℝ) :
    Annotated.value graph env 2343 = Annotated.value graph env 2341 + Annotated.value graph env 2342 := by
  simpa [Instr.value] using Annotated.value_at graph env 2343 (.add 2341 2342)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2344 (env : ℕ → ℝ) :
    Annotated.value graph env 2344 = Annotated.value graph env 1439 * Annotated.value graph env 2207 := by
  simpa [Instr.value] using Annotated.value_at graph env 2344 (.mul 1439 2207)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2345 (env : ℕ → ℝ) :
    Annotated.value graph env 2345 = -Annotated.value graph env 2344 := by
  simpa [Instr.value] using Annotated.value_at graph env 2345 (.neg 2344)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2346 (env : ℕ → ℝ) :
    Annotated.value graph env 2346 = Annotated.value graph env 2343 + Annotated.value graph env 2345 := by
  simpa [Instr.value] using Annotated.value_at graph env 2346 (.add 2343 2345)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2347 (env : ℕ → ℝ) :
    Annotated.value graph env 2347 = Annotated.value graph env 1387 * Annotated.value graph env 2255 := by
  simpa [Instr.value] using Annotated.value_at graph env 2347 (.mul 1387 2255)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2348 (env : ℕ → ℝ) :
    Annotated.value graph env 2348 = -Annotated.value graph env 2347 := by
  simpa [Instr.value] using Annotated.value_at graph env 2348 (.neg 2347)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2349 (env : ℕ → ℝ) :
    Annotated.value graph env 2349 = Annotated.value graph env 2346 + Annotated.value graph env 2348 := by
  simpa [Instr.value] using Annotated.value_at graph env 2349 (.add 2346 2348)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2350 (env : ℕ → ℝ) :
    Annotated.value graph env 2350 = Annotated.value graph env 1379 * Annotated.value graph env 2306 := by
  simpa [Instr.value] using Annotated.value_at graph env 2350 (.mul 1379 2306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2351 (env : ℕ → ℝ) :
    Annotated.value graph env 2351 = Annotated.value graph env 1387 * Annotated.value graph env 2287 := by
  simpa [Instr.value] using Annotated.value_at graph env 2351 (.mul 1387 2287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2352 (env : ℕ → ℝ) :
    Annotated.value graph env 2352 = -Annotated.value graph env 2351 := by
  simpa [Instr.value] using Annotated.value_at graph env 2352 (.neg 2351)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2353 (env : ℕ → ℝ) :
    Annotated.value graph env 2353 = Annotated.value graph env 2350 + Annotated.value graph env 2352 := by
  simpa [Instr.value] using Annotated.value_at graph env 2353 (.add 2350 2352)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2354 (env : ℕ → ℝ) :
    Annotated.value graph env 2354 = ((-17829705493) : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2354 (.integer (-17829705493))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2355 (env : ℕ → ℝ) :
    Annotated.value graph env 2355 = (250000000000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2355 (.integer 250000000000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2356 (env : ℕ → ℝ) :
    Annotated.value graph env 2356 = 1 / Annotated.value graph env 2355 := by
  simpa [Instr.value] using Annotated.value_at graph env 2356 (.inv 2355 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2357 (env : ℕ → ℝ) :
    Annotated.value graph env 2357 = Annotated.value graph env 2354 * Annotated.value graph env 2356 := by
  simpa [Instr.value] using Annotated.value_at graph env 2357 (.mul 2354 2356)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2358 (env : ℕ → ℝ) :
    Annotated.value graph env 2358 = Annotated.value graph env 2225 * Annotated.value graph env 2357 := by
  simpa [Instr.value] using Annotated.value_at graph env 2358 (.mul 2225 2357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2359 (env : ℕ → ℝ) :
    Annotated.value graph env 2359 = Annotated.value graph env 2358 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2359 (.add 2358 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2360 (env : ℕ → ℝ) :
    Annotated.value graph env 2360 = (48725731863 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2360 (.integer 48725731863)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2361 (env : ℕ → ℝ) :
    Annotated.value graph env 2361 = (500000000000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2361 (.integer 500000000000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2362 (env : ℕ → ℝ) :
    Annotated.value graph env 2362 = 1 / Annotated.value graph env 2361 := by
  simpa [Instr.value] using Annotated.value_at graph env 2362 (.inv 2361 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2363 (env : ℕ → ℝ) :
    Annotated.value graph env 2363 = Annotated.value graph env 2360 * Annotated.value graph env 2362 := by
  simpa [Instr.value] using Annotated.value_at graph env 2363 (.mul 2360 2362)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2364 (env : ℕ → ℝ) :
    Annotated.value graph env 2364 = Annotated.value graph env 2322 * Annotated.value graph env 2363 := by
  simpa [Instr.value] using Annotated.value_at graph env 2364 (.mul 2322 2363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2365 (env : ℕ → ℝ) :
    Annotated.value graph env 2365 = Annotated.value graph env 2359 + Annotated.value graph env 2364 := by
  simpa [Instr.value] using Annotated.value_at graph env 2365 (.add 2359 2364)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2366 (env : ℕ → ℝ) :
    Annotated.value graph env 2366 = ((-2023530327) : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2366 (.integer (-2023530327))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2367 (env : ℕ → ℝ) :
    Annotated.value graph env 2367 = Annotated.value graph env 2366 * Annotated.value graph env 2356 := by
  simpa [Instr.value] using Annotated.value_at graph env 2367 (.mul 2366 2356)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2368 (env : ℕ → ℝ) :
    Annotated.value graph env 2368 = Annotated.value graph env 2326 * Annotated.value graph env 2367 := by
  simpa [Instr.value] using Annotated.value_at graph env 2368 (.mul 2326 2367)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2369 (env : ℕ → ℝ) :
    Annotated.value graph env 2369 = Annotated.value graph env 2365 + Annotated.value graph env 2368 := by
  simpa [Instr.value] using Annotated.value_at graph env 2369 (.add 2365 2368)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2370 (env : ℕ → ℝ) :
    Annotated.value graph env 2370 = ((-38656117231) : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2370 (.integer (-38656117231))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2371 (env : ℕ → ℝ) :
    Annotated.value graph env 2371 = (1000000000000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2371 (.integer 1000000000000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2372 (env : ℕ → ℝ) :
    Annotated.value graph env 2372 = 1 / Annotated.value graph env 2371 := by
  simpa [Instr.value] using Annotated.value_at graph env 2372 (.inv 2371 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2373 (env : ℕ → ℝ) :
    Annotated.value graph env 2373 = Annotated.value graph env 2370 * Annotated.value graph env 2372 := by
  simpa [Instr.value] using Annotated.value_at graph env 2373 (.mul 2370 2372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2374 (env : ℕ → ℝ) :
    Annotated.value graph env 2374 = Annotated.value graph env 2225 * Annotated.value graph env 2373 := by
  simpa [Instr.value] using Annotated.value_at graph env 2374 (.mul 2225 2373)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2375 (env : ℕ → ℝ) :
    Annotated.value graph env 2375 = Annotated.value graph env 2374 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2375 (.add 2374 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2376 (env : ℕ → ℝ) :
    Annotated.value graph env 2376 = (275936830247 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2376 (.integer 275936830247)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2377 (env : ℕ → ℝ) :
    Annotated.value graph env 2377 = Annotated.value graph env 2376 * Annotated.value graph env 2372 := by
  simpa [Instr.value] using Annotated.value_at graph env 2377 (.mul 2376 2372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2378 (env : ℕ → ℝ) :
    Annotated.value graph env 2378 = Annotated.value graph env 2322 * Annotated.value graph env 2377 := by
  simpa [Instr.value] using Annotated.value_at graph env 2378 (.mul 2322 2377)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2379 (env : ℕ → ℝ) :
    Annotated.value graph env 2379 = Annotated.value graph env 2375 + Annotated.value graph env 2378 := by
  simpa [Instr.value] using Annotated.value_at graph env 2379 (.add 2375 2378)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2380 (env : ℕ → ℝ) :
    Annotated.value graph env 2380 = ((-4387163073) : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2380 (.integer (-4387163073))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2381 (env : ℕ → ℝ) :
    Annotated.value graph env 2381 = Annotated.value graph env 2380 * Annotated.value graph env 2372 := by
  simpa [Instr.value] using Annotated.value_at graph env 2381 (.mul 2380 2372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2382 (env : ℕ → ℝ) :
    Annotated.value graph env 2382 = Annotated.value graph env 2326 * Annotated.value graph env 2381 := by
  simpa [Instr.value] using Annotated.value_at graph env 2382 (.mul 2326 2381)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2383 (env : ℕ → ℝ) :
    Annotated.value graph env 2383 = Annotated.value graph env 2379 + Annotated.value graph env 2382 := by
  simpa [Instr.value] using Annotated.value_at graph env 2383 (.add 2379 2382)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2384 (env : ℕ → ℝ) :
    Annotated.value graph env 2384 = (835173041 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2384 (.integer 835173041)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2385 (env : ℕ → ℝ) :
    Annotated.value graph env 2385 = (125000000000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2385 (.integer 125000000000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2386 (env : ℕ → ℝ) :
    Annotated.value graph env 2386 = 1 / Annotated.value graph env 2385 := by
  simpa [Instr.value] using Annotated.value_at graph env 2386 (.inv 2385 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2387 (env : ℕ → ℝ) :
    Annotated.value graph env 2387 = Annotated.value graph env 2384 * Annotated.value graph env 2386 := by
  simpa [Instr.value] using Annotated.value_at graph env 2387 (.mul 2384 2386)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2388 (env : ℕ → ℝ) :
    Annotated.value graph env 2388 = Annotated.value graph env 2225 * Annotated.value graph env 2387 := by
  simpa [Instr.value] using Annotated.value_at graph env 2388 (.mul 2225 2387)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2389 (env : ℕ → ℝ) :
    Annotated.value graph env 2389 = Annotated.value graph env 2388 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2389 (.add 2388 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2390 (env : ℕ → ℝ) :
    Annotated.value graph env 2390 = ((-36843213117) : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2390 (.integer (-36843213117))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2391 (env : ℕ → ℝ) :
    Annotated.value graph env 2391 = Annotated.value graph env 2390 * Annotated.value graph env 2372 := by
  simpa [Instr.value] using Annotated.value_at graph env 2391 (.mul 2390 2372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2392 (env : ℕ → ℝ) :
    Annotated.value graph env 2392 = Annotated.value graph env 2322 * Annotated.value graph env 2391 := by
  simpa [Instr.value] using Annotated.value_at graph env 2392 (.mul 2322 2391)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2393 (env : ℕ → ℝ) :
    Annotated.value graph env 2393 = Annotated.value graph env 2389 + Annotated.value graph env 2392 := by
  simpa [Instr.value] using Annotated.value_at graph env 2393 (.add 2389 2392)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2394 (env : ℕ → ℝ) :
    Annotated.value graph env 2394 = (5602096937 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2394 (.integer 5602096937)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2395 (env : ℕ → ℝ) :
    Annotated.value graph env 2395 = Annotated.value graph env 2394 * Annotated.value graph env 2356 := by
  simpa [Instr.value] using Annotated.value_at graph env 2395 (.mul 2394 2356)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2396 (env : ℕ → ℝ) :
    Annotated.value graph env 2396 = Annotated.value graph env 2326 * Annotated.value graph env 2395 := by
  simpa [Instr.value] using Annotated.value_at graph env 2396 (.mul 2326 2395)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2397 (env : ℕ → ℝ) :
    Annotated.value graph env 2397 = Annotated.value graph env 2393 + Annotated.value graph env 2396 := by
  simpa [Instr.value] using Annotated.value_at graph env 2397 (.add 2393 2396)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2398 (env : ℕ → ℝ) :
    Annotated.value graph env 2398 = Annotated.value graph env 2287 * Annotated.value graph env 2357 := by
  simpa [Instr.value] using Annotated.value_at graph env 2398 (.mul 2287 2357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2399 (env : ℕ → ℝ) :
    Annotated.value graph env 2399 = Annotated.value graph env 2398 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2399 (.add 2398 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2400 (env : ℕ → ℝ) :
    Annotated.value graph env 2400 = Annotated.value graph env 2328 * Annotated.value graph env 2363 := by
  simpa [Instr.value] using Annotated.value_at graph env 2400 (.mul 2328 2363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2401 (env : ℕ → ℝ) :
    Annotated.value graph env 2401 = Annotated.value graph env 2399 + Annotated.value graph env 2400 := by
  simpa [Instr.value] using Annotated.value_at graph env 2401 (.add 2399 2400)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2402 (env : ℕ → ℝ) :
    Annotated.value graph env 2402 = Annotated.value graph env 2340 * Annotated.value graph env 2367 := by
  simpa [Instr.value] using Annotated.value_at graph env 2402 (.mul 2340 2367)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2403 (env : ℕ → ℝ) :
    Annotated.value graph env 2403 = Annotated.value graph env 2401 + Annotated.value graph env 2402 := by
  simpa [Instr.value] using Annotated.value_at graph env 2403 (.add 2401 2402)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2404 (env : ℕ → ℝ) :
    Annotated.value graph env 2404 = -Annotated.value graph env 2403 := by
  simpa [Instr.value] using Annotated.value_at graph env 2404 (.neg 2403)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2405 (env : ℕ → ℝ) :
    Annotated.value graph env 2405 = Annotated.value graph env 3 + Annotated.value graph env 2404 := by
  simpa [Instr.value] using Annotated.value_at graph env 2405 (.add 3 2404)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2406 (env : ℕ → ℝ) :
    Annotated.value graph env 2406 = Annotated.value graph env 2306 * Annotated.value graph env 2357 := by
  simpa [Instr.value] using Annotated.value_at graph env 2406 (.mul 2306 2357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2407 (env : ℕ → ℝ) :
    Annotated.value graph env 2407 = Annotated.value graph env 2406 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2407 (.add 2406 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2408 (env : ℕ → ℝ) :
    Annotated.value graph env 2408 = Annotated.value graph env 2330 * Annotated.value graph env 2363 := by
  simpa [Instr.value] using Annotated.value_at graph env 2408 (.mul 2330 2363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2409 (env : ℕ → ℝ) :
    Annotated.value graph env 2409 = Annotated.value graph env 2407 + Annotated.value graph env 2408 := by
  simpa [Instr.value] using Annotated.value_at graph env 2409 (.add 2407 2408)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2410 (env : ℕ → ℝ) :
    Annotated.value graph env 2410 = Annotated.value graph env 2349 * Annotated.value graph env 2367 := by
  simpa [Instr.value] using Annotated.value_at graph env 2410 (.mul 2349 2367)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2411 (env : ℕ → ℝ) :
    Annotated.value graph env 2411 = Annotated.value graph env 2409 + Annotated.value graph env 2410 := by
  simpa [Instr.value] using Annotated.value_at graph env 2411 (.add 2409 2410)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2412 (env : ℕ → ℝ) :
    Annotated.value graph env 2412 = -Annotated.value graph env 2411 := by
  simpa [Instr.value] using Annotated.value_at graph env 2412 (.neg 2411)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2413 (env : ℕ → ℝ) :
    Annotated.value graph env 2413 = Annotated.value graph env 4 + Annotated.value graph env 2412 := by
  simpa [Instr.value] using Annotated.value_at graph env 2413 (.add 4 2412)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2414 (env : ℕ → ℝ) :
    Annotated.value graph env 2414 = Annotated.value graph env 2320 * Annotated.value graph env 2357 := by
  simpa [Instr.value] using Annotated.value_at graph env 2414 (.mul 2320 2357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2415 (env : ℕ → ℝ) :
    Annotated.value graph env 2415 = Annotated.value graph env 2414 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2415 (.add 2414 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2416 (env : ℕ → ℝ) :
    Annotated.value graph env 2416 = Annotated.value graph env 2331 * Annotated.value graph env 2363 := by
  simpa [Instr.value] using Annotated.value_at graph env 2416 (.mul 2331 2363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2417 (env : ℕ → ℝ) :
    Annotated.value graph env 2417 = Annotated.value graph env 2415 + Annotated.value graph env 2416 := by
  simpa [Instr.value] using Annotated.value_at graph env 2417 (.add 2415 2416)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2418 (env : ℕ → ℝ) :
    Annotated.value graph env 2418 = Annotated.value graph env 2353 * Annotated.value graph env 2367 := by
  simpa [Instr.value] using Annotated.value_at graph env 2418 (.mul 2353 2367)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2419 (env : ℕ → ℝ) :
    Annotated.value graph env 2419 = Annotated.value graph env 2417 + Annotated.value graph env 2418 := by
  simpa [Instr.value] using Annotated.value_at graph env 2419 (.add 2417 2418)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2420 (env : ℕ → ℝ) :
    Annotated.value graph env 2420 = -Annotated.value graph env 2419 := by
  simpa [Instr.value] using Annotated.value_at graph env 2420 (.neg 2419)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2421 (env : ℕ → ℝ) :
    Annotated.value graph env 2421 = Annotated.value graph env 4 + Annotated.value graph env 2420 := by
  simpa [Instr.value] using Annotated.value_at graph env 2421 (.add 4 2420)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2422 (env : ℕ → ℝ) :
    Annotated.value graph env 2422 = Annotated.value graph env 2287 * Annotated.value graph env 2373 := by
  simpa [Instr.value] using Annotated.value_at graph env 2422 (.mul 2287 2373)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2423 (env : ℕ → ℝ) :
    Annotated.value graph env 2423 = Annotated.value graph env 2422 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2423 (.add 2422 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2424 (env : ℕ → ℝ) :
    Annotated.value graph env 2424 = Annotated.value graph env 2328 * Annotated.value graph env 2377 := by
  simpa [Instr.value] using Annotated.value_at graph env 2424 (.mul 2328 2377)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2425 (env : ℕ → ℝ) :
    Annotated.value graph env 2425 = Annotated.value graph env 2423 + Annotated.value graph env 2424 := by
  simpa [Instr.value] using Annotated.value_at graph env 2425 (.add 2423 2424)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2426 (env : ℕ → ℝ) :
    Annotated.value graph env 2426 = Annotated.value graph env 2340 * Annotated.value graph env 2381 := by
  simpa [Instr.value] using Annotated.value_at graph env 2426 (.mul 2340 2381)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2427 (env : ℕ → ℝ) :
    Annotated.value graph env 2427 = Annotated.value graph env 2425 + Annotated.value graph env 2426 := by
  simpa [Instr.value] using Annotated.value_at graph env 2427 (.add 2425 2426)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2428 (env : ℕ → ℝ) :
    Annotated.value graph env 2428 = -Annotated.value graph env 2427 := by
  simpa [Instr.value] using Annotated.value_at graph env 2428 (.neg 2427)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2429 (env : ℕ → ℝ) :
    Annotated.value graph env 2429 = Annotated.value graph env 4 + Annotated.value graph env 2428 := by
  simpa [Instr.value] using Annotated.value_at graph env 2429 (.add 4 2428)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2430 (env : ℕ → ℝ) :
    Annotated.value graph env 2430 = Annotated.value graph env 2306 * Annotated.value graph env 2373 := by
  simpa [Instr.value] using Annotated.value_at graph env 2430 (.mul 2306 2373)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2431 (env : ℕ → ℝ) :
    Annotated.value graph env 2431 = Annotated.value graph env 2430 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2431 (.add 2430 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2432 (env : ℕ → ℝ) :
    Annotated.value graph env 2432 = Annotated.value graph env 2330 * Annotated.value graph env 2377 := by
  simpa [Instr.value] using Annotated.value_at graph env 2432 (.mul 2330 2377)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2433 (env : ℕ → ℝ) :
    Annotated.value graph env 2433 = Annotated.value graph env 2431 + Annotated.value graph env 2432 := by
  simpa [Instr.value] using Annotated.value_at graph env 2433 (.add 2431 2432)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2434 (env : ℕ → ℝ) :
    Annotated.value graph env 2434 = Annotated.value graph env 2349 * Annotated.value graph env 2381 := by
  simpa [Instr.value] using Annotated.value_at graph env 2434 (.mul 2349 2381)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2435 (env : ℕ → ℝ) :
    Annotated.value graph env 2435 = Annotated.value graph env 2433 + Annotated.value graph env 2434 := by
  simpa [Instr.value] using Annotated.value_at graph env 2435 (.add 2433 2434)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2436 (env : ℕ → ℝ) :
    Annotated.value graph env 2436 = -Annotated.value graph env 2435 := by
  simpa [Instr.value] using Annotated.value_at graph env 2436 (.neg 2435)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2437 (env : ℕ → ℝ) :
    Annotated.value graph env 2437 = Annotated.value graph env 3 + Annotated.value graph env 2436 := by
  simpa [Instr.value] using Annotated.value_at graph env 2437 (.add 3 2436)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2438 (env : ℕ → ℝ) :
    Annotated.value graph env 2438 = Annotated.value graph env 2320 * Annotated.value graph env 2373 := by
  simpa [Instr.value] using Annotated.value_at graph env 2438 (.mul 2320 2373)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2439 (env : ℕ → ℝ) :
    Annotated.value graph env 2439 = Annotated.value graph env 2438 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2439 (.add 2438 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2440 (env : ℕ → ℝ) :
    Annotated.value graph env 2440 = Annotated.value graph env 2331 * Annotated.value graph env 2377 := by
  simpa [Instr.value] using Annotated.value_at graph env 2440 (.mul 2331 2377)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2441 (env : ℕ → ℝ) :
    Annotated.value graph env 2441 = Annotated.value graph env 2439 + Annotated.value graph env 2440 := by
  simpa [Instr.value] using Annotated.value_at graph env 2441 (.add 2439 2440)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2442 (env : ℕ → ℝ) :
    Annotated.value graph env 2442 = Annotated.value graph env 2353 * Annotated.value graph env 2381 := by
  simpa [Instr.value] using Annotated.value_at graph env 2442 (.mul 2353 2381)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2443 (env : ℕ → ℝ) :
    Annotated.value graph env 2443 = Annotated.value graph env 2441 + Annotated.value graph env 2442 := by
  simpa [Instr.value] using Annotated.value_at graph env 2443 (.add 2441 2442)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2444 (env : ℕ → ℝ) :
    Annotated.value graph env 2444 = -Annotated.value graph env 2443 := by
  simpa [Instr.value] using Annotated.value_at graph env 2444 (.neg 2443)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2445 (env : ℕ → ℝ) :
    Annotated.value graph env 2445 = Annotated.value graph env 4 + Annotated.value graph env 2444 := by
  simpa [Instr.value] using Annotated.value_at graph env 2445 (.add 4 2444)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2446 (env : ℕ → ℝ) :
    Annotated.value graph env 2446 = Annotated.value graph env 2287 * Annotated.value graph env 2387 := by
  simpa [Instr.value] using Annotated.value_at graph env 2446 (.mul 2287 2387)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2447 (env : ℕ → ℝ) :
    Annotated.value graph env 2447 = Annotated.value graph env 2446 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2447 (.add 2446 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2448 (env : ℕ → ℝ) :
    Annotated.value graph env 2448 = Annotated.value graph env 2328 * Annotated.value graph env 2391 := by
  simpa [Instr.value] using Annotated.value_at graph env 2448 (.mul 2328 2391)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2449 (env : ℕ → ℝ) :
    Annotated.value graph env 2449 = Annotated.value graph env 2447 + Annotated.value graph env 2448 := by
  simpa [Instr.value] using Annotated.value_at graph env 2449 (.add 2447 2448)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2450 (env : ℕ → ℝ) :
    Annotated.value graph env 2450 = Annotated.value graph env 2340 * Annotated.value graph env 2395 := by
  simpa [Instr.value] using Annotated.value_at graph env 2450 (.mul 2340 2395)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2451 (env : ℕ → ℝ) :
    Annotated.value graph env 2451 = Annotated.value graph env 2449 + Annotated.value graph env 2450 := by
  simpa [Instr.value] using Annotated.value_at graph env 2451 (.add 2449 2450)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2452 (env : ℕ → ℝ) :
    Annotated.value graph env 2452 = -Annotated.value graph env 2451 := by
  simpa [Instr.value] using Annotated.value_at graph env 2452 (.neg 2451)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2453 (env : ℕ → ℝ) :
    Annotated.value graph env 2453 = Annotated.value graph env 4 + Annotated.value graph env 2452 := by
  simpa [Instr.value] using Annotated.value_at graph env 2453 (.add 4 2452)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2454 (env : ℕ → ℝ) :
    Annotated.value graph env 2454 = Annotated.value graph env 2306 * Annotated.value graph env 2387 := by
  simpa [Instr.value] using Annotated.value_at graph env 2454 (.mul 2306 2387)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2455 (env : ℕ → ℝ) :
    Annotated.value graph env 2455 = Annotated.value graph env 2454 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2455 (.add 2454 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2456 (env : ℕ → ℝ) :
    Annotated.value graph env 2456 = Annotated.value graph env 2330 * Annotated.value graph env 2391 := by
  simpa [Instr.value] using Annotated.value_at graph env 2456 (.mul 2330 2391)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2457 (env : ℕ → ℝ) :
    Annotated.value graph env 2457 = Annotated.value graph env 2455 + Annotated.value graph env 2456 := by
  simpa [Instr.value] using Annotated.value_at graph env 2457 (.add 2455 2456)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2458 (env : ℕ → ℝ) :
    Annotated.value graph env 2458 = Annotated.value graph env 2349 * Annotated.value graph env 2395 := by
  simpa [Instr.value] using Annotated.value_at graph env 2458 (.mul 2349 2395)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2459 (env : ℕ → ℝ) :
    Annotated.value graph env 2459 = Annotated.value graph env 2457 + Annotated.value graph env 2458 := by
  simpa [Instr.value] using Annotated.value_at graph env 2459 (.add 2457 2458)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2460 (env : ℕ → ℝ) :
    Annotated.value graph env 2460 = -Annotated.value graph env 2459 := by
  simpa [Instr.value] using Annotated.value_at graph env 2460 (.neg 2459)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2461 (env : ℕ → ℝ) :
    Annotated.value graph env 2461 = Annotated.value graph env 4 + Annotated.value graph env 2460 := by
  simpa [Instr.value] using Annotated.value_at graph env 2461 (.add 4 2460)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2462 (env : ℕ → ℝ) :
    Annotated.value graph env 2462 = Annotated.value graph env 2320 * Annotated.value graph env 2387 := by
  simpa [Instr.value] using Annotated.value_at graph env 2462 (.mul 2320 2387)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2463 (env : ℕ → ℝ) :
    Annotated.value graph env 2463 = Annotated.value graph env 2462 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 2463 (.add 2462 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2464 (env : ℕ → ℝ) :
    Annotated.value graph env 2464 = Annotated.value graph env 2331 * Annotated.value graph env 2391 := by
  simpa [Instr.value] using Annotated.value_at graph env 2464 (.mul 2331 2391)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2465 (env : ℕ → ℝ) :
    Annotated.value graph env 2465 = Annotated.value graph env 2463 + Annotated.value graph env 2464 := by
  simpa [Instr.value] using Annotated.value_at graph env 2465 (.add 2463 2464)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2466 (env : ℕ → ℝ) :
    Annotated.value graph env 2466 = Annotated.value graph env 2353 * Annotated.value graph env 2395 := by
  simpa [Instr.value] using Annotated.value_at graph env 2466 (.mul 2353 2395)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2467 (env : ℕ → ℝ) :
    Annotated.value graph env 2467 = Annotated.value graph env 2465 + Annotated.value graph env 2466 := by
  simpa [Instr.value] using Annotated.value_at graph env 2467 (.add 2465 2466)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2468 (env : ℕ → ℝ) :
    Annotated.value graph env 2468 = -Annotated.value graph env 2467 := by
  simpa [Instr.value] using Annotated.value_at graph env 2468 (.neg 2467)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2469 (env : ℕ → ℝ) :
    Annotated.value graph env 2469 = Annotated.value graph env 3 + Annotated.value graph env 2468 := by
  simpa [Instr.value] using Annotated.value_at graph env 2469 (.add 3 2468)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2470 (env : ℕ → ℝ) :
    Annotated.value graph env 2470 = (100000000000000000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2470 (.integer 100000000000000000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2471 (env : ℕ → ℝ) :
    Annotated.value graph env 2471 = 1 / Annotated.value graph env 2470 := by
  simpa [Instr.value] using Annotated.value_at graph env 2471 (.inv 2470 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2472 (env : ℕ → ℝ) :
    Annotated.value graph env 2472 = Annotated.value graph env 3 * Annotated.value graph env 2471 := by
  simpa [Instr.value] using Annotated.value_at graph env 2472 (.mul 3 2471)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2473 (env : ℕ → ℝ) :
    Annotated.value graph env 2473 = -Annotated.value graph env 2369 := by
  simpa [Instr.value] using Annotated.value_at graph env 2473 (.neg 2369)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2474 (env : ℕ → ℝ) :
    Annotated.value graph env 2474 = Annotated.value graph env 2472 + Annotated.value graph env 2473 := by
  simpa [Instr.value] using Annotated.value_at graph env 2474 (.add 2472 2473)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2475 (env : ℕ → ℝ) :
    Annotated.value graph env 2475 = Annotated.value graph env 2369 + Annotated.value graph env 2472 := by
  simpa [Instr.value] using Annotated.value_at graph env 2475 (.add 2369 2472)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2476 (env : ℕ → ℝ) :
    Annotated.value graph env 2476 = -Annotated.value graph env 2383 := by
  simpa [Instr.value] using Annotated.value_at graph env 2476 (.neg 2383)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2477 (env : ℕ → ℝ) :
    Annotated.value graph env 2477 = Annotated.value graph env 2472 + Annotated.value graph env 2476 := by
  simpa [Instr.value] using Annotated.value_at graph env 2477 (.add 2472 2476)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2478 (env : ℕ → ℝ) :
    Annotated.value graph env 2478 = Annotated.value graph env 2383 + Annotated.value graph env 2472 := by
  simpa [Instr.value] using Annotated.value_at graph env 2478 (.add 2383 2472)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2479 (env : ℕ → ℝ) :
    Annotated.value graph env 2479 = -Annotated.value graph env 2397 := by
  simpa [Instr.value] using Annotated.value_at graph env 2479 (.neg 2397)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2480 (env : ℕ → ℝ) :
    Annotated.value graph env 2480 = Annotated.value graph env 2472 + Annotated.value graph env 2479 := by
  simpa [Instr.value] using Annotated.value_at graph env 2480 (.add 2472 2479)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2481 (env : ℕ → ℝ) :
    Annotated.value graph env 2481 = Annotated.value graph env 2397 + Annotated.value graph env 2472 := by
  simpa [Instr.value] using Annotated.value_at graph env 2481 (.add 2397 2472)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2482 (env : ℕ → ℝ) :
    Annotated.value graph env 2482 = (30000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2482 (.integer 30000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2483 (env : ℕ → ℝ) :
    Annotated.value graph env 2483 = 1 / Annotated.value graph env 2482 := by
  simpa [Instr.value] using Annotated.value_at graph env 2483 (.inv 2482 8)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2484 (env : ℕ → ℝ) :
    Annotated.value graph env 2484 = Annotated.value graph env 3 * Annotated.value graph env 2483 := by
  simpa [Instr.value] using Annotated.value_at graph env 2484 (.mul 3 2483)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2485 (env : ℕ → ℝ) :
    Annotated.value graph env 2485 = -Annotated.value graph env 2405 := by
  simpa [Instr.value] using Annotated.value_at graph env 2485 (.neg 2405)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2486 (env : ℕ → ℝ) :
    Annotated.value graph env 2486 = Annotated.value graph env 2484 + Annotated.value graph env 2485 := by
  simpa [Instr.value] using Annotated.value_at graph env 2486 (.add 2484 2485)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2487 (env : ℕ → ℝ) :
    Annotated.value graph env 2487 = Annotated.value graph env 2405 + Annotated.value graph env 2484 := by
  simpa [Instr.value] using Annotated.value_at graph env 2487 (.add 2405 2484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2488 (env : ℕ → ℝ) :
    Annotated.value graph env 2488 = -Annotated.value graph env 2413 := by
  simpa [Instr.value] using Annotated.value_at graph env 2488 (.neg 2413)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2489 (env : ℕ → ℝ) :
    Annotated.value graph env 2489 = Annotated.value graph env 2484 + Annotated.value graph env 2488 := by
  simpa [Instr.value] using Annotated.value_at graph env 2489 (.add 2484 2488)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2490 (env : ℕ → ℝ) :
    Annotated.value graph env 2490 = Annotated.value graph env 2413 + Annotated.value graph env 2484 := by
  simpa [Instr.value] using Annotated.value_at graph env 2490 (.add 2413 2484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2491 (env : ℕ → ℝ) :
    Annotated.value graph env 2491 = -Annotated.value graph env 2421 := by
  simpa [Instr.value] using Annotated.value_at graph env 2491 (.neg 2421)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2492 (env : ℕ → ℝ) :
    Annotated.value graph env 2492 = Annotated.value graph env 2484 + Annotated.value graph env 2491 := by
  simpa [Instr.value] using Annotated.value_at graph env 2492 (.add 2484 2491)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2493 (env : ℕ → ℝ) :
    Annotated.value graph env 2493 = Annotated.value graph env 2421 + Annotated.value graph env 2484 := by
  simpa [Instr.value] using Annotated.value_at graph env 2493 (.add 2421 2484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2494 (env : ℕ → ℝ) :
    Annotated.value graph env 2494 = -Annotated.value graph env 2429 := by
  simpa [Instr.value] using Annotated.value_at graph env 2494 (.neg 2429)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2495 (env : ℕ → ℝ) :
    Annotated.value graph env 2495 = Annotated.value graph env 2484 + Annotated.value graph env 2494 := by
  simpa [Instr.value] using Annotated.value_at graph env 2495 (.add 2484 2494)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2496 (env : ℕ → ℝ) :
    Annotated.value graph env 2496 = Annotated.value graph env 2429 + Annotated.value graph env 2484 := by
  simpa [Instr.value] using Annotated.value_at graph env 2496 (.add 2429 2484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2497 (env : ℕ → ℝ) :
    Annotated.value graph env 2497 = -Annotated.value graph env 2437 := by
  simpa [Instr.value] using Annotated.value_at graph env 2497 (.neg 2437)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2498 (env : ℕ → ℝ) :
    Annotated.value graph env 2498 = Annotated.value graph env 2484 + Annotated.value graph env 2497 := by
  simpa [Instr.value] using Annotated.value_at graph env 2498 (.add 2484 2497)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2499 (env : ℕ → ℝ) :
    Annotated.value graph env 2499 = Annotated.value graph env 2437 + Annotated.value graph env 2484 := by
  simpa [Instr.value] using Annotated.value_at graph env 2499 (.add 2437 2484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2500 (env : ℕ → ℝ) :
    Annotated.value graph env 2500 = -Annotated.value graph env 2445 := by
  simpa [Instr.value] using Annotated.value_at graph env 2500 (.neg 2445)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2501 (env : ℕ → ℝ) :
    Annotated.value graph env 2501 = Annotated.value graph env 2484 + Annotated.value graph env 2500 := by
  simpa [Instr.value] using Annotated.value_at graph env 2501 (.add 2484 2500)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2502 (env : ℕ → ℝ) :
    Annotated.value graph env 2502 = Annotated.value graph env 2445 + Annotated.value graph env 2484 := by
  simpa [Instr.value] using Annotated.value_at graph env 2502 (.add 2445 2484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2503 (env : ℕ → ℝ) :
    Annotated.value graph env 2503 = -Annotated.value graph env 2453 := by
  simpa [Instr.value] using Annotated.value_at graph env 2503 (.neg 2453)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2504 (env : ℕ → ℝ) :
    Annotated.value graph env 2504 = Annotated.value graph env 2484 + Annotated.value graph env 2503 := by
  simpa [Instr.value] using Annotated.value_at graph env 2504 (.add 2484 2503)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2505 (env : ℕ → ℝ) :
    Annotated.value graph env 2505 = Annotated.value graph env 2453 + Annotated.value graph env 2484 := by
  simpa [Instr.value] using Annotated.value_at graph env 2505 (.add 2453 2484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2506 (env : ℕ → ℝ) :
    Annotated.value graph env 2506 = -Annotated.value graph env 2461 := by
  simpa [Instr.value] using Annotated.value_at graph env 2506 (.neg 2461)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2507 (env : ℕ → ℝ) :
    Annotated.value graph env 2507 = Annotated.value graph env 2484 + Annotated.value graph env 2506 := by
  simpa [Instr.value] using Annotated.value_at graph env 2507 (.add 2484 2506)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2508 (env : ℕ → ℝ) :
    Annotated.value graph env 2508 = Annotated.value graph env 2461 + Annotated.value graph env 2484 := by
  simpa [Instr.value] using Annotated.value_at graph env 2508 (.add 2461 2484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2509 (env : ℕ → ℝ) :
    Annotated.value graph env 2509 = -Annotated.value graph env 2469 := by
  simpa [Instr.value] using Annotated.value_at graph env 2509 (.neg 2469)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2510 (env : ℕ → ℝ) :
    Annotated.value graph env 2510 = Annotated.value graph env 2484 + Annotated.value graph env 2509 := by
  simpa [Instr.value] using Annotated.value_at graph env 2510 (.add 2484 2509)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2511 (env : ℕ → ℝ) :
    Annotated.value graph env 2511 = Annotated.value graph env 2469 + Annotated.value graph env 2484 := by
  simpa [Instr.value] using Annotated.value_at graph env 2511 (.add 2469 2484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2512 (env : ℕ → ℝ) :
    Annotated.value graph env 2512 = (7303167357362041 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2512 (.integer 7303167357362041)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2513 (env : ℕ → ℝ) :
    Annotated.value graph env 2513 = (2500000000000000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2513 (.integer 2500000000000000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2514 (env : ℕ → ℝ) :
    Annotated.value graph env 2514 = 1 / Annotated.value graph env 2513 := by
  simpa [Instr.value] using Annotated.value_at graph env 2514 (.inv 2513 9)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2515 (env : ℕ → ℝ) :
    Annotated.value graph env 2515 = Annotated.value graph env 2512 * Annotated.value graph env 2514 := by
  simpa [Instr.value] using Annotated.value_at graph env 2515 (.mul 2512 2514)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2516 (env : ℕ → ℝ) :
    Annotated.value graph env 2516 = -Annotated.value graph env 2515 := by
  simpa [Instr.value] using Annotated.value_at graph env 2516 (.neg 2515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2517 (env : ℕ → ℝ) :
    Annotated.value graph env 2517 = Annotated.value graph env 1369 + Annotated.value graph env 2516 := by
  simpa [Instr.value] using Annotated.value_at graph env 2517 (.add 1369 2516)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2518 (env : ℕ → ℝ) :
    Annotated.value graph env 2518 = (29212669771282449 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2518 (.integer 29212669771282449)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2519 (env : ℕ → ℝ) :
    Annotated.value graph env 2519 = (10000000000000000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2519 (.integer 10000000000000000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2520 (env : ℕ → ℝ) :
    Annotated.value graph env 2520 = 1 / Annotated.value graph env 2519 := by
  simpa [Instr.value] using Annotated.value_at graph env 2520 (.inv 2519 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2521 (env : ℕ → ℝ) :
    Annotated.value graph env 2521 = Annotated.value graph env 2518 * Annotated.value graph env 2520 := by
  simpa [Instr.value] using Annotated.value_at graph env 2521 (.mul 2518 2520)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2522 (env : ℕ → ℝ) :
    Annotated.value graph env 2522 = -Annotated.value graph env 1369 := by
  simpa [Instr.value] using Annotated.value_at graph env 2522 (.neg 1369)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2523 (env : ℕ → ℝ) :
    Annotated.value graph env 2523 = Annotated.value graph env 2521 + Annotated.value graph env 2522 := by
  simpa [Instr.value] using Annotated.value_at graph env 2523 (.add 2521 2522)
    (by decide +kernel)
    (by simp [Instr.refs])

end Erdos513.Certificates.ThetaNewton
