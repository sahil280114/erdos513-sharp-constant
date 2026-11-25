import Erdos513.Certificates.ThetaAngularData

/-! Section 4 angular-sign certificate. These proposed integer enclosures and
graph equations are checked by Lean's kernel; the generator is untrusted.
Original formulas: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaAngular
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
    Annotated.value graph env 6 = -Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 6 (.neg 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_7 (env : ℕ → ℝ) :
    Annotated.value graph env 7 = Annotated.value graph env 5 + Annotated.value graph env 6 := by
  simpa [Instr.value] using Annotated.value_at graph env 7 (.add 5 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_8 (env : ℕ → ℝ) :
    Annotated.value graph env 8 = Annotated.value graph env 5 + Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 8 (.add 5 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_9 (env : ℕ → ℝ) :
    Annotated.value graph env 9 = 1 / Annotated.value graph env 8 := by
  simpa [Instr.value] using Annotated.value_at graph env 9 (.inv 8 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_10 (env : ℕ → ℝ) :
    Annotated.value graph env 10 = Annotated.value graph env 7 * Annotated.value graph env 9 := by
  simpa [Instr.value] using Annotated.value_at graph env 10 (.mul 7 9)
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
    Annotated.value graph env 14 = Annotated.value graph env 10 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 14 (.mul 10 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_15 (env : ℕ → ℝ) :
    Annotated.value graph env 15 = Annotated.value graph env 13 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 15 (.mul 13 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_16 (env : ℕ → ℝ) :
    Annotated.value graph env 16 = -Annotated.value graph env 15 := by
  simpa [Instr.value] using Annotated.value_at graph env 16 (.neg 15)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_17 (env : ℕ → ℝ) :
    Annotated.value graph env 17 = Annotated.value graph env 14 + Annotated.value graph env 16 := by
  simpa [Instr.value] using Annotated.value_at graph env 17 (.add 14 16)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_18 (env : ℕ → ℝ) :
    Annotated.value graph env 18 = Annotated.value graph env 10 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 18 (.mul 10 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_19 (env : ℕ → ℝ) :
    Annotated.value graph env 19 = Annotated.value graph env 13 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 19 (.mul 13 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_20 (env : ℕ → ℝ) :
    Annotated.value graph env 20 = Annotated.value graph env 18 + Annotated.value graph env 19 := by
  simpa [Instr.value] using Annotated.value_at graph env 20 (.add 18 19)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_21 (env : ℕ → ℝ) :
    Annotated.value graph env 21 = Annotated.value graph env 3 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 21 (.mul 3 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_22 (env : ℕ → ℝ) :
    Annotated.value graph env 22 = Annotated.value graph env 4 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 22 (.mul 4 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_23 (env : ℕ → ℝ) :
    Annotated.value graph env 23 = -Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 23 (.neg 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_24 (env : ℕ → ℝ) :
    Annotated.value graph env 24 = Annotated.value graph env 21 + Annotated.value graph env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 24 (.add 21 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_25 (env : ℕ → ℝ) :
    Annotated.value graph env 25 = Annotated.value graph env 3 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 25 (.mul 3 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_26 (env : ℕ → ℝ) :
    Annotated.value graph env 26 = Annotated.value graph env 4 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 26 (.mul 4 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_27 (env : ℕ → ℝ) :
    Annotated.value graph env 27 = Annotated.value graph env 25 + Annotated.value graph env 26 := by
  simpa [Instr.value] using Annotated.value_at graph env 27 (.add 25 26)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_28 (env : ℕ → ℝ) :
    Annotated.value graph env 28 = Annotated.value graph env 24 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 28 (.mul 24 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_29 (env : ℕ → ℝ) :
    Annotated.value graph env 29 = Annotated.value graph env 27 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 29 (.mul 27 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_30 (env : ℕ → ℝ) :
    Annotated.value graph env 30 = -Annotated.value graph env 29 := by
  simpa [Instr.value] using Annotated.value_at graph env 30 (.neg 29)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_31 (env : ℕ → ℝ) :
    Annotated.value graph env 31 = Annotated.value graph env 28 + Annotated.value graph env 30 := by
  simpa [Instr.value] using Annotated.value_at graph env 31 (.add 28 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_32 (env : ℕ → ℝ) :
    Annotated.value graph env 32 = Annotated.value graph env 24 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 32 (.mul 24 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_33 (env : ℕ → ℝ) :
    Annotated.value graph env 33 = Annotated.value graph env 27 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 33 (.mul 27 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_34 (env : ℕ → ℝ) :
    Annotated.value graph env 34 = Annotated.value graph env 32 + Annotated.value graph env 33 := by
  simpa [Instr.value] using Annotated.value_at graph env 34 (.add 32 33)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_35 (env : ℕ → ℝ) :
    Annotated.value graph env 35 = Annotated.value graph env 31 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 35 (.mul 31 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_36 (env : ℕ → ℝ) :
    Annotated.value graph env 36 = Annotated.value graph env 34 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 36 (.mul 34 20)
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
    Annotated.value graph env 39 = Annotated.value graph env 31 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 39 (.mul 31 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_40 (env : ℕ → ℝ) :
    Annotated.value graph env 40 = Annotated.value graph env 34 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 40 (.mul 34 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_41 (env : ℕ → ℝ) :
    Annotated.value graph env 41 = Annotated.value graph env 39 + Annotated.value graph env 40 := by
  simpa [Instr.value] using Annotated.value_at graph env 41 (.add 39 40)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_42 (env : ℕ → ℝ) :
    Annotated.value graph env 42 = Annotated.value graph env 38 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 42 (.mul 38 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_43 (env : ℕ → ℝ) :
    Annotated.value graph env 43 = Annotated.value graph env 41 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 43 (.mul 41 20)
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
    Annotated.value graph env 46 = Annotated.value graph env 38 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 46 (.mul 38 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_47 (env : ℕ → ℝ) :
    Annotated.value graph env 47 = Annotated.value graph env 41 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 47 (.mul 41 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_48 (env : ℕ → ℝ) :
    Annotated.value graph env 48 = Annotated.value graph env 46 + Annotated.value graph env 47 := by
  simpa [Instr.value] using Annotated.value_at graph env 48 (.add 46 47)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_49 (env : ℕ → ℝ) :
    Annotated.value graph env 49 = Annotated.value graph env 45 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 49 (.mul 45 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_50 (env : ℕ → ℝ) :
    Annotated.value graph env 50 = Annotated.value graph env 48 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 50 (.mul 48 20)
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
    Annotated.value graph env 53 = Annotated.value graph env 45 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 53 (.mul 45 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_54 (env : ℕ → ℝ) :
    Annotated.value graph env 54 = Annotated.value graph env 48 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 54 (.mul 48 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_55 (env : ℕ → ℝ) :
    Annotated.value graph env 55 = Annotated.value graph env 53 + Annotated.value graph env 54 := by
  simpa [Instr.value] using Annotated.value_at graph env 55 (.add 53 54)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_56 (env : ℕ → ℝ) :
    Annotated.value graph env 56 = Annotated.value graph env 52 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 56 (.mul 52 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_57 (env : ℕ → ℝ) :
    Annotated.value graph env 57 = Annotated.value graph env 55 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 57 (.mul 55 20)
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
    Annotated.value graph env 60 = Annotated.value graph env 52 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 60 (.mul 52 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_61 (env : ℕ → ℝ) :
    Annotated.value graph env 61 = Annotated.value graph env 55 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 61 (.mul 55 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_62 (env : ℕ → ℝ) :
    Annotated.value graph env 62 = Annotated.value graph env 60 + Annotated.value graph env 61 := by
  simpa [Instr.value] using Annotated.value_at graph env 62 (.add 60 61)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_63 (env : ℕ → ℝ) :
    Annotated.value graph env 63 = Annotated.value graph env 59 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 63 (.mul 59 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_64 (env : ℕ → ℝ) :
    Annotated.value graph env 64 = Annotated.value graph env 62 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 64 (.mul 62 20)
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
    Annotated.value graph env 67 = Annotated.value graph env 59 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 67 (.mul 59 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_68 (env : ℕ → ℝ) :
    Annotated.value graph env 68 = Annotated.value graph env 62 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 68 (.mul 62 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_69 (env : ℕ → ℝ) :
    Annotated.value graph env 69 = Annotated.value graph env 67 + Annotated.value graph env 68 := by
  simpa [Instr.value] using Annotated.value_at graph env 69 (.add 67 68)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_70 (env : ℕ → ℝ) :
    Annotated.value graph env 70 = Annotated.value graph env 66 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 70 (.mul 66 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_71 (env : ℕ → ℝ) :
    Annotated.value graph env 71 = Annotated.value graph env 69 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 71 (.mul 69 20)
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
    Annotated.value graph env 74 = Annotated.value graph env 66 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 74 (.mul 66 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_75 (env : ℕ → ℝ) :
    Annotated.value graph env 75 = Annotated.value graph env 69 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 75 (.mul 69 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_76 (env : ℕ → ℝ) :
    Annotated.value graph env 76 = Annotated.value graph env 74 + Annotated.value graph env 75 := by
  simpa [Instr.value] using Annotated.value_at graph env 76 (.add 74 75)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_77 (env : ℕ → ℝ) :
    Annotated.value graph env 77 = Annotated.value graph env 73 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 77 (.mul 73 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_78 (env : ℕ → ℝ) :
    Annotated.value graph env 78 = Annotated.value graph env 76 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 78 (.mul 76 20)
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
    Annotated.value graph env 81 = Annotated.value graph env 73 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 81 (.mul 73 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_82 (env : ℕ → ℝ) :
    Annotated.value graph env 82 = Annotated.value graph env 76 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 82 (.mul 76 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_83 (env : ℕ → ℝ) :
    Annotated.value graph env 83 = Annotated.value graph env 81 + Annotated.value graph env 82 := by
  simpa [Instr.value] using Annotated.value_at graph env 83 (.add 81 82)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_84 (env : ℕ → ℝ) :
    Annotated.value graph env 84 = Annotated.value graph env 80 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 84 (.mul 80 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_85 (env : ℕ → ℝ) :
    Annotated.value graph env 85 = Annotated.value graph env 83 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 85 (.mul 83 20)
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
    Annotated.value graph env 88 = Annotated.value graph env 80 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 88 (.mul 80 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_89 (env : ℕ → ℝ) :
    Annotated.value graph env 89 = Annotated.value graph env 83 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 89 (.mul 83 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_90 (env : ℕ → ℝ) :
    Annotated.value graph env 90 = Annotated.value graph env 88 + Annotated.value graph env 89 := by
  simpa [Instr.value] using Annotated.value_at graph env 90 (.add 88 89)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_91 (env : ℕ → ℝ) :
    Annotated.value graph env 91 = Annotated.value graph env 87 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 91 (.mul 87 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_92 (env : ℕ → ℝ) :
    Annotated.value graph env 92 = Annotated.value graph env 90 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 92 (.mul 90 20)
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
    Annotated.value graph env 95 = Annotated.value graph env 87 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 95 (.mul 87 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_96 (env : ℕ → ℝ) :
    Annotated.value graph env 96 = Annotated.value graph env 90 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 96 (.mul 90 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_97 (env : ℕ → ℝ) :
    Annotated.value graph env 97 = Annotated.value graph env 95 + Annotated.value graph env 96 := by
  simpa [Instr.value] using Annotated.value_at graph env 97 (.add 95 96)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_98 (env : ℕ → ℝ) :
    Annotated.value graph env 98 = Annotated.value graph env 94 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 98 (.mul 94 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_99 (env : ℕ → ℝ) :
    Annotated.value graph env 99 = Annotated.value graph env 97 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 99 (.mul 97 20)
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
    Annotated.value graph env 102 = Annotated.value graph env 94 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 102 (.mul 94 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_103 (env : ℕ → ℝ) :
    Annotated.value graph env 103 = Annotated.value graph env 97 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 103 (.mul 97 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_104 (env : ℕ → ℝ) :
    Annotated.value graph env 104 = Annotated.value graph env 102 + Annotated.value graph env 103 := by
  simpa [Instr.value] using Annotated.value_at graph env 104 (.add 102 103)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_105 (env : ℕ → ℝ) :
    Annotated.value graph env 105 = Annotated.value graph env 101 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 105 (.mul 101 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_106 (env : ℕ → ℝ) :
    Annotated.value graph env 106 = Annotated.value graph env 104 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 106 (.mul 104 20)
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
    Annotated.value graph env 109 = Annotated.value graph env 101 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 109 (.mul 101 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_110 (env : ℕ → ℝ) :
    Annotated.value graph env 110 = Annotated.value graph env 104 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 110 (.mul 104 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_111 (env : ℕ → ℝ) :
    Annotated.value graph env 111 = Annotated.value graph env 109 + Annotated.value graph env 110 := by
  simpa [Instr.value] using Annotated.value_at graph env 111 (.add 109 110)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_112 (env : ℕ → ℝ) :
    Annotated.value graph env 112 = Annotated.value graph env 108 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 112 (.mul 108 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_113 (env : ℕ → ℝ) :
    Annotated.value graph env 113 = Annotated.value graph env 111 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 113 (.mul 111 20)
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
    Annotated.value graph env 116 = Annotated.value graph env 108 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 116 (.mul 108 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_117 (env : ℕ → ℝ) :
    Annotated.value graph env 117 = Annotated.value graph env 111 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 117 (.mul 111 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_118 (env : ℕ → ℝ) :
    Annotated.value graph env 118 = Annotated.value graph env 116 + Annotated.value graph env 117 := by
  simpa [Instr.value] using Annotated.value_at graph env 118 (.add 116 117)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_119 (env : ℕ → ℝ) :
    Annotated.value graph env 119 = Annotated.value graph env 115 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 119 (.mul 115 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_120 (env : ℕ → ℝ) :
    Annotated.value graph env 120 = Annotated.value graph env 118 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 120 (.mul 118 20)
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
    Annotated.value graph env 123 = Annotated.value graph env 115 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 123 (.mul 115 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_124 (env : ℕ → ℝ) :
    Annotated.value graph env 124 = Annotated.value graph env 118 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 124 (.mul 118 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_125 (env : ℕ → ℝ) :
    Annotated.value graph env 125 = Annotated.value graph env 123 + Annotated.value graph env 124 := by
  simpa [Instr.value] using Annotated.value_at graph env 125 (.add 123 124)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_126 (env : ℕ → ℝ) :
    Annotated.value graph env 126 = Annotated.value graph env 122 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 126 (.mul 122 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_127 (env : ℕ → ℝ) :
    Annotated.value graph env 127 = Annotated.value graph env 125 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 127 (.mul 125 20)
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
    Annotated.value graph env 130 = Annotated.value graph env 122 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 130 (.mul 122 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_131 (env : ℕ → ℝ) :
    Annotated.value graph env 131 = Annotated.value graph env 125 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 131 (.mul 125 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_132 (env : ℕ → ℝ) :
    Annotated.value graph env 132 = Annotated.value graph env 130 + Annotated.value graph env 131 := by
  simpa [Instr.value] using Annotated.value_at graph env 132 (.add 130 131)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_133 (env : ℕ → ℝ) :
    Annotated.value graph env 133 = Annotated.value graph env 129 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 133 (.mul 129 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_134 (env : ℕ → ℝ) :
    Annotated.value graph env 134 = Annotated.value graph env 132 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 134 (.mul 132 20)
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
    Annotated.value graph env 137 = Annotated.value graph env 129 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 137 (.mul 129 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_138 (env : ℕ → ℝ) :
    Annotated.value graph env 138 = Annotated.value graph env 132 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 138 (.mul 132 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_139 (env : ℕ → ℝ) :
    Annotated.value graph env 139 = Annotated.value graph env 137 + Annotated.value graph env 138 := by
  simpa [Instr.value] using Annotated.value_at graph env 139 (.add 137 138)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_140 (env : ℕ → ℝ) :
    Annotated.value graph env 140 = Annotated.value graph env 136 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 140 (.mul 136 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_141 (env : ℕ → ℝ) :
    Annotated.value graph env 141 = Annotated.value graph env 139 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 141 (.mul 139 20)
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
    Annotated.value graph env 144 = Annotated.value graph env 136 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 144 (.mul 136 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_145 (env : ℕ → ℝ) :
    Annotated.value graph env 145 = Annotated.value graph env 139 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 145 (.mul 139 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_146 (env : ℕ → ℝ) :
    Annotated.value graph env 146 = Annotated.value graph env 144 + Annotated.value graph env 145 := by
  simpa [Instr.value] using Annotated.value_at graph env 146 (.add 144 145)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_147 (env : ℕ → ℝ) :
    Annotated.value graph env 147 = Annotated.value graph env 143 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 147 (.mul 143 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_148 (env : ℕ → ℝ) :
    Annotated.value graph env 148 = Annotated.value graph env 146 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 148 (.mul 146 20)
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
    Annotated.value graph env 151 = Annotated.value graph env 143 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 151 (.mul 143 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_152 (env : ℕ → ℝ) :
    Annotated.value graph env 152 = Annotated.value graph env 146 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 152 (.mul 146 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_153 (env : ℕ → ℝ) :
    Annotated.value graph env 153 = Annotated.value graph env 151 + Annotated.value graph env 152 := by
  simpa [Instr.value] using Annotated.value_at graph env 153 (.add 151 152)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_154 (env : ℕ → ℝ) :
    Annotated.value graph env 154 = Annotated.value graph env 150 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 154 (.mul 150 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_155 (env : ℕ → ℝ) :
    Annotated.value graph env 155 = Annotated.value graph env 153 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 155 (.mul 153 20)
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
    Annotated.value graph env 158 = Annotated.value graph env 150 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 158 (.mul 150 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_159 (env : ℕ → ℝ) :
    Annotated.value graph env 159 = Annotated.value graph env 153 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 159 (.mul 153 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_160 (env : ℕ → ℝ) :
    Annotated.value graph env 160 = Annotated.value graph env 158 + Annotated.value graph env 159 := by
  simpa [Instr.value] using Annotated.value_at graph env 160 (.add 158 159)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_161 (env : ℕ → ℝ) :
    Annotated.value graph env 161 = Annotated.value graph env 157 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 161 (.mul 157 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_162 (env : ℕ → ℝ) :
    Annotated.value graph env 162 = Annotated.value graph env 160 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 162 (.mul 160 20)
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
    Annotated.value graph env 165 = Annotated.value graph env 157 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 165 (.mul 157 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_166 (env : ℕ → ℝ) :
    Annotated.value graph env 166 = Annotated.value graph env 160 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 166 (.mul 160 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_167 (env : ℕ → ℝ) :
    Annotated.value graph env 167 = Annotated.value graph env 165 + Annotated.value graph env 166 := by
  simpa [Instr.value] using Annotated.value_at graph env 167 (.add 165 166)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_168 (env : ℕ → ℝ) :
    Annotated.value graph env 168 = Annotated.value graph env 164 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 168 (.mul 164 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_169 (env : ℕ → ℝ) :
    Annotated.value graph env 169 = Annotated.value graph env 167 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 169 (.mul 167 20)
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
    Annotated.value graph env 172 = Annotated.value graph env 164 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 172 (.mul 164 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_173 (env : ℕ → ℝ) :
    Annotated.value graph env 173 = Annotated.value graph env 167 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 173 (.mul 167 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_174 (env : ℕ → ℝ) :
    Annotated.value graph env 174 = Annotated.value graph env 172 + Annotated.value graph env 173 := by
  simpa [Instr.value] using Annotated.value_at graph env 174 (.add 172 173)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_175 (env : ℕ → ℝ) :
    Annotated.value graph env 175 = Annotated.value graph env 171 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 175 (.mul 171 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_176 (env : ℕ → ℝ) :
    Annotated.value graph env 176 = Annotated.value graph env 174 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 176 (.mul 174 20)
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
    Annotated.value graph env 179 = Annotated.value graph env 171 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 179 (.mul 171 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_180 (env : ℕ → ℝ) :
    Annotated.value graph env 180 = Annotated.value graph env 174 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 180 (.mul 174 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_181 (env : ℕ → ℝ) :
    Annotated.value graph env 181 = Annotated.value graph env 179 + Annotated.value graph env 180 := by
  simpa [Instr.value] using Annotated.value_at graph env 181 (.add 179 180)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_182 (env : ℕ → ℝ) :
    Annotated.value graph env 182 = Annotated.value graph env 178 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 182 (.mul 178 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_183 (env : ℕ → ℝ) :
    Annotated.value graph env 183 = Annotated.value graph env 181 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 183 (.mul 181 20)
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
    Annotated.value graph env 186 = Annotated.value graph env 178 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 186 (.mul 178 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_187 (env : ℕ → ℝ) :
    Annotated.value graph env 187 = Annotated.value graph env 181 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 187 (.mul 181 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_188 (env : ℕ → ℝ) :
    Annotated.value graph env 188 = Annotated.value graph env 186 + Annotated.value graph env 187 := by
  simpa [Instr.value] using Annotated.value_at graph env 188 (.add 186 187)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_189 (env : ℕ → ℝ) :
    Annotated.value graph env 189 = Annotated.value graph env 185 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 189 (.mul 185 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_190 (env : ℕ → ℝ) :
    Annotated.value graph env 190 = Annotated.value graph env 188 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 190 (.mul 188 20)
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
    Annotated.value graph env 193 = Annotated.value graph env 185 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 193 (.mul 185 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_194 (env : ℕ → ℝ) :
    Annotated.value graph env 194 = Annotated.value graph env 188 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 194 (.mul 188 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_195 (env : ℕ → ℝ) :
    Annotated.value graph env 195 = Annotated.value graph env 193 + Annotated.value graph env 194 := by
  simpa [Instr.value] using Annotated.value_at graph env 195 (.add 193 194)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_196 (env : ℕ → ℝ) :
    Annotated.value graph env 196 = Annotated.value graph env 192 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 196 (.mul 192 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_197 (env : ℕ → ℝ) :
    Annotated.value graph env 197 = Annotated.value graph env 195 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 197 (.mul 195 20)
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
    Annotated.value graph env 200 = Annotated.value graph env 192 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 200 (.mul 192 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_201 (env : ℕ → ℝ) :
    Annotated.value graph env 201 = Annotated.value graph env 195 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 201 (.mul 195 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_202 (env : ℕ → ℝ) :
    Annotated.value graph env 202 = Annotated.value graph env 200 + Annotated.value graph env 201 := by
  simpa [Instr.value] using Annotated.value_at graph env 202 (.add 200 201)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_203 (env : ℕ → ℝ) :
    Annotated.value graph env 203 = Annotated.value graph env 199 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 203 (.mul 199 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_204 (env : ℕ → ℝ) :
    Annotated.value graph env 204 = Annotated.value graph env 202 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 204 (.mul 202 20)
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
    Annotated.value graph env 207 = Annotated.value graph env 199 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 207 (.mul 199 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_208 (env : ℕ → ℝ) :
    Annotated.value graph env 208 = Annotated.value graph env 202 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 208 (.mul 202 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_209 (env : ℕ → ℝ) :
    Annotated.value graph env 209 = Annotated.value graph env 207 + Annotated.value graph env 208 := by
  simpa [Instr.value] using Annotated.value_at graph env 209 (.add 207 208)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_210 (env : ℕ → ℝ) :
    Annotated.value graph env 210 = Annotated.value graph env 206 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 210 (.mul 206 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_211 (env : ℕ → ℝ) :
    Annotated.value graph env 211 = Annotated.value graph env 209 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 211 (.mul 209 20)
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
    Annotated.value graph env 214 = Annotated.value graph env 206 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 214 (.mul 206 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_215 (env : ℕ → ℝ) :
    Annotated.value graph env 215 = Annotated.value graph env 209 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 215 (.mul 209 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_216 (env : ℕ → ℝ) :
    Annotated.value graph env 216 = Annotated.value graph env 214 + Annotated.value graph env 215 := by
  simpa [Instr.value] using Annotated.value_at graph env 216 (.add 214 215)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_217 (env : ℕ → ℝ) :
    Annotated.value graph env 217 = Annotated.value graph env 213 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 217 (.mul 213 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_218 (env : ℕ → ℝ) :
    Annotated.value graph env 218 = Annotated.value graph env 216 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 218 (.mul 216 20)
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
    Annotated.value graph env 221 = Annotated.value graph env 213 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 221 (.mul 213 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_222 (env : ℕ → ℝ) :
    Annotated.value graph env 222 = Annotated.value graph env 216 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 222 (.mul 216 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_223 (env : ℕ → ℝ) :
    Annotated.value graph env 223 = Annotated.value graph env 221 + Annotated.value graph env 222 := by
  simpa [Instr.value] using Annotated.value_at graph env 223 (.add 221 222)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_224 (env : ℕ → ℝ) :
    Annotated.value graph env 224 = Annotated.value graph env 220 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 224 (.mul 220 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_225 (env : ℕ → ℝ) :
    Annotated.value graph env 225 = Annotated.value graph env 223 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 225 (.mul 223 20)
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
    Annotated.value graph env 228 = Annotated.value graph env 220 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 228 (.mul 220 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_229 (env : ℕ → ℝ) :
    Annotated.value graph env 229 = Annotated.value graph env 223 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 229 (.mul 223 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_230 (env : ℕ → ℝ) :
    Annotated.value graph env 230 = Annotated.value graph env 228 + Annotated.value graph env 229 := by
  simpa [Instr.value] using Annotated.value_at graph env 230 (.add 228 229)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_231 (env : ℕ → ℝ) :
    Annotated.value graph env 231 = Annotated.value graph env 227 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 231 (.mul 227 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_232 (env : ℕ → ℝ) :
    Annotated.value graph env 232 = Annotated.value graph env 230 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 232 (.mul 230 20)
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
    Annotated.value graph env 235 = Annotated.value graph env 227 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 235 (.mul 227 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_236 (env : ℕ → ℝ) :
    Annotated.value graph env 236 = Annotated.value graph env 230 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 236 (.mul 230 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_237 (env : ℕ → ℝ) :
    Annotated.value graph env 237 = Annotated.value graph env 235 + Annotated.value graph env 236 := by
  simpa [Instr.value] using Annotated.value_at graph env 237 (.add 235 236)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_238 (env : ℕ → ℝ) :
    Annotated.value graph env 238 = Annotated.value graph env 234 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 238 (.mul 234 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_239 (env : ℕ → ℝ) :
    Annotated.value graph env 239 = Annotated.value graph env 237 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 239 (.mul 237 20)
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
    Annotated.value graph env 242 = Annotated.value graph env 234 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 242 (.mul 234 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_243 (env : ℕ → ℝ) :
    Annotated.value graph env 243 = Annotated.value graph env 237 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 243 (.mul 237 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_244 (env : ℕ → ℝ) :
    Annotated.value graph env 244 = Annotated.value graph env 242 + Annotated.value graph env 243 := by
  simpa [Instr.value] using Annotated.value_at graph env 244 (.add 242 243)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_245 (env : ℕ → ℝ) :
    Annotated.value graph env 245 = Annotated.value graph env 241 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 245 (.mul 241 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_246 (env : ℕ → ℝ) :
    Annotated.value graph env 246 = Annotated.value graph env 244 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 246 (.mul 244 20)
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
    Annotated.value graph env 249 = Annotated.value graph env 241 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 249 (.mul 241 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_250 (env : ℕ → ℝ) :
    Annotated.value graph env 250 = Annotated.value graph env 244 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 250 (.mul 244 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_251 (env : ℕ → ℝ) :
    Annotated.value graph env 251 = Annotated.value graph env 249 + Annotated.value graph env 250 := by
  simpa [Instr.value] using Annotated.value_at graph env 251 (.add 249 250)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_252 (env : ℕ → ℝ) :
    Annotated.value graph env 252 = Annotated.value graph env 248 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 252 (.mul 248 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_253 (env : ℕ → ℝ) :
    Annotated.value graph env 253 = Annotated.value graph env 251 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 253 (.mul 251 20)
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
    Annotated.value graph env 256 = Annotated.value graph env 248 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 256 (.mul 248 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_257 (env : ℕ → ℝ) :
    Annotated.value graph env 257 = Annotated.value graph env 251 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 257 (.mul 251 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_258 (env : ℕ → ℝ) :
    Annotated.value graph env 258 = Annotated.value graph env 256 + Annotated.value graph env 257 := by
  simpa [Instr.value] using Annotated.value_at graph env 258 (.add 256 257)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_259 (env : ℕ → ℝ) :
    Annotated.value graph env 259 = Annotated.value graph env 255 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 259 (.mul 255 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_260 (env : ℕ → ℝ) :
    Annotated.value graph env 260 = Annotated.value graph env 258 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 260 (.mul 258 20)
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
    Annotated.value graph env 263 = Annotated.value graph env 255 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 263 (.mul 255 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_264 (env : ℕ → ℝ) :
    Annotated.value graph env 264 = Annotated.value graph env 258 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 264 (.mul 258 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_265 (env : ℕ → ℝ) :
    Annotated.value graph env 265 = Annotated.value graph env 263 + Annotated.value graph env 264 := by
  simpa [Instr.value] using Annotated.value_at graph env 265 (.add 263 264)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_266 (env : ℕ → ℝ) :
    Annotated.value graph env 266 = Annotated.value graph env 262 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 266 (.mul 262 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_267 (env : ℕ → ℝ) :
    Annotated.value graph env 267 = Annotated.value graph env 265 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 267 (.mul 265 20)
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
    Annotated.value graph env 270 = Annotated.value graph env 262 * Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 270 (.mul 262 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_271 (env : ℕ → ℝ) :
    Annotated.value graph env 271 = Annotated.value graph env 265 * Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 271 (.mul 265 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_272 (env : ℕ → ℝ) :
    Annotated.value graph env 272 = Annotated.value graph env 270 + Annotated.value graph env 271 := by
  simpa [Instr.value] using Annotated.value_at graph env 272 (.add 270 271)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_273 (env : ℕ → ℝ) :
    Annotated.value graph env 273 = (4 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 273 (.integer 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_274 (env : ℕ → ℝ) :
    Annotated.value graph env 274 = Annotated.value graph env 2 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 274 (.mul 2 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_275 (env : ℕ → ℝ) :
    Annotated.value graph env 275 = (3 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 275 (.integer 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_276 (env : ℕ → ℝ) :
    Annotated.value graph env 276 = -Annotated.value graph env 275 := by
  simpa [Instr.value] using Annotated.value_at graph env 276 (.neg 275)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_277 (env : ℕ → ℝ) :
    Annotated.value graph env 277 = Annotated.value graph env 274 + Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 277 (.add 274 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_278 (env : ℕ → ℝ) :
    Annotated.value graph env 278 = -Annotated.value graph env 11 := by
  simpa [Instr.value] using Annotated.value_at graph env 278 (.neg 11)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_279 (env : ℕ → ℝ) :
    Annotated.value graph env 279 = Annotated.value graph env 274 + Annotated.value graph env 278 := by
  simpa [Instr.value] using Annotated.value_at graph env 279 (.add 274 278)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_280 (env : ℕ → ℝ) :
    Annotated.value graph env 280 = Annotated.value graph env 279 * Annotated.value graph env 277 := by
  simpa [Instr.value] using Annotated.value_at graph env 280 (.mul 279 277)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_281 (env : ℕ → ℝ) :
    Annotated.value graph env 281 = Annotated.value graph env 280 + Annotated.value graph env 6 := by
  simpa [Instr.value] using Annotated.value_at graph env 281 (.add 280 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_282 (env : ℕ → ℝ) :
    Annotated.value graph env 282 = Annotated.value graph env 277 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 282 (.mul 277 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_283 (env : ℕ → ℝ) :
    Annotated.value graph env 283 = Annotated.value graph env 279 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 283 (.mul 279 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_284 (env : ℕ → ℝ) :
    Annotated.value graph env 284 = Annotated.value graph env 282 + Annotated.value graph env 283 := by
  simpa [Instr.value] using Annotated.value_at graph env 284 (.add 282 283)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_285 (env : ℕ → ℝ) :
    Annotated.value graph env 285 = -Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 285 (.neg 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_286 (env : ℕ → ℝ) :
    Annotated.value graph env 286 = Annotated.value graph env 284 + Annotated.value graph env 285 := by
  simpa [Instr.value] using Annotated.value_at graph env 286 (.add 284 285)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_287 (env : ℕ → ℝ) :
    Annotated.value graph env 287 = (8 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 287 (.integer 8)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_288 (env : ℕ → ℝ) :
    Annotated.value graph env 288 = Annotated.value graph env 273 * Annotated.value graph env 287 := by
  simpa [Instr.value] using Annotated.value_at graph env 288 (.mul 273 287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_289 (env : ℕ → ℝ) :
    Annotated.value graph env 289 = Annotated.value graph env 279 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 289 (.mul 279 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_290 (env : ℕ → ℝ) :
    Annotated.value graph env 290 = Annotated.value graph env 288 + Annotated.value graph env 289 := by
  simpa [Instr.value] using Annotated.value_at graph env 290 (.add 288 289)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_291 (env : ℕ → ℝ) :
    Annotated.value graph env 291 = Annotated.value graph env 290 + Annotated.value graph env 285 := by
  simpa [Instr.value] using Annotated.value_at graph env 291 (.add 290 285)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_292 (env : ℕ → ℝ) :
    Annotated.value graph env 292 = Annotated.value graph env 279 * Annotated.value graph env 281 := by
  simpa [Instr.value] using Annotated.value_at graph env 292 (.mul 279 281)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_293 (env : ℕ → ℝ) :
    Annotated.value graph env 293 = -Annotated.value graph env 277 := by
  simpa [Instr.value] using Annotated.value_at graph env 293 (.neg 277)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_294 (env : ℕ → ℝ) :
    Annotated.value graph env 294 = Annotated.value graph env 292 + Annotated.value graph env 293 := by
  simpa [Instr.value] using Annotated.value_at graph env 294 (.add 292 293)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_295 (env : ℕ → ℝ) :
    Annotated.value graph env 295 = Annotated.value graph env 281 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 295 (.mul 281 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_296 (env : ℕ → ℝ) :
    Annotated.value graph env 296 = Annotated.value graph env 279 * Annotated.value graph env 286 := by
  simpa [Instr.value] using Annotated.value_at graph env 296 (.mul 279 286)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_297 (env : ℕ → ℝ) :
    Annotated.value graph env 297 = Annotated.value graph env 295 + Annotated.value graph env 296 := by
  simpa [Instr.value] using Annotated.value_at graph env 297 (.add 295 296)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_298 (env : ℕ → ℝ) :
    Annotated.value graph env 298 = -Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 298 (.neg 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_299 (env : ℕ → ℝ) :
    Annotated.value graph env 299 = Annotated.value graph env 297 + Annotated.value graph env 298 := by
  simpa [Instr.value] using Annotated.value_at graph env 299 (.add 297 298)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_300 (env : ℕ → ℝ) :
    Annotated.value graph env 300 = Annotated.value graph env 286 * Annotated.value graph env 287 := by
  simpa [Instr.value] using Annotated.value_at graph env 300 (.mul 286 287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_301 (env : ℕ → ℝ) :
    Annotated.value graph env 301 = Annotated.value graph env 279 * Annotated.value graph env 291 := by
  simpa [Instr.value] using Annotated.value_at graph env 301 (.mul 279 291)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_302 (env : ℕ → ℝ) :
    Annotated.value graph env 302 = Annotated.value graph env 300 + Annotated.value graph env 301 := by
  simpa [Instr.value] using Annotated.value_at graph env 302 (.add 300 301)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_303 (env : ℕ → ℝ) :
    Annotated.value graph env 303 = Annotated.value graph env 302 + Annotated.value graph env 285 := by
  simpa [Instr.value] using Annotated.value_at graph env 303 (.add 302 285)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_304 (env : ℕ → ℝ) :
    Annotated.value graph env 304 = Annotated.value graph env 279 * Annotated.value graph env 294 := by
  simpa [Instr.value] using Annotated.value_at graph env 304 (.mul 279 294)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_305 (env : ℕ → ℝ) :
    Annotated.value graph env 305 = -Annotated.value graph env 281 := by
  simpa [Instr.value] using Annotated.value_at graph env 305 (.neg 281)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_306 (env : ℕ → ℝ) :
    Annotated.value graph env 306 = Annotated.value graph env 304 + Annotated.value graph env 305 := by
  simpa [Instr.value] using Annotated.value_at graph env 306 (.add 304 305)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_307 (env : ℕ → ℝ) :
    Annotated.value graph env 307 = Annotated.value graph env 294 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 307 (.mul 294 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_308 (env : ℕ → ℝ) :
    Annotated.value graph env 308 = Annotated.value graph env 279 * Annotated.value graph env 299 := by
  simpa [Instr.value] using Annotated.value_at graph env 308 (.mul 279 299)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_309 (env : ℕ → ℝ) :
    Annotated.value graph env 309 = Annotated.value graph env 307 + Annotated.value graph env 308 := by
  simpa [Instr.value] using Annotated.value_at graph env 309 (.add 307 308)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_310 (env : ℕ → ℝ) :
    Annotated.value graph env 310 = -Annotated.value graph env 286 := by
  simpa [Instr.value] using Annotated.value_at graph env 310 (.neg 286)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_311 (env : ℕ → ℝ) :
    Annotated.value graph env 311 = Annotated.value graph env 309 + Annotated.value graph env 310 := by
  simpa [Instr.value] using Annotated.value_at graph env 311 (.add 309 310)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_312 (env : ℕ → ℝ) :
    Annotated.value graph env 312 = Annotated.value graph env 299 * Annotated.value graph env 287 := by
  simpa [Instr.value] using Annotated.value_at graph env 312 (.mul 299 287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_313 (env : ℕ → ℝ) :
    Annotated.value graph env 313 = Annotated.value graph env 279 * Annotated.value graph env 303 := by
  simpa [Instr.value] using Annotated.value_at graph env 313 (.mul 279 303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_314 (env : ℕ → ℝ) :
    Annotated.value graph env 314 = Annotated.value graph env 312 + Annotated.value graph env 313 := by
  simpa [Instr.value] using Annotated.value_at graph env 314 (.add 312 313)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_315 (env : ℕ → ℝ) :
    Annotated.value graph env 315 = -Annotated.value graph env 291 := by
  simpa [Instr.value] using Annotated.value_at graph env 315 (.neg 291)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_316 (env : ℕ → ℝ) :
    Annotated.value graph env 316 = Annotated.value graph env 314 + Annotated.value graph env 315 := by
  simpa [Instr.value] using Annotated.value_at graph env 316 (.add 314 315)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_317 (env : ℕ → ℝ) :
    Annotated.value graph env 317 = Annotated.value graph env 279 * Annotated.value graph env 306 := by
  simpa [Instr.value] using Annotated.value_at graph env 317 (.mul 279 306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_318 (env : ℕ → ℝ) :
    Annotated.value graph env 318 = -Annotated.value graph env 294 := by
  simpa [Instr.value] using Annotated.value_at graph env 318 (.neg 294)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_319 (env : ℕ → ℝ) :
    Annotated.value graph env 319 = Annotated.value graph env 317 + Annotated.value graph env 318 := by
  simpa [Instr.value] using Annotated.value_at graph env 319 (.add 317 318)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_320 (env : ℕ → ℝ) :
    Annotated.value graph env 320 = Annotated.value graph env 306 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 320 (.mul 306 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_321 (env : ℕ → ℝ) :
    Annotated.value graph env 321 = Annotated.value graph env 279 * Annotated.value graph env 311 := by
  simpa [Instr.value] using Annotated.value_at graph env 321 (.mul 279 311)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_322 (env : ℕ → ℝ) :
    Annotated.value graph env 322 = Annotated.value graph env 320 + Annotated.value graph env 321 := by
  simpa [Instr.value] using Annotated.value_at graph env 322 (.add 320 321)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_323 (env : ℕ → ℝ) :
    Annotated.value graph env 323 = -Annotated.value graph env 299 := by
  simpa [Instr.value] using Annotated.value_at graph env 323 (.neg 299)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_324 (env : ℕ → ℝ) :
    Annotated.value graph env 324 = Annotated.value graph env 322 + Annotated.value graph env 323 := by
  simpa [Instr.value] using Annotated.value_at graph env 324 (.add 322 323)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_325 (env : ℕ → ℝ) :
    Annotated.value graph env 325 = Annotated.value graph env 311 * Annotated.value graph env 287 := by
  simpa [Instr.value] using Annotated.value_at graph env 325 (.mul 311 287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_326 (env : ℕ → ℝ) :
    Annotated.value graph env 326 = Annotated.value graph env 279 * Annotated.value graph env 316 := by
  simpa [Instr.value] using Annotated.value_at graph env 326 (.mul 279 316)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_327 (env : ℕ → ℝ) :
    Annotated.value graph env 327 = Annotated.value graph env 325 + Annotated.value graph env 326 := by
  simpa [Instr.value] using Annotated.value_at graph env 327 (.add 325 326)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_328 (env : ℕ → ℝ) :
    Annotated.value graph env 328 = -Annotated.value graph env 303 := by
  simpa [Instr.value] using Annotated.value_at graph env 328 (.neg 303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_329 (env : ℕ → ℝ) :
    Annotated.value graph env 329 = Annotated.value graph env 327 + Annotated.value graph env 328 := by
  simpa [Instr.value] using Annotated.value_at graph env 329 (.add 327 328)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_330 (env : ℕ → ℝ) :
    Annotated.value graph env 330 = Annotated.value graph env 279 * Annotated.value graph env 319 := by
  simpa [Instr.value] using Annotated.value_at graph env 330 (.mul 279 319)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_331 (env : ℕ → ℝ) :
    Annotated.value graph env 331 = -Annotated.value graph env 306 := by
  simpa [Instr.value] using Annotated.value_at graph env 331 (.neg 306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_332 (env : ℕ → ℝ) :
    Annotated.value graph env 332 = Annotated.value graph env 330 + Annotated.value graph env 331 := by
  simpa [Instr.value] using Annotated.value_at graph env 332 (.add 330 331)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_333 (env : ℕ → ℝ) :
    Annotated.value graph env 333 = Annotated.value graph env 319 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 333 (.mul 319 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_334 (env : ℕ → ℝ) :
    Annotated.value graph env 334 = Annotated.value graph env 279 * Annotated.value graph env 324 := by
  simpa [Instr.value] using Annotated.value_at graph env 334 (.mul 279 324)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_335 (env : ℕ → ℝ) :
    Annotated.value graph env 335 = Annotated.value graph env 333 + Annotated.value graph env 334 := by
  simpa [Instr.value] using Annotated.value_at graph env 335 (.add 333 334)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_336 (env : ℕ → ℝ) :
    Annotated.value graph env 336 = -Annotated.value graph env 311 := by
  simpa [Instr.value] using Annotated.value_at graph env 336 (.neg 311)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_337 (env : ℕ → ℝ) :
    Annotated.value graph env 337 = Annotated.value graph env 335 + Annotated.value graph env 336 := by
  simpa [Instr.value] using Annotated.value_at graph env 337 (.add 335 336)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_338 (env : ℕ → ℝ) :
    Annotated.value graph env 338 = Annotated.value graph env 324 * Annotated.value graph env 287 := by
  simpa [Instr.value] using Annotated.value_at graph env 338 (.mul 324 287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_339 (env : ℕ → ℝ) :
    Annotated.value graph env 339 = Annotated.value graph env 279 * Annotated.value graph env 329 := by
  simpa [Instr.value] using Annotated.value_at graph env 339 (.mul 279 329)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_340 (env : ℕ → ℝ) :
    Annotated.value graph env 340 = Annotated.value graph env 338 + Annotated.value graph env 339 := by
  simpa [Instr.value] using Annotated.value_at graph env 340 (.add 338 339)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_341 (env : ℕ → ℝ) :
    Annotated.value graph env 341 = -Annotated.value graph env 316 := by
  simpa [Instr.value] using Annotated.value_at graph env 341 (.neg 316)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_342 (env : ℕ → ℝ) :
    Annotated.value graph env 342 = Annotated.value graph env 340 + Annotated.value graph env 341 := by
  simpa [Instr.value] using Annotated.value_at graph env 342 (.add 340 341)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_343 (env : ℕ → ℝ) :
    Annotated.value graph env 343 = Annotated.value graph env 279 * Annotated.value graph env 332 := by
  simpa [Instr.value] using Annotated.value_at graph env 343 (.mul 279 332)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_344 (env : ℕ → ℝ) :
    Annotated.value graph env 344 = -Annotated.value graph env 319 := by
  simpa [Instr.value] using Annotated.value_at graph env 344 (.neg 319)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_345 (env : ℕ → ℝ) :
    Annotated.value graph env 345 = Annotated.value graph env 343 + Annotated.value graph env 344 := by
  simpa [Instr.value] using Annotated.value_at graph env 345 (.add 343 344)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_346 (env : ℕ → ℝ) :
    Annotated.value graph env 346 = Annotated.value graph env 332 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 346 (.mul 332 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_347 (env : ℕ → ℝ) :
    Annotated.value graph env 347 = Annotated.value graph env 279 * Annotated.value graph env 337 := by
  simpa [Instr.value] using Annotated.value_at graph env 347 (.mul 279 337)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_348 (env : ℕ → ℝ) :
    Annotated.value graph env 348 = Annotated.value graph env 346 + Annotated.value graph env 347 := by
  simpa [Instr.value] using Annotated.value_at graph env 348 (.add 346 347)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_349 (env : ℕ → ℝ) :
    Annotated.value graph env 349 = -Annotated.value graph env 324 := by
  simpa [Instr.value] using Annotated.value_at graph env 349 (.neg 324)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_350 (env : ℕ → ℝ) :
    Annotated.value graph env 350 = Annotated.value graph env 348 + Annotated.value graph env 349 := by
  simpa [Instr.value] using Annotated.value_at graph env 350 (.add 348 349)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_351 (env : ℕ → ℝ) :
    Annotated.value graph env 351 = Annotated.value graph env 337 * Annotated.value graph env 287 := by
  simpa [Instr.value] using Annotated.value_at graph env 351 (.mul 337 287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_352 (env : ℕ → ℝ) :
    Annotated.value graph env 352 = Annotated.value graph env 279 * Annotated.value graph env 342 := by
  simpa [Instr.value] using Annotated.value_at graph env 352 (.mul 279 342)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_353 (env : ℕ → ℝ) :
    Annotated.value graph env 353 = Annotated.value graph env 351 + Annotated.value graph env 352 := by
  simpa [Instr.value] using Annotated.value_at graph env 353 (.add 351 352)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_354 (env : ℕ → ℝ) :
    Annotated.value graph env 354 = -Annotated.value graph env 329 := by
  simpa [Instr.value] using Annotated.value_at graph env 354 (.neg 329)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_355 (env : ℕ → ℝ) :
    Annotated.value graph env 355 = Annotated.value graph env 353 + Annotated.value graph env 354 := by
  simpa [Instr.value] using Annotated.value_at graph env 355 (.add 353 354)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_356 (env : ℕ → ℝ) :
    Annotated.value graph env 356 = Annotated.value graph env 279 * Annotated.value graph env 345 := by
  simpa [Instr.value] using Annotated.value_at graph env 356 (.mul 279 345)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_357 (env : ℕ → ℝ) :
    Annotated.value graph env 357 = -Annotated.value graph env 332 := by
  simpa [Instr.value] using Annotated.value_at graph env 357 (.neg 332)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_358 (env : ℕ → ℝ) :
    Annotated.value graph env 358 = Annotated.value graph env 356 + Annotated.value graph env 357 := by
  simpa [Instr.value] using Annotated.value_at graph env 358 (.add 356 357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_359 (env : ℕ → ℝ) :
    Annotated.value graph env 359 = Annotated.value graph env 345 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 359 (.mul 345 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_360 (env : ℕ → ℝ) :
    Annotated.value graph env 360 = Annotated.value graph env 279 * Annotated.value graph env 350 := by
  simpa [Instr.value] using Annotated.value_at graph env 360 (.mul 279 350)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_361 (env : ℕ → ℝ) :
    Annotated.value graph env 361 = Annotated.value graph env 359 + Annotated.value graph env 360 := by
  simpa [Instr.value] using Annotated.value_at graph env 361 (.add 359 360)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_362 (env : ℕ → ℝ) :
    Annotated.value graph env 362 = -Annotated.value graph env 337 := by
  simpa [Instr.value] using Annotated.value_at graph env 362 (.neg 337)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_363 (env : ℕ → ℝ) :
    Annotated.value graph env 363 = Annotated.value graph env 361 + Annotated.value graph env 362 := by
  simpa [Instr.value] using Annotated.value_at graph env 363 (.add 361 362)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_364 (env : ℕ → ℝ) :
    Annotated.value graph env 364 = Annotated.value graph env 350 * Annotated.value graph env 287 := by
  simpa [Instr.value] using Annotated.value_at graph env 364 (.mul 350 287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_365 (env : ℕ → ℝ) :
    Annotated.value graph env 365 = Annotated.value graph env 279 * Annotated.value graph env 355 := by
  simpa [Instr.value] using Annotated.value_at graph env 365 (.mul 279 355)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_366 (env : ℕ → ℝ) :
    Annotated.value graph env 366 = Annotated.value graph env 364 + Annotated.value graph env 365 := by
  simpa [Instr.value] using Annotated.value_at graph env 366 (.add 364 365)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_367 (env : ℕ → ℝ) :
    Annotated.value graph env 367 = -Annotated.value graph env 342 := by
  simpa [Instr.value] using Annotated.value_at graph env 367 (.neg 342)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_368 (env : ℕ → ℝ) :
    Annotated.value graph env 368 = Annotated.value graph env 366 + Annotated.value graph env 367 := by
  simpa [Instr.value] using Annotated.value_at graph env 368 (.add 366 367)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_369 (env : ℕ → ℝ) :
    Annotated.value graph env 369 = Annotated.value graph env 3 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 369 (.mul 3 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_370 (env : ℕ → ℝ) :
    Annotated.value graph env 370 = Annotated.value graph env 4 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 370 (.mul 4 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_371 (env : ℕ → ℝ) :
    Annotated.value graph env 371 = -Annotated.value graph env 370 := by
  simpa [Instr.value] using Annotated.value_at graph env 371 (.neg 370)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_372 (env : ℕ → ℝ) :
    Annotated.value graph env 372 = Annotated.value graph env 369 + Annotated.value graph env 371 := by
  simpa [Instr.value] using Annotated.value_at graph env 372 (.add 369 371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_373 (env : ℕ → ℝ) :
    Annotated.value graph env 373 = Annotated.value graph env 3 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 373 (.mul 3 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_374 (env : ℕ → ℝ) :
    Annotated.value graph env 374 = Annotated.value graph env 4 * Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 374 (.mul 4 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_375 (env : ℕ → ℝ) :
    Annotated.value graph env 375 = Annotated.value graph env 373 + Annotated.value graph env 374 := by
  simpa [Instr.value] using Annotated.value_at graph env 375 (.add 373 374)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_376 (env : ℕ → ℝ) :
    Annotated.value graph env 376 = Annotated.value graph env 4 + Annotated.value graph env 372 := by
  simpa [Instr.value] using Annotated.value_at graph env 376 (.add 4 372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_377 (env : ℕ → ℝ) :
    Annotated.value graph env 377 = Annotated.value graph env 4 + Annotated.value graph env 375 := by
  simpa [Instr.value] using Annotated.value_at graph env 377 (.add 4 375)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_378 (env : ℕ → ℝ) :
    Annotated.value graph env 378 = Annotated.value graph env 24 * Annotated.value graph env 277 := by
  simpa [Instr.value] using Annotated.value_at graph env 378 (.mul 24 277)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_379 (env : ℕ → ℝ) :
    Annotated.value graph env 379 = Annotated.value graph env 27 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 379 (.mul 27 4)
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
    Annotated.value graph env 382 = Annotated.value graph env 24 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 382 (.mul 24 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_383 (env : ℕ → ℝ) :
    Annotated.value graph env 383 = Annotated.value graph env 27 * Annotated.value graph env 277 := by
  simpa [Instr.value] using Annotated.value_at graph env 383 (.mul 27 277)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_384 (env : ℕ → ℝ) :
    Annotated.value graph env 384 = Annotated.value graph env 382 + Annotated.value graph env 383 := by
  simpa [Instr.value] using Annotated.value_at graph env 384 (.add 382 383)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_385 (env : ℕ → ℝ) :
    Annotated.value graph env 385 = Annotated.value graph env 376 + Annotated.value graph env 381 := by
  simpa [Instr.value] using Annotated.value_at graph env 385 (.add 376 381)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_386 (env : ℕ → ℝ) :
    Annotated.value graph env 386 = Annotated.value graph env 377 + Annotated.value graph env 384 := by
  simpa [Instr.value] using Annotated.value_at graph env 386 (.add 377 384)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_387 (env : ℕ → ℝ) :
    Annotated.value graph env 387 = Annotated.value graph env 38 * Annotated.value graph env 281 := by
  simpa [Instr.value] using Annotated.value_at graph env 387 (.mul 38 281)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_388 (env : ℕ → ℝ) :
    Annotated.value graph env 388 = Annotated.value graph env 41 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 388 (.mul 41 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_389 (env : ℕ → ℝ) :
    Annotated.value graph env 389 = -Annotated.value graph env 388 := by
  simpa [Instr.value] using Annotated.value_at graph env 389 (.neg 388)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_390 (env : ℕ → ℝ) :
    Annotated.value graph env 390 = Annotated.value graph env 387 + Annotated.value graph env 389 := by
  simpa [Instr.value] using Annotated.value_at graph env 390 (.add 387 389)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_391 (env : ℕ → ℝ) :
    Annotated.value graph env 391 = Annotated.value graph env 38 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 391 (.mul 38 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_392 (env : ℕ → ℝ) :
    Annotated.value graph env 392 = Annotated.value graph env 41 * Annotated.value graph env 281 := by
  simpa [Instr.value] using Annotated.value_at graph env 392 (.mul 41 281)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_393 (env : ℕ → ℝ) :
    Annotated.value graph env 393 = Annotated.value graph env 391 + Annotated.value graph env 392 := by
  simpa [Instr.value] using Annotated.value_at graph env 393 (.add 391 392)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_394 (env : ℕ → ℝ) :
    Annotated.value graph env 394 = Annotated.value graph env 385 + Annotated.value graph env 390 := by
  simpa [Instr.value] using Annotated.value_at graph env 394 (.add 385 390)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_395 (env : ℕ → ℝ) :
    Annotated.value graph env 395 = Annotated.value graph env 386 + Annotated.value graph env 393 := by
  simpa [Instr.value] using Annotated.value_at graph env 395 (.add 386 393)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_396 (env : ℕ → ℝ) :
    Annotated.value graph env 396 = Annotated.value graph env 59 * Annotated.value graph env 294 := by
  simpa [Instr.value] using Annotated.value_at graph env 396 (.mul 59 294)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_397 (env : ℕ → ℝ) :
    Annotated.value graph env 397 = Annotated.value graph env 62 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 397 (.mul 62 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_398 (env : ℕ → ℝ) :
    Annotated.value graph env 398 = -Annotated.value graph env 397 := by
  simpa [Instr.value] using Annotated.value_at graph env 398 (.neg 397)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_399 (env : ℕ → ℝ) :
    Annotated.value graph env 399 = Annotated.value graph env 396 + Annotated.value graph env 398 := by
  simpa [Instr.value] using Annotated.value_at graph env 399 (.add 396 398)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_400 (env : ℕ → ℝ) :
    Annotated.value graph env 400 = Annotated.value graph env 59 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 400 (.mul 59 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_401 (env : ℕ → ℝ) :
    Annotated.value graph env 401 = Annotated.value graph env 62 * Annotated.value graph env 294 := by
  simpa [Instr.value] using Annotated.value_at graph env 401 (.mul 62 294)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_402 (env : ℕ → ℝ) :
    Annotated.value graph env 402 = Annotated.value graph env 400 + Annotated.value graph env 401 := by
  simpa [Instr.value] using Annotated.value_at graph env 402 (.add 400 401)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_403 (env : ℕ → ℝ) :
    Annotated.value graph env 403 = Annotated.value graph env 394 + Annotated.value graph env 399 := by
  simpa [Instr.value] using Annotated.value_at graph env 403 (.add 394 399)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_404 (env : ℕ → ℝ) :
    Annotated.value graph env 404 = Annotated.value graph env 395 + Annotated.value graph env 402 := by
  simpa [Instr.value] using Annotated.value_at graph env 404 (.add 395 402)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_405 (env : ℕ → ℝ) :
    Annotated.value graph env 405 = Annotated.value graph env 87 * Annotated.value graph env 306 := by
  simpa [Instr.value] using Annotated.value_at graph env 405 (.mul 87 306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_406 (env : ℕ → ℝ) :
    Annotated.value graph env 406 = Annotated.value graph env 90 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 406 (.mul 90 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_407 (env : ℕ → ℝ) :
    Annotated.value graph env 407 = -Annotated.value graph env 406 := by
  simpa [Instr.value] using Annotated.value_at graph env 407 (.neg 406)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_408 (env : ℕ → ℝ) :
    Annotated.value graph env 408 = Annotated.value graph env 405 + Annotated.value graph env 407 := by
  simpa [Instr.value] using Annotated.value_at graph env 408 (.add 405 407)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_409 (env : ℕ → ℝ) :
    Annotated.value graph env 409 = Annotated.value graph env 87 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 409 (.mul 87 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_410 (env : ℕ → ℝ) :
    Annotated.value graph env 410 = Annotated.value graph env 90 * Annotated.value graph env 306 := by
  simpa [Instr.value] using Annotated.value_at graph env 410 (.mul 90 306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_411 (env : ℕ → ℝ) :
    Annotated.value graph env 411 = Annotated.value graph env 409 + Annotated.value graph env 410 := by
  simpa [Instr.value] using Annotated.value_at graph env 411 (.add 409 410)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_412 (env : ℕ → ℝ) :
    Annotated.value graph env 412 = Annotated.value graph env 403 + Annotated.value graph env 408 := by
  simpa [Instr.value] using Annotated.value_at graph env 412 (.add 403 408)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_413 (env : ℕ → ℝ) :
    Annotated.value graph env 413 = Annotated.value graph env 404 + Annotated.value graph env 411 := by
  simpa [Instr.value] using Annotated.value_at graph env 413 (.add 404 411)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_414 (env : ℕ → ℝ) :
    Annotated.value graph env 414 = Annotated.value graph env 122 * Annotated.value graph env 319 := by
  simpa [Instr.value] using Annotated.value_at graph env 414 (.mul 122 319)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_415 (env : ℕ → ℝ) :
    Annotated.value graph env 415 = Annotated.value graph env 125 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 415 (.mul 125 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_416 (env : ℕ → ℝ) :
    Annotated.value graph env 416 = -Annotated.value graph env 415 := by
  simpa [Instr.value] using Annotated.value_at graph env 416 (.neg 415)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_417 (env : ℕ → ℝ) :
    Annotated.value graph env 417 = Annotated.value graph env 414 + Annotated.value graph env 416 := by
  simpa [Instr.value] using Annotated.value_at graph env 417 (.add 414 416)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_418 (env : ℕ → ℝ) :
    Annotated.value graph env 418 = Annotated.value graph env 122 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 418 (.mul 122 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_419 (env : ℕ → ℝ) :
    Annotated.value graph env 419 = Annotated.value graph env 125 * Annotated.value graph env 319 := by
  simpa [Instr.value] using Annotated.value_at graph env 419 (.mul 125 319)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_420 (env : ℕ → ℝ) :
    Annotated.value graph env 420 = Annotated.value graph env 418 + Annotated.value graph env 419 := by
  simpa [Instr.value] using Annotated.value_at graph env 420 (.add 418 419)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_421 (env : ℕ → ℝ) :
    Annotated.value graph env 421 = Annotated.value graph env 412 + Annotated.value graph env 417 := by
  simpa [Instr.value] using Annotated.value_at graph env 421 (.add 412 417)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_422 (env : ℕ → ℝ) :
    Annotated.value graph env 422 = Annotated.value graph env 413 + Annotated.value graph env 420 := by
  simpa [Instr.value] using Annotated.value_at graph env 422 (.add 413 420)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_423 (env : ℕ → ℝ) :
    Annotated.value graph env 423 = Annotated.value graph env 164 * Annotated.value graph env 332 := by
  simpa [Instr.value] using Annotated.value_at graph env 423 (.mul 164 332)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_424 (env : ℕ → ℝ) :
    Annotated.value graph env 424 = Annotated.value graph env 167 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 424 (.mul 167 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_425 (env : ℕ → ℝ) :
    Annotated.value graph env 425 = -Annotated.value graph env 424 := by
  simpa [Instr.value] using Annotated.value_at graph env 425 (.neg 424)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_426 (env : ℕ → ℝ) :
    Annotated.value graph env 426 = Annotated.value graph env 423 + Annotated.value graph env 425 := by
  simpa [Instr.value] using Annotated.value_at graph env 426 (.add 423 425)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_427 (env : ℕ → ℝ) :
    Annotated.value graph env 427 = Annotated.value graph env 164 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 427 (.mul 164 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_428 (env : ℕ → ℝ) :
    Annotated.value graph env 428 = Annotated.value graph env 167 * Annotated.value graph env 332 := by
  simpa [Instr.value] using Annotated.value_at graph env 428 (.mul 167 332)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_429 (env : ℕ → ℝ) :
    Annotated.value graph env 429 = Annotated.value graph env 427 + Annotated.value graph env 428 := by
  simpa [Instr.value] using Annotated.value_at graph env 429 (.add 427 428)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_430 (env : ℕ → ℝ) :
    Annotated.value graph env 430 = Annotated.value graph env 421 + Annotated.value graph env 426 := by
  simpa [Instr.value] using Annotated.value_at graph env 430 (.add 421 426)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_431 (env : ℕ → ℝ) :
    Annotated.value graph env 431 = Annotated.value graph env 422 + Annotated.value graph env 429 := by
  simpa [Instr.value] using Annotated.value_at graph env 431 (.add 422 429)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_432 (env : ℕ → ℝ) :
    Annotated.value graph env 432 = Annotated.value graph env 213 * Annotated.value graph env 345 := by
  simpa [Instr.value] using Annotated.value_at graph env 432 (.mul 213 345)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_433 (env : ℕ → ℝ) :
    Annotated.value graph env 433 = Annotated.value graph env 216 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 433 (.mul 216 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_434 (env : ℕ → ℝ) :
    Annotated.value graph env 434 = -Annotated.value graph env 433 := by
  simpa [Instr.value] using Annotated.value_at graph env 434 (.neg 433)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_435 (env : ℕ → ℝ) :
    Annotated.value graph env 435 = Annotated.value graph env 432 + Annotated.value graph env 434 := by
  simpa [Instr.value] using Annotated.value_at graph env 435 (.add 432 434)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_436 (env : ℕ → ℝ) :
    Annotated.value graph env 436 = Annotated.value graph env 213 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 436 (.mul 213 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_437 (env : ℕ → ℝ) :
    Annotated.value graph env 437 = Annotated.value graph env 216 * Annotated.value graph env 345 := by
  simpa [Instr.value] using Annotated.value_at graph env 437 (.mul 216 345)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_438 (env : ℕ → ℝ) :
    Annotated.value graph env 438 = Annotated.value graph env 436 + Annotated.value graph env 437 := by
  simpa [Instr.value] using Annotated.value_at graph env 438 (.add 436 437)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_439 (env : ℕ → ℝ) :
    Annotated.value graph env 439 = Annotated.value graph env 430 + Annotated.value graph env 435 := by
  simpa [Instr.value] using Annotated.value_at graph env 439 (.add 430 435)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_440 (env : ℕ → ℝ) :
    Annotated.value graph env 440 = Annotated.value graph env 431 + Annotated.value graph env 438 := by
  simpa [Instr.value] using Annotated.value_at graph env 440 (.add 431 438)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_441 (env : ℕ → ℝ) :
    Annotated.value graph env 441 = Annotated.value graph env 269 * Annotated.value graph env 358 := by
  simpa [Instr.value] using Annotated.value_at graph env 441 (.mul 269 358)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_442 (env : ℕ → ℝ) :
    Annotated.value graph env 442 = Annotated.value graph env 272 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 442 (.mul 272 4)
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
    Annotated.value graph env 445 = Annotated.value graph env 269 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 445 (.mul 269 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_446 (env : ℕ → ℝ) :
    Annotated.value graph env 446 = Annotated.value graph env 272 * Annotated.value graph env 358 := by
  simpa [Instr.value] using Annotated.value_at graph env 446 (.mul 272 358)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_447 (env : ℕ → ℝ) :
    Annotated.value graph env 447 = Annotated.value graph env 445 + Annotated.value graph env 446 := by
  simpa [Instr.value] using Annotated.value_at graph env 447 (.add 445 446)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_448 (env : ℕ → ℝ) :
    Annotated.value graph env 448 = Annotated.value graph env 439 + Annotated.value graph env 444 := by
  simpa [Instr.value] using Annotated.value_at graph env 448 (.add 439 444)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_449 (env : ℕ → ℝ) :
    Annotated.value graph env 449 = Annotated.value graph env 440 + Annotated.value graph env 447 := by
  simpa [Instr.value] using Annotated.value_at graph env 449 (.add 440 447)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_450 (env : ℕ → ℝ) :
    Annotated.value graph env 450 = env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 450 (.input 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_451 (env : ℕ → ℝ) :
    Annotated.value graph env 451 = Annotated.value graph env 448 + Annotated.value graph env 450 := by
  simpa [Instr.value] using Annotated.value_at graph env 451 (.add 448 450)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_452 (env : ℕ → ℝ) :
    Annotated.value graph env 452 = env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 452 (.input 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_453 (env : ℕ → ℝ) :
    Annotated.value graph env 453 = Annotated.value graph env 449 + Annotated.value graph env 452 := by
  simpa [Instr.value] using Annotated.value_at graph env 453 (.add 449 452)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_454 (env : ℕ → ℝ) :
    Annotated.value graph env 454 = Annotated.value graph env 373 + Annotated.value graph env 371 := by
  simpa [Instr.value] using Annotated.value_at graph env 454 (.add 373 371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_455 (env : ℕ → ℝ) :
    Annotated.value graph env 455 = Annotated.value graph env 373 + Annotated.value graph env 370 := by
  simpa [Instr.value] using Annotated.value_at graph env 455 (.add 373 370)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_456 (env : ℕ → ℝ) :
    Annotated.value graph env 456 = Annotated.value graph env 4 + Annotated.value graph env 454 := by
  simpa [Instr.value] using Annotated.value_at graph env 456 (.add 4 454)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_457 (env : ℕ → ℝ) :
    Annotated.value graph env 457 = Annotated.value graph env 4 + Annotated.value graph env 455 := by
  simpa [Instr.value] using Annotated.value_at graph env 457 (.add 4 455)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_458 (env : ℕ → ℝ) :
    Annotated.value graph env 458 = Annotated.value graph env 24 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 458 (.mul 24 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_459 (env : ℕ → ℝ) :
    Annotated.value graph env 459 = Annotated.value graph env 458 + Annotated.value graph env 380 := by
  simpa [Instr.value] using Annotated.value_at graph env 459 (.add 458 380)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_460 (env : ℕ → ℝ) :
    Annotated.value graph env 460 = Annotated.value graph env 27 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 460 (.mul 27 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_461 (env : ℕ → ℝ) :
    Annotated.value graph env 461 = Annotated.value graph env 382 + Annotated.value graph env 460 := by
  simpa [Instr.value] using Annotated.value_at graph env 461 (.add 382 460)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_462 (env : ℕ → ℝ) :
    Annotated.value graph env 462 = Annotated.value graph env 456 + Annotated.value graph env 459 := by
  simpa [Instr.value] using Annotated.value_at graph env 462 (.add 456 459)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_463 (env : ℕ → ℝ) :
    Annotated.value graph env 463 = Annotated.value graph env 457 + Annotated.value graph env 461 := by
  simpa [Instr.value] using Annotated.value_at graph env 463 (.add 457 461)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_464 (env : ℕ → ℝ) :
    Annotated.value graph env 464 = Annotated.value graph env 38 * Annotated.value graph env 286 := by
  simpa [Instr.value] using Annotated.value_at graph env 464 (.mul 38 286)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_465 (env : ℕ → ℝ) :
    Annotated.value graph env 465 = Annotated.value graph env 464 + Annotated.value graph env 389 := by
  simpa [Instr.value] using Annotated.value_at graph env 465 (.add 464 389)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_466 (env : ℕ → ℝ) :
    Annotated.value graph env 466 = Annotated.value graph env 41 * Annotated.value graph env 286 := by
  simpa [Instr.value] using Annotated.value_at graph env 466 (.mul 41 286)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_467 (env : ℕ → ℝ) :
    Annotated.value graph env 467 = Annotated.value graph env 391 + Annotated.value graph env 466 := by
  simpa [Instr.value] using Annotated.value_at graph env 467 (.add 391 466)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_468 (env : ℕ → ℝ) :
    Annotated.value graph env 468 = Annotated.value graph env 462 + Annotated.value graph env 465 := by
  simpa [Instr.value] using Annotated.value_at graph env 468 (.add 462 465)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_469 (env : ℕ → ℝ) :
    Annotated.value graph env 469 = Annotated.value graph env 463 + Annotated.value graph env 467 := by
  simpa [Instr.value] using Annotated.value_at graph env 469 (.add 463 467)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_470 (env : ℕ → ℝ) :
    Annotated.value graph env 470 = Annotated.value graph env 59 * Annotated.value graph env 299 := by
  simpa [Instr.value] using Annotated.value_at graph env 470 (.mul 59 299)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_471 (env : ℕ → ℝ) :
    Annotated.value graph env 471 = Annotated.value graph env 470 + Annotated.value graph env 398 := by
  simpa [Instr.value] using Annotated.value_at graph env 471 (.add 470 398)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_472 (env : ℕ → ℝ) :
    Annotated.value graph env 472 = Annotated.value graph env 62 * Annotated.value graph env 299 := by
  simpa [Instr.value] using Annotated.value_at graph env 472 (.mul 62 299)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_473 (env : ℕ → ℝ) :
    Annotated.value graph env 473 = Annotated.value graph env 400 + Annotated.value graph env 472 := by
  simpa [Instr.value] using Annotated.value_at graph env 473 (.add 400 472)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_474 (env : ℕ → ℝ) :
    Annotated.value graph env 474 = Annotated.value graph env 468 + Annotated.value graph env 471 := by
  simpa [Instr.value] using Annotated.value_at graph env 474 (.add 468 471)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_475 (env : ℕ → ℝ) :
    Annotated.value graph env 475 = Annotated.value graph env 469 + Annotated.value graph env 473 := by
  simpa [Instr.value] using Annotated.value_at graph env 475 (.add 469 473)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_476 (env : ℕ → ℝ) :
    Annotated.value graph env 476 = Annotated.value graph env 87 * Annotated.value graph env 311 := by
  simpa [Instr.value] using Annotated.value_at graph env 476 (.mul 87 311)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_477 (env : ℕ → ℝ) :
    Annotated.value graph env 477 = Annotated.value graph env 476 + Annotated.value graph env 407 := by
  simpa [Instr.value] using Annotated.value_at graph env 477 (.add 476 407)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_478 (env : ℕ → ℝ) :
    Annotated.value graph env 478 = Annotated.value graph env 90 * Annotated.value graph env 311 := by
  simpa [Instr.value] using Annotated.value_at graph env 478 (.mul 90 311)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_479 (env : ℕ → ℝ) :
    Annotated.value graph env 479 = Annotated.value graph env 409 + Annotated.value graph env 478 := by
  simpa [Instr.value] using Annotated.value_at graph env 479 (.add 409 478)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_480 (env : ℕ → ℝ) :
    Annotated.value graph env 480 = Annotated.value graph env 474 + Annotated.value graph env 477 := by
  simpa [Instr.value] using Annotated.value_at graph env 480 (.add 474 477)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_481 (env : ℕ → ℝ) :
    Annotated.value graph env 481 = Annotated.value graph env 475 + Annotated.value graph env 479 := by
  simpa [Instr.value] using Annotated.value_at graph env 481 (.add 475 479)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_482 (env : ℕ → ℝ) :
    Annotated.value graph env 482 = Annotated.value graph env 122 * Annotated.value graph env 324 := by
  simpa [Instr.value] using Annotated.value_at graph env 482 (.mul 122 324)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_483 (env : ℕ → ℝ) :
    Annotated.value graph env 483 = Annotated.value graph env 482 + Annotated.value graph env 416 := by
  simpa [Instr.value] using Annotated.value_at graph env 483 (.add 482 416)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_484 (env : ℕ → ℝ) :
    Annotated.value graph env 484 = Annotated.value graph env 125 * Annotated.value graph env 324 := by
  simpa [Instr.value] using Annotated.value_at graph env 484 (.mul 125 324)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_485 (env : ℕ → ℝ) :
    Annotated.value graph env 485 = Annotated.value graph env 418 + Annotated.value graph env 484 := by
  simpa [Instr.value] using Annotated.value_at graph env 485 (.add 418 484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_486 (env : ℕ → ℝ) :
    Annotated.value graph env 486 = Annotated.value graph env 480 + Annotated.value graph env 483 := by
  simpa [Instr.value] using Annotated.value_at graph env 486 (.add 480 483)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_487 (env : ℕ → ℝ) :
    Annotated.value graph env 487 = Annotated.value graph env 481 + Annotated.value graph env 485 := by
  simpa [Instr.value] using Annotated.value_at graph env 487 (.add 481 485)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_488 (env : ℕ → ℝ) :
    Annotated.value graph env 488 = Annotated.value graph env 164 * Annotated.value graph env 337 := by
  simpa [Instr.value] using Annotated.value_at graph env 488 (.mul 164 337)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_489 (env : ℕ → ℝ) :
    Annotated.value graph env 489 = Annotated.value graph env 488 + Annotated.value graph env 425 := by
  simpa [Instr.value] using Annotated.value_at graph env 489 (.add 488 425)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_490 (env : ℕ → ℝ) :
    Annotated.value graph env 490 = Annotated.value graph env 167 * Annotated.value graph env 337 := by
  simpa [Instr.value] using Annotated.value_at graph env 490 (.mul 167 337)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_491 (env : ℕ → ℝ) :
    Annotated.value graph env 491 = Annotated.value graph env 427 + Annotated.value graph env 490 := by
  simpa [Instr.value] using Annotated.value_at graph env 491 (.add 427 490)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_492 (env : ℕ → ℝ) :
    Annotated.value graph env 492 = Annotated.value graph env 486 + Annotated.value graph env 489 := by
  simpa [Instr.value] using Annotated.value_at graph env 492 (.add 486 489)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_493 (env : ℕ → ℝ) :
    Annotated.value graph env 493 = Annotated.value graph env 487 + Annotated.value graph env 491 := by
  simpa [Instr.value] using Annotated.value_at graph env 493 (.add 487 491)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_494 (env : ℕ → ℝ) :
    Annotated.value graph env 494 = Annotated.value graph env 213 * Annotated.value graph env 350 := by
  simpa [Instr.value] using Annotated.value_at graph env 494 (.mul 213 350)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_495 (env : ℕ → ℝ) :
    Annotated.value graph env 495 = Annotated.value graph env 494 + Annotated.value graph env 434 := by
  simpa [Instr.value] using Annotated.value_at graph env 495 (.add 494 434)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_496 (env : ℕ → ℝ) :
    Annotated.value graph env 496 = Annotated.value graph env 216 * Annotated.value graph env 350 := by
  simpa [Instr.value] using Annotated.value_at graph env 496 (.mul 216 350)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_497 (env : ℕ → ℝ) :
    Annotated.value graph env 497 = Annotated.value graph env 436 + Annotated.value graph env 496 := by
  simpa [Instr.value] using Annotated.value_at graph env 497 (.add 436 496)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_498 (env : ℕ → ℝ) :
    Annotated.value graph env 498 = Annotated.value graph env 492 + Annotated.value graph env 495 := by
  simpa [Instr.value] using Annotated.value_at graph env 498 (.add 492 495)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_499 (env : ℕ → ℝ) :
    Annotated.value graph env 499 = Annotated.value graph env 493 + Annotated.value graph env 497 := by
  simpa [Instr.value] using Annotated.value_at graph env 499 (.add 493 497)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_500 (env : ℕ → ℝ) :
    Annotated.value graph env 500 = Annotated.value graph env 269 * Annotated.value graph env 363 := by
  simpa [Instr.value] using Annotated.value_at graph env 500 (.mul 269 363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_501 (env : ℕ → ℝ) :
    Annotated.value graph env 501 = Annotated.value graph env 500 + Annotated.value graph env 443 := by
  simpa [Instr.value] using Annotated.value_at graph env 501 (.add 500 443)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_502 (env : ℕ → ℝ) :
    Annotated.value graph env 502 = Annotated.value graph env 272 * Annotated.value graph env 363 := by
  simpa [Instr.value] using Annotated.value_at graph env 502 (.mul 272 363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_503 (env : ℕ → ℝ) :
    Annotated.value graph env 503 = Annotated.value graph env 445 + Annotated.value graph env 502 := by
  simpa [Instr.value] using Annotated.value_at graph env 503 (.add 445 502)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_504 (env : ℕ → ℝ) :
    Annotated.value graph env 504 = Annotated.value graph env 498 + Annotated.value graph env 501 := by
  simpa [Instr.value] using Annotated.value_at graph env 504 (.add 498 501)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_505 (env : ℕ → ℝ) :
    Annotated.value graph env 505 = Annotated.value graph env 499 + Annotated.value graph env 503 := by
  simpa [Instr.value] using Annotated.value_at graph env 505 (.add 499 503)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_506 (env : ℕ → ℝ) :
    Annotated.value graph env 506 = env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 506 (.input 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_507 (env : ℕ → ℝ) :
    Annotated.value graph env 507 = Annotated.value graph env 504 + Annotated.value graph env 506 := by
  simpa [Instr.value] using Annotated.value_at graph env 507 (.add 504 506)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_508 (env : ℕ → ℝ) :
    Annotated.value graph env 508 = env 6 := by
  simpa [Instr.value] using Annotated.value_at graph env 508 (.input 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_509 (env : ℕ → ℝ) :
    Annotated.value graph env 509 = Annotated.value graph env 505 + Annotated.value graph env 508 := by
  simpa [Instr.value] using Annotated.value_at graph env 509 (.add 505 508)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_510 (env : ℕ → ℝ) :
    Annotated.value graph env 510 = Annotated.value graph env 382 + Annotated.value graph env 380 := by
  simpa [Instr.value] using Annotated.value_at graph env 510 (.add 382 380)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_511 (env : ℕ → ℝ) :
    Annotated.value graph env 511 = Annotated.value graph env 382 + Annotated.value graph env 379 := by
  simpa [Instr.value] using Annotated.value_at graph env 511 (.add 382 379)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_512 (env : ℕ → ℝ) :
    Annotated.value graph env 512 = Annotated.value graph env 456 + Annotated.value graph env 510 := by
  simpa [Instr.value] using Annotated.value_at graph env 512 (.add 456 510)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_513 (env : ℕ → ℝ) :
    Annotated.value graph env 513 = Annotated.value graph env 457 + Annotated.value graph env 511 := by
  simpa [Instr.value] using Annotated.value_at graph env 513 (.add 457 511)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_514 (env : ℕ → ℝ) :
    Annotated.value graph env 514 = Annotated.value graph env 38 * Annotated.value graph env 291 := by
  simpa [Instr.value] using Annotated.value_at graph env 514 (.mul 38 291)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_515 (env : ℕ → ℝ) :
    Annotated.value graph env 515 = Annotated.value graph env 514 + Annotated.value graph env 389 := by
  simpa [Instr.value] using Annotated.value_at graph env 515 (.add 514 389)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_516 (env : ℕ → ℝ) :
    Annotated.value graph env 516 = Annotated.value graph env 41 * Annotated.value graph env 291 := by
  simpa [Instr.value] using Annotated.value_at graph env 516 (.mul 41 291)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_517 (env : ℕ → ℝ) :
    Annotated.value graph env 517 = Annotated.value graph env 391 + Annotated.value graph env 516 := by
  simpa [Instr.value] using Annotated.value_at graph env 517 (.add 391 516)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_518 (env : ℕ → ℝ) :
    Annotated.value graph env 518 = Annotated.value graph env 512 + Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 518 (.add 512 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_519 (env : ℕ → ℝ) :
    Annotated.value graph env 519 = Annotated.value graph env 513 + Annotated.value graph env 517 := by
  simpa [Instr.value] using Annotated.value_at graph env 519 (.add 513 517)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_520 (env : ℕ → ℝ) :
    Annotated.value graph env 520 = Annotated.value graph env 59 * Annotated.value graph env 303 := by
  simpa [Instr.value] using Annotated.value_at graph env 520 (.mul 59 303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_521 (env : ℕ → ℝ) :
    Annotated.value graph env 521 = Annotated.value graph env 520 + Annotated.value graph env 398 := by
  simpa [Instr.value] using Annotated.value_at graph env 521 (.add 520 398)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_522 (env : ℕ → ℝ) :
    Annotated.value graph env 522 = Annotated.value graph env 62 * Annotated.value graph env 303 := by
  simpa [Instr.value] using Annotated.value_at graph env 522 (.mul 62 303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_523 (env : ℕ → ℝ) :
    Annotated.value graph env 523 = Annotated.value graph env 400 + Annotated.value graph env 522 := by
  simpa [Instr.value] using Annotated.value_at graph env 523 (.add 400 522)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_524 (env : ℕ → ℝ) :
    Annotated.value graph env 524 = Annotated.value graph env 518 + Annotated.value graph env 521 := by
  simpa [Instr.value] using Annotated.value_at graph env 524 (.add 518 521)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_525 (env : ℕ → ℝ) :
    Annotated.value graph env 525 = Annotated.value graph env 519 + Annotated.value graph env 523 := by
  simpa [Instr.value] using Annotated.value_at graph env 525 (.add 519 523)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_526 (env : ℕ → ℝ) :
    Annotated.value graph env 526 = Annotated.value graph env 87 * Annotated.value graph env 316 := by
  simpa [Instr.value] using Annotated.value_at graph env 526 (.mul 87 316)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_527 (env : ℕ → ℝ) :
    Annotated.value graph env 527 = Annotated.value graph env 526 + Annotated.value graph env 407 := by
  simpa [Instr.value] using Annotated.value_at graph env 527 (.add 526 407)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_528 (env : ℕ → ℝ) :
    Annotated.value graph env 528 = Annotated.value graph env 90 * Annotated.value graph env 316 := by
  simpa [Instr.value] using Annotated.value_at graph env 528 (.mul 90 316)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_529 (env : ℕ → ℝ) :
    Annotated.value graph env 529 = Annotated.value graph env 409 + Annotated.value graph env 528 := by
  simpa [Instr.value] using Annotated.value_at graph env 529 (.add 409 528)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_530 (env : ℕ → ℝ) :
    Annotated.value graph env 530 = Annotated.value graph env 524 + Annotated.value graph env 527 := by
  simpa [Instr.value] using Annotated.value_at graph env 530 (.add 524 527)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_531 (env : ℕ → ℝ) :
    Annotated.value graph env 531 = Annotated.value graph env 525 + Annotated.value graph env 529 := by
  simpa [Instr.value] using Annotated.value_at graph env 531 (.add 525 529)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_532 (env : ℕ → ℝ) :
    Annotated.value graph env 532 = Annotated.value graph env 122 * Annotated.value graph env 329 := by
  simpa [Instr.value] using Annotated.value_at graph env 532 (.mul 122 329)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_533 (env : ℕ → ℝ) :
    Annotated.value graph env 533 = Annotated.value graph env 532 + Annotated.value graph env 416 := by
  simpa [Instr.value] using Annotated.value_at graph env 533 (.add 532 416)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_534 (env : ℕ → ℝ) :
    Annotated.value graph env 534 = Annotated.value graph env 125 * Annotated.value graph env 329 := by
  simpa [Instr.value] using Annotated.value_at graph env 534 (.mul 125 329)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_535 (env : ℕ → ℝ) :
    Annotated.value graph env 535 = Annotated.value graph env 418 + Annotated.value graph env 534 := by
  simpa [Instr.value] using Annotated.value_at graph env 535 (.add 418 534)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_536 (env : ℕ → ℝ) :
    Annotated.value graph env 536 = Annotated.value graph env 530 + Annotated.value graph env 533 := by
  simpa [Instr.value] using Annotated.value_at graph env 536 (.add 530 533)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_537 (env : ℕ → ℝ) :
    Annotated.value graph env 537 = Annotated.value graph env 531 + Annotated.value graph env 535 := by
  simpa [Instr.value] using Annotated.value_at graph env 537 (.add 531 535)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_538 (env : ℕ → ℝ) :
    Annotated.value graph env 538 = Annotated.value graph env 164 * Annotated.value graph env 342 := by
  simpa [Instr.value] using Annotated.value_at graph env 538 (.mul 164 342)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_539 (env : ℕ → ℝ) :
    Annotated.value graph env 539 = Annotated.value graph env 538 + Annotated.value graph env 425 := by
  simpa [Instr.value] using Annotated.value_at graph env 539 (.add 538 425)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_540 (env : ℕ → ℝ) :
    Annotated.value graph env 540 = Annotated.value graph env 167 * Annotated.value graph env 342 := by
  simpa [Instr.value] using Annotated.value_at graph env 540 (.mul 167 342)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_541 (env : ℕ → ℝ) :
    Annotated.value graph env 541 = Annotated.value graph env 427 + Annotated.value graph env 540 := by
  simpa [Instr.value] using Annotated.value_at graph env 541 (.add 427 540)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_542 (env : ℕ → ℝ) :
    Annotated.value graph env 542 = Annotated.value graph env 536 + Annotated.value graph env 539 := by
  simpa [Instr.value] using Annotated.value_at graph env 542 (.add 536 539)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_543 (env : ℕ → ℝ) :
    Annotated.value graph env 543 = Annotated.value graph env 537 + Annotated.value graph env 541 := by
  simpa [Instr.value] using Annotated.value_at graph env 543 (.add 537 541)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_544 (env : ℕ → ℝ) :
    Annotated.value graph env 544 = Annotated.value graph env 213 * Annotated.value graph env 355 := by
  simpa [Instr.value] using Annotated.value_at graph env 544 (.mul 213 355)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_545 (env : ℕ → ℝ) :
    Annotated.value graph env 545 = Annotated.value graph env 544 + Annotated.value graph env 434 := by
  simpa [Instr.value] using Annotated.value_at graph env 545 (.add 544 434)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_546 (env : ℕ → ℝ) :
    Annotated.value graph env 546 = Annotated.value graph env 216 * Annotated.value graph env 355 := by
  simpa [Instr.value] using Annotated.value_at graph env 546 (.mul 216 355)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_547 (env : ℕ → ℝ) :
    Annotated.value graph env 547 = Annotated.value graph env 436 + Annotated.value graph env 546 := by
  simpa [Instr.value] using Annotated.value_at graph env 547 (.add 436 546)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_548 (env : ℕ → ℝ) :
    Annotated.value graph env 548 = Annotated.value graph env 542 + Annotated.value graph env 545 := by
  simpa [Instr.value] using Annotated.value_at graph env 548 (.add 542 545)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_549 (env : ℕ → ℝ) :
    Annotated.value graph env 549 = Annotated.value graph env 543 + Annotated.value graph env 547 := by
  simpa [Instr.value] using Annotated.value_at graph env 549 (.add 543 547)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_550 (env : ℕ → ℝ) :
    Annotated.value graph env 550 = Annotated.value graph env 269 * Annotated.value graph env 368 := by
  simpa [Instr.value] using Annotated.value_at graph env 550 (.mul 269 368)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_551 (env : ℕ → ℝ) :
    Annotated.value graph env 551 = Annotated.value graph env 550 + Annotated.value graph env 443 := by
  simpa [Instr.value] using Annotated.value_at graph env 551 (.add 550 443)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_552 (env : ℕ → ℝ) :
    Annotated.value graph env 552 = Annotated.value graph env 272 * Annotated.value graph env 368 := by
  simpa [Instr.value] using Annotated.value_at graph env 552 (.mul 272 368)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_553 (env : ℕ → ℝ) :
    Annotated.value graph env 553 = Annotated.value graph env 445 + Annotated.value graph env 552 := by
  simpa [Instr.value] using Annotated.value_at graph env 553 (.add 445 552)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_554 (env : ℕ → ℝ) :
    Annotated.value graph env 554 = Annotated.value graph env 548 + Annotated.value graph env 551 := by
  simpa [Instr.value] using Annotated.value_at graph env 554 (.add 548 551)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_555 (env : ℕ → ℝ) :
    Annotated.value graph env 555 = Annotated.value graph env 549 + Annotated.value graph env 553 := by
  simpa [Instr.value] using Annotated.value_at graph env 555 (.add 549 553)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_556 (env : ℕ → ℝ) :
    Annotated.value graph env 556 = env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 556 (.input 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_557 (env : ℕ → ℝ) :
    Annotated.value graph env 557 = Annotated.value graph env 554 + Annotated.value graph env 556 := by
  simpa [Instr.value] using Annotated.value_at graph env 557 (.add 554 556)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_558 (env : ℕ → ℝ) :
    Annotated.value graph env 558 = env 8 := by
  simpa [Instr.value] using Annotated.value_at graph env 558 (.input 8)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_559 (env : ℕ → ℝ) :
    Annotated.value graph env 559 = Annotated.value graph env 555 + Annotated.value graph env 558 := by
  simpa [Instr.value] using Annotated.value_at graph env 559 (.add 555 558)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_560 (env : ℕ → ℝ) :
    Annotated.value graph env 560 = Annotated.value graph env 451 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 560 (.pow 451 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_561 (env : ℕ → ℝ) :
    Annotated.value graph env 561 = Annotated.value graph env 453 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 561 (.pow 453 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_562 (env : ℕ → ℝ) :
    Annotated.value graph env 562 = Annotated.value graph env 560 + Annotated.value graph env 561 := by
  simpa [Instr.value] using Annotated.value_at graph env 562 (.add 560 561)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_563 (env : ℕ → ℝ) :
    Annotated.value graph env 563 = Annotated.value graph env 562 * Annotated.value graph env 273 := by
  simpa [Instr.value] using Annotated.value_at graph env 563 (.mul 562 273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_564 (env : ℕ → ℝ) :
    Annotated.value graph env 564 = Annotated.value graph env 2 * Annotated.value graph env 287 := by
  simpa [Instr.value] using Annotated.value_at graph env 564 (.mul 2 287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_565 (env : ℕ → ℝ) :
    Annotated.value graph env 565 = -Annotated.value graph env 453 := by
  simpa [Instr.value] using Annotated.value_at graph env 565 (.neg 453)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_566 (env : ℕ → ℝ) :
    Annotated.value graph env 566 = Annotated.value graph env 507 * Annotated.value graph env 451 := by
  simpa [Instr.value] using Annotated.value_at graph env 566 (.mul 507 451)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_567 (env : ℕ → ℝ) :
    Annotated.value graph env 567 = Annotated.value graph env 509 * Annotated.value graph env 565 := by
  simpa [Instr.value] using Annotated.value_at graph env 567 (.mul 509 565)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_568 (env : ℕ → ℝ) :
    Annotated.value graph env 568 = -Annotated.value graph env 567 := by
  simpa [Instr.value] using Annotated.value_at graph env 568 (.neg 567)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_569 (env : ℕ → ℝ) :
    Annotated.value graph env 569 = Annotated.value graph env 566 + Annotated.value graph env 568 := by
  simpa [Instr.value] using Annotated.value_at graph env 569 (.add 566 568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_570 (env : ℕ → ℝ) :
    Annotated.value graph env 570 = Annotated.value graph env 507 * Annotated.value graph env 565 := by
  simpa [Instr.value] using Annotated.value_at graph env 570 (.mul 507 565)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_571 (env : ℕ → ℝ) :
    Annotated.value graph env 571 = Annotated.value graph env 509 * Annotated.value graph env 451 := by
  simpa [Instr.value] using Annotated.value_at graph env 571 (.mul 509 451)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_572 (env : ℕ → ℝ) :
    Annotated.value graph env 572 = Annotated.value graph env 570 + Annotated.value graph env 571 := by
  simpa [Instr.value] using Annotated.value_at graph env 572 (.add 570 571)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_573 (env : ℕ → ℝ) :
    Annotated.value graph env 573 = Annotated.value graph env 564 * Annotated.value graph env 569 := by
  simpa [Instr.value] using Annotated.value_at graph env 573 (.mul 564 569)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_574 (env : ℕ → ℝ) :
    Annotated.value graph env 574 = Annotated.value graph env 563 + Annotated.value graph env 573 := by
  simpa [Instr.value] using Annotated.value_at graph env 574 (.add 563 573)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_575 (env : ℕ → ℝ) :
    Annotated.value graph env 575 = (16 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 575 (.integer 16)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_576 (env : ℕ → ℝ) :
    Annotated.value graph env 576 = Annotated.value graph env 569 * Annotated.value graph env 575 := by
  simpa [Instr.value] using Annotated.value_at graph env 576 (.mul 569 575)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_577 (env : ℕ → ℝ) :
    Annotated.value graph env 577 = Annotated.value graph env 557 * Annotated.value graph env 451 := by
  simpa [Instr.value] using Annotated.value_at graph env 577 (.mul 557 451)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_578 (env : ℕ → ℝ) :
    Annotated.value graph env 578 = Annotated.value graph env 559 * Annotated.value graph env 565 := by
  simpa [Instr.value] using Annotated.value_at graph env 578 (.mul 559 565)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_579 (env : ℕ → ℝ) :
    Annotated.value graph env 579 = -Annotated.value graph env 578 := by
  simpa [Instr.value] using Annotated.value_at graph env 579 (.neg 578)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_580 (env : ℕ → ℝ) :
    Annotated.value graph env 580 = Annotated.value graph env 577 + Annotated.value graph env 579 := by
  simpa [Instr.value] using Annotated.value_at graph env 580 (.add 577 579)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_581 (env : ℕ → ℝ) :
    Annotated.value graph env 581 = Annotated.value graph env 557 * Annotated.value graph env 565 := by
  simpa [Instr.value] using Annotated.value_at graph env 581 (.mul 557 565)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_582 (env : ℕ → ℝ) :
    Annotated.value graph env 582 = Annotated.value graph env 559 * Annotated.value graph env 451 := by
  simpa [Instr.value] using Annotated.value_at graph env 582 (.mul 559 451)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_583 (env : ℕ → ℝ) :
    Annotated.value graph env 583 = Annotated.value graph env 581 + Annotated.value graph env 582 := by
  simpa [Instr.value] using Annotated.value_at graph env 583 (.add 581 582)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_584 (env : ℕ → ℝ) :
    Annotated.value graph env 584 = Annotated.value graph env 507 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 584 (.pow 507 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_585 (env : ℕ → ℝ) :
    Annotated.value graph env 585 = Annotated.value graph env 509 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 585 (.pow 509 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_586 (env : ℕ → ℝ) :
    Annotated.value graph env 586 = Annotated.value graph env 584 + Annotated.value graph env 585 := by
  simpa [Instr.value] using Annotated.value_at graph env 586 (.add 584 585)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_587 (env : ℕ → ℝ) :
    Annotated.value graph env 587 = Annotated.value graph env 580 + Annotated.value graph env 586 := by
  simpa [Instr.value] using Annotated.value_at graph env 587 (.add 580 586)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_588 (env : ℕ → ℝ) :
    Annotated.value graph env 588 = Annotated.value graph env 564 * Annotated.value graph env 587 := by
  simpa [Instr.value] using Annotated.value_at graph env 588 (.mul 564 587)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_589 (env : ℕ → ℝ) :
    Annotated.value graph env 589 = Annotated.value graph env 576 + Annotated.value graph env 588 := by
  simpa [Instr.value] using Annotated.value_at graph env 589 (.add 576 588)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_590 (env : ℕ → ℝ) :
    Annotated.value graph env 590 = env 9 := by
  simpa [Instr.value] using Annotated.value_at graph env 590 (.input 9)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_591 (env : ℕ → ℝ) :
    Annotated.value graph env 591 = env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 591 (.input 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_592 (env : ℕ → ℝ) :
    Annotated.value graph env 592 = Annotated.value graph env 590 * Annotated.value graph env 574 := by
  simpa [Instr.value] using Annotated.value_at graph env 592 (.mul 590 574)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_593 (env : ℕ → ℝ) :
    Annotated.value graph env 593 = Annotated.value graph env 591 * Annotated.value graph env 589 := by
  simpa [Instr.value] using Annotated.value_at graph env 593 (.mul 591 589)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_594 (env : ℕ → ℝ) :
    Annotated.value graph env 594 = Annotated.value graph env 592 + Annotated.value graph env 593 := by
  simpa [Instr.value] using Annotated.value_at graph env 594 (.add 592 593)
    (by decide +kernel)
    (by simp [Instr.refs])

end Erdos513.Certificates.ThetaAngular
