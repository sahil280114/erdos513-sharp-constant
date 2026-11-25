import Erdos513.Certificates.SpectralMatrixIdentity

/-! Kernel-proved equations for the real instructions of the spectral DAG.
The generated statements are each checked against the actual graph table. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.Spectral
open Erdos513.Certificates.IntervalKernel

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
    Annotated.value graph env 3 = env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 3 (.input 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_4 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = (1 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 4 (.integer 1)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_5 (env : ℕ → ℝ) :
    Annotated.value graph env 5 = (0 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 5 (.integer 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_6 (env : ℕ → ℝ) :
    Annotated.value graph env 6 = Annotated.value graph env 1 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 6 (.pow 1 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_7 (env : ℕ → ℝ) :
    Annotated.value graph env 7 = -Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 7 (.neg 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_8 (env : ℕ → ℝ) :
    Annotated.value graph env 8 = Annotated.value graph env 6 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 8 (.add 6 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_9 (env : ℕ → ℝ) :
    Annotated.value graph env 9 = Annotated.value graph env 6 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 9 (.add 6 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_10 (env : ℕ → ℝ) :
    Annotated.value graph env 10 = 1 / Annotated.value graph env 9 := by
  simpa [Instr.value] using Annotated.value_at graph env 10 (.inv 9 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_11 (env : ℕ → ℝ) :
    Annotated.value graph env 11 = Annotated.value graph env 8 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 11 (.mul 8 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_12 (env : ℕ → ℝ) :
    Annotated.value graph env 12 = (2 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 12 (.integer 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_13 (env : ℕ → ℝ) :
    Annotated.value graph env 13 = Annotated.value graph env 1 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 13 (.mul 1 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_14 (env : ℕ → ℝ) :
    Annotated.value graph env 14 = Annotated.value graph env 13 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 14 (.mul 13 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_15 (env : ℕ → ℝ) :
    Annotated.value graph env 15 = Annotated.value graph env 11 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 15 (.mul 11 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_16 (env : ℕ → ℝ) :
    Annotated.value graph env 16 = Annotated.value graph env 14 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 16 (.mul 14 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_17 (env : ℕ → ℝ) :
    Annotated.value graph env 17 = -Annotated.value graph env 16 := by
  simpa [Instr.value] using Annotated.value_at graph env 17 (.neg 16)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_18 (env : ℕ → ℝ) :
    Annotated.value graph env 18 = Annotated.value graph env 15 + Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 18 (.add 15 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_19 (env : ℕ → ℝ) :
    Annotated.value graph env 19 = Annotated.value graph env 11 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 19 (.mul 11 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_20 (env : ℕ → ℝ) :
    Annotated.value graph env 20 = Annotated.value graph env 14 * Annotated.value graph env 0 := by
  simpa [Instr.value] using Annotated.value_at graph env 20 (.mul 14 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_21 (env : ℕ → ℝ) :
    Annotated.value graph env 21 = Annotated.value graph env 19 + Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 21 (.add 19 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_22 (env : ℕ → ℝ) :
    Annotated.value graph env 22 = Annotated.value graph env 4 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 22 (.mul 4 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_23 (env : ℕ → ℝ) :
    Annotated.value graph env 23 = Annotated.value graph env 5 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 23 (.mul 5 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_24 (env : ℕ → ℝ) :
    Annotated.value graph env 24 = -Annotated.value graph env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 24 (.neg 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_25 (env : ℕ → ℝ) :
    Annotated.value graph env 25 = Annotated.value graph env 22 + Annotated.value graph env 24 := by
  simpa [Instr.value] using Annotated.value_at graph env 25 (.add 22 24)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_26 (env : ℕ → ℝ) :
    Annotated.value graph env 26 = Annotated.value graph env 4 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 26 (.mul 4 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_27 (env : ℕ → ℝ) :
    Annotated.value graph env 27 = Annotated.value graph env 5 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 27 (.mul 5 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_28 (env : ℕ → ℝ) :
    Annotated.value graph env 28 = Annotated.value graph env 26 + Annotated.value graph env 27 := by
  simpa [Instr.value] using Annotated.value_at graph env 28 (.add 26 27)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_29 (env : ℕ → ℝ) :
    Annotated.value graph env 29 = Annotated.value graph env 25 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 29 (.mul 25 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_30 (env : ℕ → ℝ) :
    Annotated.value graph env 30 = Annotated.value graph env 28 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 30 (.mul 28 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_31 (env : ℕ → ℝ) :
    Annotated.value graph env 31 = -Annotated.value graph env 30 := by
  simpa [Instr.value] using Annotated.value_at graph env 31 (.neg 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_32 (env : ℕ → ℝ) :
    Annotated.value graph env 32 = Annotated.value graph env 29 + Annotated.value graph env 31 := by
  simpa [Instr.value] using Annotated.value_at graph env 32 (.add 29 31)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_33 (env : ℕ → ℝ) :
    Annotated.value graph env 33 = Annotated.value graph env 25 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 33 (.mul 25 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_34 (env : ℕ → ℝ) :
    Annotated.value graph env 34 = Annotated.value graph env 28 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 34 (.mul 28 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_35 (env : ℕ → ℝ) :
    Annotated.value graph env 35 = Annotated.value graph env 33 + Annotated.value graph env 34 := by
  simpa [Instr.value] using Annotated.value_at graph env 35 (.add 33 34)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_36 (env : ℕ → ℝ) :
    Annotated.value graph env 36 = Annotated.value graph env 32 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 36 (.mul 32 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_37 (env : ℕ → ℝ) :
    Annotated.value graph env 37 = Annotated.value graph env 35 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 37 (.mul 35 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_38 (env : ℕ → ℝ) :
    Annotated.value graph env 38 = -Annotated.value graph env 37 := by
  simpa [Instr.value] using Annotated.value_at graph env 38 (.neg 37)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_39 (env : ℕ → ℝ) :
    Annotated.value graph env 39 = Annotated.value graph env 36 + Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 39 (.add 36 38)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_40 (env : ℕ → ℝ) :
    Annotated.value graph env 40 = Annotated.value graph env 32 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 40 (.mul 32 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_41 (env : ℕ → ℝ) :
    Annotated.value graph env 41 = Annotated.value graph env 35 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 41 (.mul 35 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_42 (env : ℕ → ℝ) :
    Annotated.value graph env 42 = Annotated.value graph env 40 + Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 42 (.add 40 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_43 (env : ℕ → ℝ) :
    Annotated.value graph env 43 = Annotated.value graph env 39 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 43 (.mul 39 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_44 (env : ℕ → ℝ) :
    Annotated.value graph env 44 = Annotated.value graph env 42 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 44 (.mul 42 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_45 (env : ℕ → ℝ) :
    Annotated.value graph env 45 = -Annotated.value graph env 44 := by
  simpa [Instr.value] using Annotated.value_at graph env 45 (.neg 44)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_46 (env : ℕ → ℝ) :
    Annotated.value graph env 46 = Annotated.value graph env 43 + Annotated.value graph env 45 := by
  simpa [Instr.value] using Annotated.value_at graph env 46 (.add 43 45)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_47 (env : ℕ → ℝ) :
    Annotated.value graph env 47 = Annotated.value graph env 39 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 47 (.mul 39 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_48 (env : ℕ → ℝ) :
    Annotated.value graph env 48 = Annotated.value graph env 42 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 48 (.mul 42 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_49 (env : ℕ → ℝ) :
    Annotated.value graph env 49 = Annotated.value graph env 47 + Annotated.value graph env 48 := by
  simpa [Instr.value] using Annotated.value_at graph env 49 (.add 47 48)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_50 (env : ℕ → ℝ) :
    Annotated.value graph env 50 = Annotated.value graph env 46 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 50 (.mul 46 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_51 (env : ℕ → ℝ) :
    Annotated.value graph env 51 = Annotated.value graph env 49 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 51 (.mul 49 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_52 (env : ℕ → ℝ) :
    Annotated.value graph env 52 = -Annotated.value graph env 51 := by
  simpa [Instr.value] using Annotated.value_at graph env 52 (.neg 51)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_53 (env : ℕ → ℝ) :
    Annotated.value graph env 53 = Annotated.value graph env 50 + Annotated.value graph env 52 := by
  simpa [Instr.value] using Annotated.value_at graph env 53 (.add 50 52)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_54 (env : ℕ → ℝ) :
    Annotated.value graph env 54 = Annotated.value graph env 46 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 54 (.mul 46 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_55 (env : ℕ → ℝ) :
    Annotated.value graph env 55 = Annotated.value graph env 49 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 55 (.mul 49 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_56 (env : ℕ → ℝ) :
    Annotated.value graph env 56 = Annotated.value graph env 54 + Annotated.value graph env 55 := by
  simpa [Instr.value] using Annotated.value_at graph env 56 (.add 54 55)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_57 (env : ℕ → ℝ) :
    Annotated.value graph env 57 = Annotated.value graph env 53 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 57 (.mul 53 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_58 (env : ℕ → ℝ) :
    Annotated.value graph env 58 = Annotated.value graph env 56 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 58 (.mul 56 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_59 (env : ℕ → ℝ) :
    Annotated.value graph env 59 = -Annotated.value graph env 58 := by
  simpa [Instr.value] using Annotated.value_at graph env 59 (.neg 58)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_60 (env : ℕ → ℝ) :
    Annotated.value graph env 60 = Annotated.value graph env 57 + Annotated.value graph env 59 := by
  simpa [Instr.value] using Annotated.value_at graph env 60 (.add 57 59)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_61 (env : ℕ → ℝ) :
    Annotated.value graph env 61 = Annotated.value graph env 53 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 61 (.mul 53 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_62 (env : ℕ → ℝ) :
    Annotated.value graph env 62 = Annotated.value graph env 56 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 62 (.mul 56 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_63 (env : ℕ → ℝ) :
    Annotated.value graph env 63 = Annotated.value graph env 61 + Annotated.value graph env 62 := by
  simpa [Instr.value] using Annotated.value_at graph env 63 (.add 61 62)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_64 (env : ℕ → ℝ) :
    Annotated.value graph env 64 = Annotated.value graph env 60 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 64 (.mul 60 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_65 (env : ℕ → ℝ) :
    Annotated.value graph env 65 = Annotated.value graph env 63 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 65 (.mul 63 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_66 (env : ℕ → ℝ) :
    Annotated.value graph env 66 = -Annotated.value graph env 65 := by
  simpa [Instr.value] using Annotated.value_at graph env 66 (.neg 65)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_67 (env : ℕ → ℝ) :
    Annotated.value graph env 67 = Annotated.value graph env 64 + Annotated.value graph env 66 := by
  simpa [Instr.value] using Annotated.value_at graph env 67 (.add 64 66)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_68 (env : ℕ → ℝ) :
    Annotated.value graph env 68 = Annotated.value graph env 60 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 68 (.mul 60 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_69 (env : ℕ → ℝ) :
    Annotated.value graph env 69 = Annotated.value graph env 63 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 69 (.mul 63 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_70 (env : ℕ → ℝ) :
    Annotated.value graph env 70 = Annotated.value graph env 68 + Annotated.value graph env 69 := by
  simpa [Instr.value] using Annotated.value_at graph env 70 (.add 68 69)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_71 (env : ℕ → ℝ) :
    Annotated.value graph env 71 = Annotated.value graph env 67 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 71 (.mul 67 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_72 (env : ℕ → ℝ) :
    Annotated.value graph env 72 = Annotated.value graph env 70 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 72 (.mul 70 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_73 (env : ℕ → ℝ) :
    Annotated.value graph env 73 = -Annotated.value graph env 72 := by
  simpa [Instr.value] using Annotated.value_at graph env 73 (.neg 72)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_74 (env : ℕ → ℝ) :
    Annotated.value graph env 74 = Annotated.value graph env 71 + Annotated.value graph env 73 := by
  simpa [Instr.value] using Annotated.value_at graph env 74 (.add 71 73)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_75 (env : ℕ → ℝ) :
    Annotated.value graph env 75 = Annotated.value graph env 67 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 75 (.mul 67 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_76 (env : ℕ → ℝ) :
    Annotated.value graph env 76 = Annotated.value graph env 70 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 76 (.mul 70 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_77 (env : ℕ → ℝ) :
    Annotated.value graph env 77 = Annotated.value graph env 75 + Annotated.value graph env 76 := by
  simpa [Instr.value] using Annotated.value_at graph env 77 (.add 75 76)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_78 (env : ℕ → ℝ) :
    Annotated.value graph env 78 = Annotated.value graph env 74 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 78 (.mul 74 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_79 (env : ℕ → ℝ) :
    Annotated.value graph env 79 = Annotated.value graph env 77 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 79 (.mul 77 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_80 (env : ℕ → ℝ) :
    Annotated.value graph env 80 = -Annotated.value graph env 79 := by
  simpa [Instr.value] using Annotated.value_at graph env 80 (.neg 79)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_81 (env : ℕ → ℝ) :
    Annotated.value graph env 81 = Annotated.value graph env 78 + Annotated.value graph env 80 := by
  simpa [Instr.value] using Annotated.value_at graph env 81 (.add 78 80)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_82 (env : ℕ → ℝ) :
    Annotated.value graph env 82 = Annotated.value graph env 74 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 82 (.mul 74 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_83 (env : ℕ → ℝ) :
    Annotated.value graph env 83 = Annotated.value graph env 77 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 83 (.mul 77 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_84 (env : ℕ → ℝ) :
    Annotated.value graph env 84 = Annotated.value graph env 82 + Annotated.value graph env 83 := by
  simpa [Instr.value] using Annotated.value_at graph env 84 (.add 82 83)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_85 (env : ℕ → ℝ) :
    Annotated.value graph env 85 = Annotated.value graph env 81 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 85 (.mul 81 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_86 (env : ℕ → ℝ) :
    Annotated.value graph env 86 = Annotated.value graph env 84 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 86 (.mul 84 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_87 (env : ℕ → ℝ) :
    Annotated.value graph env 87 = -Annotated.value graph env 86 := by
  simpa [Instr.value] using Annotated.value_at graph env 87 (.neg 86)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_88 (env : ℕ → ℝ) :
    Annotated.value graph env 88 = Annotated.value graph env 85 + Annotated.value graph env 87 := by
  simpa [Instr.value] using Annotated.value_at graph env 88 (.add 85 87)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_89 (env : ℕ → ℝ) :
    Annotated.value graph env 89 = Annotated.value graph env 81 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 89 (.mul 81 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_90 (env : ℕ → ℝ) :
    Annotated.value graph env 90 = Annotated.value graph env 84 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 90 (.mul 84 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_91 (env : ℕ → ℝ) :
    Annotated.value graph env 91 = Annotated.value graph env 89 + Annotated.value graph env 90 := by
  simpa [Instr.value] using Annotated.value_at graph env 91 (.add 89 90)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_92 (env : ℕ → ℝ) :
    Annotated.value graph env 92 = Annotated.value graph env 88 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 92 (.mul 88 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_93 (env : ℕ → ℝ) :
    Annotated.value graph env 93 = Annotated.value graph env 91 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 93 (.mul 91 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_94 (env : ℕ → ℝ) :
    Annotated.value graph env 94 = -Annotated.value graph env 93 := by
  simpa [Instr.value] using Annotated.value_at graph env 94 (.neg 93)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_95 (env : ℕ → ℝ) :
    Annotated.value graph env 95 = Annotated.value graph env 92 + Annotated.value graph env 94 := by
  simpa [Instr.value] using Annotated.value_at graph env 95 (.add 92 94)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_96 (env : ℕ → ℝ) :
    Annotated.value graph env 96 = Annotated.value graph env 88 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 96 (.mul 88 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_97 (env : ℕ → ℝ) :
    Annotated.value graph env 97 = Annotated.value graph env 91 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 97 (.mul 91 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_98 (env : ℕ → ℝ) :
    Annotated.value graph env 98 = Annotated.value graph env 96 + Annotated.value graph env 97 := by
  simpa [Instr.value] using Annotated.value_at graph env 98 (.add 96 97)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_99 (env : ℕ → ℝ) :
    Annotated.value graph env 99 = Annotated.value graph env 95 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 99 (.mul 95 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_100 (env : ℕ → ℝ) :
    Annotated.value graph env 100 = Annotated.value graph env 98 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 100 (.mul 98 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_101 (env : ℕ → ℝ) :
    Annotated.value graph env 101 = -Annotated.value graph env 100 := by
  simpa [Instr.value] using Annotated.value_at graph env 101 (.neg 100)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_102 (env : ℕ → ℝ) :
    Annotated.value graph env 102 = Annotated.value graph env 99 + Annotated.value graph env 101 := by
  simpa [Instr.value] using Annotated.value_at graph env 102 (.add 99 101)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_103 (env : ℕ → ℝ) :
    Annotated.value graph env 103 = Annotated.value graph env 95 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 103 (.mul 95 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_104 (env : ℕ → ℝ) :
    Annotated.value graph env 104 = Annotated.value graph env 98 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 104 (.mul 98 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_105 (env : ℕ → ℝ) :
    Annotated.value graph env 105 = Annotated.value graph env 103 + Annotated.value graph env 104 := by
  simpa [Instr.value] using Annotated.value_at graph env 105 (.add 103 104)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_106 (env : ℕ → ℝ) :
    Annotated.value graph env 106 = Annotated.value graph env 102 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 106 (.mul 102 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_107 (env : ℕ → ℝ) :
    Annotated.value graph env 107 = Annotated.value graph env 105 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 107 (.mul 105 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_108 (env : ℕ → ℝ) :
    Annotated.value graph env 108 = -Annotated.value graph env 107 := by
  simpa [Instr.value] using Annotated.value_at graph env 108 (.neg 107)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_109 (env : ℕ → ℝ) :
    Annotated.value graph env 109 = Annotated.value graph env 106 + Annotated.value graph env 108 := by
  simpa [Instr.value] using Annotated.value_at graph env 109 (.add 106 108)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_110 (env : ℕ → ℝ) :
    Annotated.value graph env 110 = Annotated.value graph env 102 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 110 (.mul 102 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_111 (env : ℕ → ℝ) :
    Annotated.value graph env 111 = Annotated.value graph env 105 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 111 (.mul 105 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_112 (env : ℕ → ℝ) :
    Annotated.value graph env 112 = Annotated.value graph env 110 + Annotated.value graph env 111 := by
  simpa [Instr.value] using Annotated.value_at graph env 112 (.add 110 111)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_113 (env : ℕ → ℝ) :
    Annotated.value graph env 113 = Annotated.value graph env 109 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 113 (.mul 109 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_114 (env : ℕ → ℝ) :
    Annotated.value graph env 114 = Annotated.value graph env 112 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 114 (.mul 112 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_115 (env : ℕ → ℝ) :
    Annotated.value graph env 115 = -Annotated.value graph env 114 := by
  simpa [Instr.value] using Annotated.value_at graph env 115 (.neg 114)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_116 (env : ℕ → ℝ) :
    Annotated.value graph env 116 = Annotated.value graph env 113 + Annotated.value graph env 115 := by
  simpa [Instr.value] using Annotated.value_at graph env 116 (.add 113 115)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_117 (env : ℕ → ℝ) :
    Annotated.value graph env 117 = Annotated.value graph env 109 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 117 (.mul 109 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_118 (env : ℕ → ℝ) :
    Annotated.value graph env 118 = Annotated.value graph env 112 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 118 (.mul 112 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_119 (env : ℕ → ℝ) :
    Annotated.value graph env 119 = Annotated.value graph env 117 + Annotated.value graph env 118 := by
  simpa [Instr.value] using Annotated.value_at graph env 119 (.add 117 118)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_120 (env : ℕ → ℝ) :
    Annotated.value graph env 120 = Annotated.value graph env 116 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 120 (.mul 116 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_121 (env : ℕ → ℝ) :
    Annotated.value graph env 121 = Annotated.value graph env 119 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 121 (.mul 119 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_122 (env : ℕ → ℝ) :
    Annotated.value graph env 122 = -Annotated.value graph env 121 := by
  simpa [Instr.value] using Annotated.value_at graph env 122 (.neg 121)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_123 (env : ℕ → ℝ) :
    Annotated.value graph env 123 = Annotated.value graph env 120 + Annotated.value graph env 122 := by
  simpa [Instr.value] using Annotated.value_at graph env 123 (.add 120 122)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_124 (env : ℕ → ℝ) :
    Annotated.value graph env 124 = Annotated.value graph env 116 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 124 (.mul 116 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_125 (env : ℕ → ℝ) :
    Annotated.value graph env 125 = Annotated.value graph env 119 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 125 (.mul 119 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_126 (env : ℕ → ℝ) :
    Annotated.value graph env 126 = Annotated.value graph env 124 + Annotated.value graph env 125 := by
  simpa [Instr.value] using Annotated.value_at graph env 126 (.add 124 125)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_127 (env : ℕ → ℝ) :
    Annotated.value graph env 127 = Annotated.value graph env 123 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 127 (.mul 123 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_128 (env : ℕ → ℝ) :
    Annotated.value graph env 128 = Annotated.value graph env 126 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 128 (.mul 126 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_129 (env : ℕ → ℝ) :
    Annotated.value graph env 129 = -Annotated.value graph env 128 := by
  simpa [Instr.value] using Annotated.value_at graph env 129 (.neg 128)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_130 (env : ℕ → ℝ) :
    Annotated.value graph env 130 = Annotated.value graph env 127 + Annotated.value graph env 129 := by
  simpa [Instr.value] using Annotated.value_at graph env 130 (.add 127 129)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_131 (env : ℕ → ℝ) :
    Annotated.value graph env 131 = Annotated.value graph env 123 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 131 (.mul 123 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_132 (env : ℕ → ℝ) :
    Annotated.value graph env 132 = Annotated.value graph env 126 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 132 (.mul 126 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_133 (env : ℕ → ℝ) :
    Annotated.value graph env 133 = Annotated.value graph env 131 + Annotated.value graph env 132 := by
  simpa [Instr.value] using Annotated.value_at graph env 133 (.add 131 132)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_134 (env : ℕ → ℝ) :
    Annotated.value graph env 134 = Annotated.value graph env 130 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 134 (.mul 130 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_135 (env : ℕ → ℝ) :
    Annotated.value graph env 135 = Annotated.value graph env 133 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 135 (.mul 133 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_136 (env : ℕ → ℝ) :
    Annotated.value graph env 136 = -Annotated.value graph env 135 := by
  simpa [Instr.value] using Annotated.value_at graph env 136 (.neg 135)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_137 (env : ℕ → ℝ) :
    Annotated.value graph env 137 = Annotated.value graph env 134 + Annotated.value graph env 136 := by
  simpa [Instr.value] using Annotated.value_at graph env 137 (.add 134 136)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_138 (env : ℕ → ℝ) :
    Annotated.value graph env 138 = Annotated.value graph env 130 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 138 (.mul 130 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_139 (env : ℕ → ℝ) :
    Annotated.value graph env 139 = Annotated.value graph env 133 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 139 (.mul 133 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_140 (env : ℕ → ℝ) :
    Annotated.value graph env 140 = Annotated.value graph env 138 + Annotated.value graph env 139 := by
  simpa [Instr.value] using Annotated.value_at graph env 140 (.add 138 139)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_141 (env : ℕ → ℝ) :
    Annotated.value graph env 141 = Annotated.value graph env 137 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 141 (.mul 137 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_142 (env : ℕ → ℝ) :
    Annotated.value graph env 142 = Annotated.value graph env 140 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 142 (.mul 140 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_143 (env : ℕ → ℝ) :
    Annotated.value graph env 143 = -Annotated.value graph env 142 := by
  simpa [Instr.value] using Annotated.value_at graph env 143 (.neg 142)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_144 (env : ℕ → ℝ) :
    Annotated.value graph env 144 = Annotated.value graph env 141 + Annotated.value graph env 143 := by
  simpa [Instr.value] using Annotated.value_at graph env 144 (.add 141 143)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_145 (env : ℕ → ℝ) :
    Annotated.value graph env 145 = Annotated.value graph env 137 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 145 (.mul 137 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_146 (env : ℕ → ℝ) :
    Annotated.value graph env 146 = Annotated.value graph env 140 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 146 (.mul 140 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_147 (env : ℕ → ℝ) :
    Annotated.value graph env 147 = Annotated.value graph env 145 + Annotated.value graph env 146 := by
  simpa [Instr.value] using Annotated.value_at graph env 147 (.add 145 146)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_148 (env : ℕ → ℝ) :
    Annotated.value graph env 148 = Annotated.value graph env 144 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 148 (.mul 144 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_149 (env : ℕ → ℝ) :
    Annotated.value graph env 149 = Annotated.value graph env 147 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 149 (.mul 147 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_150 (env : ℕ → ℝ) :
    Annotated.value graph env 150 = -Annotated.value graph env 149 := by
  simpa [Instr.value] using Annotated.value_at graph env 150 (.neg 149)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_151 (env : ℕ → ℝ) :
    Annotated.value graph env 151 = Annotated.value graph env 148 + Annotated.value graph env 150 := by
  simpa [Instr.value] using Annotated.value_at graph env 151 (.add 148 150)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_152 (env : ℕ → ℝ) :
    Annotated.value graph env 152 = Annotated.value graph env 144 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 152 (.mul 144 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_153 (env : ℕ → ℝ) :
    Annotated.value graph env 153 = Annotated.value graph env 147 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 153 (.mul 147 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_154 (env : ℕ → ℝ) :
    Annotated.value graph env 154 = Annotated.value graph env 152 + Annotated.value graph env 153 := by
  simpa [Instr.value] using Annotated.value_at graph env 154 (.add 152 153)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_155 (env : ℕ → ℝ) :
    Annotated.value graph env 155 = Annotated.value graph env 151 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 155 (.mul 151 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_156 (env : ℕ → ℝ) :
    Annotated.value graph env 156 = Annotated.value graph env 154 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 156 (.mul 154 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_157 (env : ℕ → ℝ) :
    Annotated.value graph env 157 = -Annotated.value graph env 156 := by
  simpa [Instr.value] using Annotated.value_at graph env 157 (.neg 156)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_158 (env : ℕ → ℝ) :
    Annotated.value graph env 158 = Annotated.value graph env 155 + Annotated.value graph env 157 := by
  simpa [Instr.value] using Annotated.value_at graph env 158 (.add 155 157)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_159 (env : ℕ → ℝ) :
    Annotated.value graph env 159 = Annotated.value graph env 151 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 159 (.mul 151 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_160 (env : ℕ → ℝ) :
    Annotated.value graph env 160 = Annotated.value graph env 154 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 160 (.mul 154 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_161 (env : ℕ → ℝ) :
    Annotated.value graph env 161 = Annotated.value graph env 159 + Annotated.value graph env 160 := by
  simpa [Instr.value] using Annotated.value_at graph env 161 (.add 159 160)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_162 (env : ℕ → ℝ) :
    Annotated.value graph env 162 = Annotated.value graph env 158 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 162 (.mul 158 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_163 (env : ℕ → ℝ) :
    Annotated.value graph env 163 = Annotated.value graph env 161 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 163 (.mul 161 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_164 (env : ℕ → ℝ) :
    Annotated.value graph env 164 = -Annotated.value graph env 163 := by
  simpa [Instr.value] using Annotated.value_at graph env 164 (.neg 163)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_165 (env : ℕ → ℝ) :
    Annotated.value graph env 165 = Annotated.value graph env 162 + Annotated.value graph env 164 := by
  simpa [Instr.value] using Annotated.value_at graph env 165 (.add 162 164)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_166 (env : ℕ → ℝ) :
    Annotated.value graph env 166 = Annotated.value graph env 158 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 166 (.mul 158 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_167 (env : ℕ → ℝ) :
    Annotated.value graph env 167 = Annotated.value graph env 161 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 167 (.mul 161 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_168 (env : ℕ → ℝ) :
    Annotated.value graph env 168 = Annotated.value graph env 166 + Annotated.value graph env 167 := by
  simpa [Instr.value] using Annotated.value_at graph env 168 (.add 166 167)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_169 (env : ℕ → ℝ) :
    Annotated.value graph env 169 = Annotated.value graph env 165 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 169 (.mul 165 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_170 (env : ℕ → ℝ) :
    Annotated.value graph env 170 = Annotated.value graph env 168 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 170 (.mul 168 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_171 (env : ℕ → ℝ) :
    Annotated.value graph env 171 = -Annotated.value graph env 170 := by
  simpa [Instr.value] using Annotated.value_at graph env 171 (.neg 170)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_172 (env : ℕ → ℝ) :
    Annotated.value graph env 172 = Annotated.value graph env 169 + Annotated.value graph env 171 := by
  simpa [Instr.value] using Annotated.value_at graph env 172 (.add 169 171)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_173 (env : ℕ → ℝ) :
    Annotated.value graph env 173 = Annotated.value graph env 165 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 173 (.mul 165 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_174 (env : ℕ → ℝ) :
    Annotated.value graph env 174 = Annotated.value graph env 168 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 174 (.mul 168 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_175 (env : ℕ → ℝ) :
    Annotated.value graph env 175 = Annotated.value graph env 173 + Annotated.value graph env 174 := by
  simpa [Instr.value] using Annotated.value_at graph env 175 (.add 173 174)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_176 (env : ℕ → ℝ) :
    Annotated.value graph env 176 = Annotated.value graph env 172 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 176 (.mul 172 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_177 (env : ℕ → ℝ) :
    Annotated.value graph env 177 = Annotated.value graph env 175 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 177 (.mul 175 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_178 (env : ℕ → ℝ) :
    Annotated.value graph env 178 = -Annotated.value graph env 177 := by
  simpa [Instr.value] using Annotated.value_at graph env 178 (.neg 177)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_179 (env : ℕ → ℝ) :
    Annotated.value graph env 179 = Annotated.value graph env 176 + Annotated.value graph env 178 := by
  simpa [Instr.value] using Annotated.value_at graph env 179 (.add 176 178)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_180 (env : ℕ → ℝ) :
    Annotated.value graph env 180 = Annotated.value graph env 172 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 180 (.mul 172 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_181 (env : ℕ → ℝ) :
    Annotated.value graph env 181 = Annotated.value graph env 175 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 181 (.mul 175 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_182 (env : ℕ → ℝ) :
    Annotated.value graph env 182 = Annotated.value graph env 180 + Annotated.value graph env 181 := by
  simpa [Instr.value] using Annotated.value_at graph env 182 (.add 180 181)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_183 (env : ℕ → ℝ) :
    Annotated.value graph env 183 = Annotated.value graph env 179 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 183 (.mul 179 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_184 (env : ℕ → ℝ) :
    Annotated.value graph env 184 = Annotated.value graph env 182 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 184 (.mul 182 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_185 (env : ℕ → ℝ) :
    Annotated.value graph env 185 = -Annotated.value graph env 184 := by
  simpa [Instr.value] using Annotated.value_at graph env 185 (.neg 184)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_186 (env : ℕ → ℝ) :
    Annotated.value graph env 186 = Annotated.value graph env 183 + Annotated.value graph env 185 := by
  simpa [Instr.value] using Annotated.value_at graph env 186 (.add 183 185)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_187 (env : ℕ → ℝ) :
    Annotated.value graph env 187 = Annotated.value graph env 179 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 187 (.mul 179 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_188 (env : ℕ → ℝ) :
    Annotated.value graph env 188 = Annotated.value graph env 182 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 188 (.mul 182 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_189 (env : ℕ → ℝ) :
    Annotated.value graph env 189 = Annotated.value graph env 187 + Annotated.value graph env 188 := by
  simpa [Instr.value] using Annotated.value_at graph env 189 (.add 187 188)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_190 (env : ℕ → ℝ) :
    Annotated.value graph env 190 = Annotated.value graph env 186 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 190 (.mul 186 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_191 (env : ℕ → ℝ) :
    Annotated.value graph env 191 = Annotated.value graph env 189 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 191 (.mul 189 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_192 (env : ℕ → ℝ) :
    Annotated.value graph env 192 = -Annotated.value graph env 191 := by
  simpa [Instr.value] using Annotated.value_at graph env 192 (.neg 191)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_193 (env : ℕ → ℝ) :
    Annotated.value graph env 193 = Annotated.value graph env 190 + Annotated.value graph env 192 := by
  simpa [Instr.value] using Annotated.value_at graph env 193 (.add 190 192)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_194 (env : ℕ → ℝ) :
    Annotated.value graph env 194 = Annotated.value graph env 186 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 194 (.mul 186 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_195 (env : ℕ → ℝ) :
    Annotated.value graph env 195 = Annotated.value graph env 189 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 195 (.mul 189 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_196 (env : ℕ → ℝ) :
    Annotated.value graph env 196 = Annotated.value graph env 194 + Annotated.value graph env 195 := by
  simpa [Instr.value] using Annotated.value_at graph env 196 (.add 194 195)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_197 (env : ℕ → ℝ) :
    Annotated.value graph env 197 = Annotated.value graph env 193 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 197 (.mul 193 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_198 (env : ℕ → ℝ) :
    Annotated.value graph env 198 = Annotated.value graph env 196 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 198 (.mul 196 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_199 (env : ℕ → ℝ) :
    Annotated.value graph env 199 = -Annotated.value graph env 198 := by
  simpa [Instr.value] using Annotated.value_at graph env 199 (.neg 198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_200 (env : ℕ → ℝ) :
    Annotated.value graph env 200 = Annotated.value graph env 197 + Annotated.value graph env 199 := by
  simpa [Instr.value] using Annotated.value_at graph env 200 (.add 197 199)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_201 (env : ℕ → ℝ) :
    Annotated.value graph env 201 = Annotated.value graph env 193 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 201 (.mul 193 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_202 (env : ℕ → ℝ) :
    Annotated.value graph env 202 = Annotated.value graph env 196 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 202 (.mul 196 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_203 (env : ℕ → ℝ) :
    Annotated.value graph env 203 = Annotated.value graph env 201 + Annotated.value graph env 202 := by
  simpa [Instr.value] using Annotated.value_at graph env 203 (.add 201 202)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_204 (env : ℕ → ℝ) :
    Annotated.value graph env 204 = Annotated.value graph env 200 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 204 (.mul 200 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_205 (env : ℕ → ℝ) :
    Annotated.value graph env 205 = Annotated.value graph env 203 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 205 (.mul 203 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_206 (env : ℕ → ℝ) :
    Annotated.value graph env 206 = -Annotated.value graph env 205 := by
  simpa [Instr.value] using Annotated.value_at graph env 206 (.neg 205)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_207 (env : ℕ → ℝ) :
    Annotated.value graph env 207 = Annotated.value graph env 204 + Annotated.value graph env 206 := by
  simpa [Instr.value] using Annotated.value_at graph env 207 (.add 204 206)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_208 (env : ℕ → ℝ) :
    Annotated.value graph env 208 = Annotated.value graph env 200 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 208 (.mul 200 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_209 (env : ℕ → ℝ) :
    Annotated.value graph env 209 = Annotated.value graph env 203 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 209 (.mul 203 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_210 (env : ℕ → ℝ) :
    Annotated.value graph env 210 = Annotated.value graph env 208 + Annotated.value graph env 209 := by
  simpa [Instr.value] using Annotated.value_at graph env 210 (.add 208 209)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_211 (env : ℕ → ℝ) :
    Annotated.value graph env 211 = Annotated.value graph env 207 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 211 (.mul 207 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_212 (env : ℕ → ℝ) :
    Annotated.value graph env 212 = Annotated.value graph env 210 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 212 (.mul 210 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_213 (env : ℕ → ℝ) :
    Annotated.value graph env 213 = -Annotated.value graph env 212 := by
  simpa [Instr.value] using Annotated.value_at graph env 213 (.neg 212)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_214 (env : ℕ → ℝ) :
    Annotated.value graph env 214 = Annotated.value graph env 211 + Annotated.value graph env 213 := by
  simpa [Instr.value] using Annotated.value_at graph env 214 (.add 211 213)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_215 (env : ℕ → ℝ) :
    Annotated.value graph env 215 = Annotated.value graph env 207 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 215 (.mul 207 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_216 (env : ℕ → ℝ) :
    Annotated.value graph env 216 = Annotated.value graph env 210 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 216 (.mul 210 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_217 (env : ℕ → ℝ) :
    Annotated.value graph env 217 = Annotated.value graph env 215 + Annotated.value graph env 216 := by
  simpa [Instr.value] using Annotated.value_at graph env 217 (.add 215 216)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_218 (env : ℕ → ℝ) :
    Annotated.value graph env 218 = Annotated.value graph env 214 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 218 (.mul 214 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_219 (env : ℕ → ℝ) :
    Annotated.value graph env 219 = Annotated.value graph env 217 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 219 (.mul 217 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_220 (env : ℕ → ℝ) :
    Annotated.value graph env 220 = -Annotated.value graph env 219 := by
  simpa [Instr.value] using Annotated.value_at graph env 220 (.neg 219)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_221 (env : ℕ → ℝ) :
    Annotated.value graph env 221 = Annotated.value graph env 218 + Annotated.value graph env 220 := by
  simpa [Instr.value] using Annotated.value_at graph env 221 (.add 218 220)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_222 (env : ℕ → ℝ) :
    Annotated.value graph env 222 = Annotated.value graph env 214 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 222 (.mul 214 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_223 (env : ℕ → ℝ) :
    Annotated.value graph env 223 = Annotated.value graph env 217 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 223 (.mul 217 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_224 (env : ℕ → ℝ) :
    Annotated.value graph env 224 = Annotated.value graph env 222 + Annotated.value graph env 223 := by
  simpa [Instr.value] using Annotated.value_at graph env 224 (.add 222 223)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_225 (env : ℕ → ℝ) :
    Annotated.value graph env 225 = Annotated.value graph env 221 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 225 (.mul 221 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_226 (env : ℕ → ℝ) :
    Annotated.value graph env 226 = Annotated.value graph env 224 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 226 (.mul 224 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_227 (env : ℕ → ℝ) :
    Annotated.value graph env 227 = -Annotated.value graph env 226 := by
  simpa [Instr.value] using Annotated.value_at graph env 227 (.neg 226)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_228 (env : ℕ → ℝ) :
    Annotated.value graph env 228 = Annotated.value graph env 225 + Annotated.value graph env 227 := by
  simpa [Instr.value] using Annotated.value_at graph env 228 (.add 225 227)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_229 (env : ℕ → ℝ) :
    Annotated.value graph env 229 = Annotated.value graph env 221 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 229 (.mul 221 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_230 (env : ℕ → ℝ) :
    Annotated.value graph env 230 = Annotated.value graph env 224 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 230 (.mul 224 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_231 (env : ℕ → ℝ) :
    Annotated.value graph env 231 = Annotated.value graph env 229 + Annotated.value graph env 230 := by
  simpa [Instr.value] using Annotated.value_at graph env 231 (.add 229 230)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_232 (env : ℕ → ℝ) :
    Annotated.value graph env 232 = Annotated.value graph env 228 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 232 (.mul 228 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_233 (env : ℕ → ℝ) :
    Annotated.value graph env 233 = Annotated.value graph env 231 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 233 (.mul 231 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_234 (env : ℕ → ℝ) :
    Annotated.value graph env 234 = -Annotated.value graph env 233 := by
  simpa [Instr.value] using Annotated.value_at graph env 234 (.neg 233)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_235 (env : ℕ → ℝ) :
    Annotated.value graph env 235 = Annotated.value graph env 232 + Annotated.value graph env 234 := by
  simpa [Instr.value] using Annotated.value_at graph env 235 (.add 232 234)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_236 (env : ℕ → ℝ) :
    Annotated.value graph env 236 = Annotated.value graph env 228 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 236 (.mul 228 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_237 (env : ℕ → ℝ) :
    Annotated.value graph env 237 = Annotated.value graph env 231 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 237 (.mul 231 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_238 (env : ℕ → ℝ) :
    Annotated.value graph env 238 = Annotated.value graph env 236 + Annotated.value graph env 237 := by
  simpa [Instr.value] using Annotated.value_at graph env 238 (.add 236 237)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_239 (env : ℕ → ℝ) :
    Annotated.value graph env 239 = Annotated.value graph env 235 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 239 (.mul 235 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_240 (env : ℕ → ℝ) :
    Annotated.value graph env 240 = Annotated.value graph env 238 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 240 (.mul 238 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_241 (env : ℕ → ℝ) :
    Annotated.value graph env 241 = -Annotated.value graph env 240 := by
  simpa [Instr.value] using Annotated.value_at graph env 241 (.neg 240)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_242 (env : ℕ → ℝ) :
    Annotated.value graph env 242 = Annotated.value graph env 239 + Annotated.value graph env 241 := by
  simpa [Instr.value] using Annotated.value_at graph env 242 (.add 239 241)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_243 (env : ℕ → ℝ) :
    Annotated.value graph env 243 = Annotated.value graph env 235 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 243 (.mul 235 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_244 (env : ℕ → ℝ) :
    Annotated.value graph env 244 = Annotated.value graph env 238 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 244 (.mul 238 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_245 (env : ℕ → ℝ) :
    Annotated.value graph env 245 = Annotated.value graph env 243 + Annotated.value graph env 244 := by
  simpa [Instr.value] using Annotated.value_at graph env 245 (.add 243 244)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_246 (env : ℕ → ℝ) :
    Annotated.value graph env 246 = Annotated.value graph env 242 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 246 (.mul 242 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_247 (env : ℕ → ℝ) :
    Annotated.value graph env 247 = Annotated.value graph env 245 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 247 (.mul 245 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_248 (env : ℕ → ℝ) :
    Annotated.value graph env 248 = -Annotated.value graph env 247 := by
  simpa [Instr.value] using Annotated.value_at graph env 248 (.neg 247)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_249 (env : ℕ → ℝ) :
    Annotated.value graph env 249 = Annotated.value graph env 246 + Annotated.value graph env 248 := by
  simpa [Instr.value] using Annotated.value_at graph env 249 (.add 246 248)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_250 (env : ℕ → ℝ) :
    Annotated.value graph env 250 = Annotated.value graph env 242 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 250 (.mul 242 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_251 (env : ℕ → ℝ) :
    Annotated.value graph env 251 = Annotated.value graph env 245 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 251 (.mul 245 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_252 (env : ℕ → ℝ) :
    Annotated.value graph env 252 = Annotated.value graph env 250 + Annotated.value graph env 251 := by
  simpa [Instr.value] using Annotated.value_at graph env 252 (.add 250 251)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_253 (env : ℕ → ℝ) :
    Annotated.value graph env 253 = Annotated.value graph env 249 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 253 (.mul 249 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_254 (env : ℕ → ℝ) :
    Annotated.value graph env 254 = Annotated.value graph env 252 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 254 (.mul 252 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_255 (env : ℕ → ℝ) :
    Annotated.value graph env 255 = -Annotated.value graph env 254 := by
  simpa [Instr.value] using Annotated.value_at graph env 255 (.neg 254)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_256 (env : ℕ → ℝ) :
    Annotated.value graph env 256 = Annotated.value graph env 253 + Annotated.value graph env 255 := by
  simpa [Instr.value] using Annotated.value_at graph env 256 (.add 253 255)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_257 (env : ℕ → ℝ) :
    Annotated.value graph env 257 = Annotated.value graph env 249 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 257 (.mul 249 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_258 (env : ℕ → ℝ) :
    Annotated.value graph env 258 = Annotated.value graph env 252 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 258 (.mul 252 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_259 (env : ℕ → ℝ) :
    Annotated.value graph env 259 = Annotated.value graph env 257 + Annotated.value graph env 258 := by
  simpa [Instr.value] using Annotated.value_at graph env 259 (.add 257 258)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_260 (env : ℕ → ℝ) :
    Annotated.value graph env 260 = Annotated.value graph env 256 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 260 (.mul 256 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_261 (env : ℕ → ℝ) :
    Annotated.value graph env 261 = Annotated.value graph env 259 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 261 (.mul 259 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_262 (env : ℕ → ℝ) :
    Annotated.value graph env 262 = -Annotated.value graph env 261 := by
  simpa [Instr.value] using Annotated.value_at graph env 262 (.neg 261)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_263 (env : ℕ → ℝ) :
    Annotated.value graph env 263 = Annotated.value graph env 260 + Annotated.value graph env 262 := by
  simpa [Instr.value] using Annotated.value_at graph env 263 (.add 260 262)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_264 (env : ℕ → ℝ) :
    Annotated.value graph env 264 = Annotated.value graph env 256 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 264 (.mul 256 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_265 (env : ℕ → ℝ) :
    Annotated.value graph env 265 = Annotated.value graph env 259 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 265 (.mul 259 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_266 (env : ℕ → ℝ) :
    Annotated.value graph env 266 = Annotated.value graph env 264 + Annotated.value graph env 265 := by
  simpa [Instr.value] using Annotated.value_at graph env 266 (.add 264 265)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_267 (env : ℕ → ℝ) :
    Annotated.value graph env 267 = Annotated.value graph env 263 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 267 (.mul 263 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_268 (env : ℕ → ℝ) :
    Annotated.value graph env 268 = Annotated.value graph env 266 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 268 (.mul 266 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_269 (env : ℕ → ℝ) :
    Annotated.value graph env 269 = -Annotated.value graph env 268 := by
  simpa [Instr.value] using Annotated.value_at graph env 269 (.neg 268)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_270 (env : ℕ → ℝ) :
    Annotated.value graph env 270 = Annotated.value graph env 267 + Annotated.value graph env 269 := by
  simpa [Instr.value] using Annotated.value_at graph env 270 (.add 267 269)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_271 (env : ℕ → ℝ) :
    Annotated.value graph env 271 = Annotated.value graph env 263 * Annotated.value graph env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 271 (.mul 263 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_272 (env : ℕ → ℝ) :
    Annotated.value graph env 272 = Annotated.value graph env 266 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 272 (.mul 266 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_273 (env : ℕ → ℝ) :
    Annotated.value graph env 273 = Annotated.value graph env 271 + Annotated.value graph env 272 := by
  simpa [Instr.value] using Annotated.value_at graph env 273 (.add 271 272)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_274 (env : ℕ → ℝ) :
    Annotated.value graph env 274 = (4 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 274 (.integer 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_275 (env : ℕ → ℝ) :
    Annotated.value graph env 275 = Annotated.value graph env 4 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 275 (.mul 4 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_276 (env : ℕ → ℝ) :
    Annotated.value graph env 276 = (3 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 276 (.integer 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_277 (env : ℕ → ℝ) :
    Annotated.value graph env 277 = -Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 277 (.neg 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_278 (env : ℕ → ℝ) :
    Annotated.value graph env 278 = Annotated.value graph env 275 + Annotated.value graph env 277 := by
  simpa [Instr.value] using Annotated.value_at graph env 278 (.add 275 277)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_279 (env : ℕ → ℝ) :
    Annotated.value graph env 279 = Annotated.value graph env 275 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 279 (.add 275 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_280 (env : ℕ → ℝ) :
    Annotated.value graph env 280 = -Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 280 (.neg 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_281 (env : ℕ → ℝ) :
    Annotated.value graph env 281 = Annotated.value graph env 275 + Annotated.value graph env 280 := by
  simpa [Instr.value] using Annotated.value_at graph env 281 (.add 275 280)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_282 (env : ℕ → ℝ) :
    Annotated.value graph env 282 = Annotated.value graph env 281 * Annotated.value graph env 278 := by
  simpa [Instr.value] using Annotated.value_at graph env 282 (.mul 281 278)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_283 (env : ℕ → ℝ) :
    Annotated.value graph env 283 = Annotated.value graph env 282 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 283 (.add 282 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_284 (env : ℕ → ℝ) :
    Annotated.value graph env 284 = Annotated.value graph env 281 * Annotated.value graph env 279 := by
  simpa [Instr.value] using Annotated.value_at graph env 284 (.mul 281 279)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_285 (env : ℕ → ℝ) :
    Annotated.value graph env 285 = Annotated.value graph env 284 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 285 (.add 284 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_286 (env : ℕ → ℝ) :
    Annotated.value graph env 286 = Annotated.value graph env 281 * Annotated.value graph env 283 := by
  simpa [Instr.value] using Annotated.value_at graph env 286 (.mul 281 283)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_287 (env : ℕ → ℝ) :
    Annotated.value graph env 287 = -Annotated.value graph env 278 := by
  simpa [Instr.value] using Annotated.value_at graph env 287 (.neg 278)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_288 (env : ℕ → ℝ) :
    Annotated.value graph env 288 = Annotated.value graph env 286 + Annotated.value graph env 287 := by
  simpa [Instr.value] using Annotated.value_at graph env 288 (.add 286 287)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_289 (env : ℕ → ℝ) :
    Annotated.value graph env 289 = Annotated.value graph env 281 * Annotated.value graph env 285 := by
  simpa [Instr.value] using Annotated.value_at graph env 289 (.mul 281 285)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_290 (env : ℕ → ℝ) :
    Annotated.value graph env 290 = -Annotated.value graph env 279 := by
  simpa [Instr.value] using Annotated.value_at graph env 290 (.neg 279)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_291 (env : ℕ → ℝ) :
    Annotated.value graph env 291 = Annotated.value graph env 289 + Annotated.value graph env 290 := by
  simpa [Instr.value] using Annotated.value_at graph env 291 (.add 289 290)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_292 (env : ℕ → ℝ) :
    Annotated.value graph env 292 = Annotated.value graph env 281 * Annotated.value graph env 288 := by
  simpa [Instr.value] using Annotated.value_at graph env 292 (.mul 281 288)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_293 (env : ℕ → ℝ) :
    Annotated.value graph env 293 = -Annotated.value graph env 283 := by
  simpa [Instr.value] using Annotated.value_at graph env 293 (.neg 283)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_294 (env : ℕ → ℝ) :
    Annotated.value graph env 294 = Annotated.value graph env 292 + Annotated.value graph env 293 := by
  simpa [Instr.value] using Annotated.value_at graph env 294 (.add 292 293)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_295 (env : ℕ → ℝ) :
    Annotated.value graph env 295 = Annotated.value graph env 281 * Annotated.value graph env 291 := by
  simpa [Instr.value] using Annotated.value_at graph env 295 (.mul 281 291)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_296 (env : ℕ → ℝ) :
    Annotated.value graph env 296 = -Annotated.value graph env 285 := by
  simpa [Instr.value] using Annotated.value_at graph env 296 (.neg 285)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_297 (env : ℕ → ℝ) :
    Annotated.value graph env 297 = Annotated.value graph env 295 + Annotated.value graph env 296 := by
  simpa [Instr.value] using Annotated.value_at graph env 297 (.add 295 296)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_298 (env : ℕ → ℝ) :
    Annotated.value graph env 298 = Annotated.value graph env 281 * Annotated.value graph env 294 := by
  simpa [Instr.value] using Annotated.value_at graph env 298 (.mul 281 294)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_299 (env : ℕ → ℝ) :
    Annotated.value graph env 299 = -Annotated.value graph env 288 := by
  simpa [Instr.value] using Annotated.value_at graph env 299 (.neg 288)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_300 (env : ℕ → ℝ) :
    Annotated.value graph env 300 = Annotated.value graph env 298 + Annotated.value graph env 299 := by
  simpa [Instr.value] using Annotated.value_at graph env 300 (.add 298 299)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_301 (env : ℕ → ℝ) :
    Annotated.value graph env 301 = Annotated.value graph env 281 * Annotated.value graph env 297 := by
  simpa [Instr.value] using Annotated.value_at graph env 301 (.mul 281 297)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_302 (env : ℕ → ℝ) :
    Annotated.value graph env 302 = -Annotated.value graph env 291 := by
  simpa [Instr.value] using Annotated.value_at graph env 302 (.neg 291)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_303 (env : ℕ → ℝ) :
    Annotated.value graph env 303 = Annotated.value graph env 301 + Annotated.value graph env 302 := by
  simpa [Instr.value] using Annotated.value_at graph env 303 (.add 301 302)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_304 (env : ℕ → ℝ) :
    Annotated.value graph env 304 = Annotated.value graph env 281 * Annotated.value graph env 300 := by
  simpa [Instr.value] using Annotated.value_at graph env 304 (.mul 281 300)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_305 (env : ℕ → ℝ) :
    Annotated.value graph env 305 = -Annotated.value graph env 294 := by
  simpa [Instr.value] using Annotated.value_at graph env 305 (.neg 294)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_306 (env : ℕ → ℝ) :
    Annotated.value graph env 306 = Annotated.value graph env 304 + Annotated.value graph env 305 := by
  simpa [Instr.value] using Annotated.value_at graph env 306 (.add 304 305)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_307 (env : ℕ → ℝ) :
    Annotated.value graph env 307 = Annotated.value graph env 281 * Annotated.value graph env 303 := by
  simpa [Instr.value] using Annotated.value_at graph env 307 (.mul 281 303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_308 (env : ℕ → ℝ) :
    Annotated.value graph env 308 = -Annotated.value graph env 297 := by
  simpa [Instr.value] using Annotated.value_at graph env 308 (.neg 297)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_309 (env : ℕ → ℝ) :
    Annotated.value graph env 309 = Annotated.value graph env 307 + Annotated.value graph env 308 := by
  simpa [Instr.value] using Annotated.value_at graph env 309 (.add 307 308)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_310 (env : ℕ → ℝ) :
    Annotated.value graph env 310 = Annotated.value graph env 281 * Annotated.value graph env 306 := by
  simpa [Instr.value] using Annotated.value_at graph env 310 (.mul 281 306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_311 (env : ℕ → ℝ) :
    Annotated.value graph env 311 = -Annotated.value graph env 300 := by
  simpa [Instr.value] using Annotated.value_at graph env 311 (.neg 300)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_312 (env : ℕ → ℝ) :
    Annotated.value graph env 312 = Annotated.value graph env 310 + Annotated.value graph env 311 := by
  simpa [Instr.value] using Annotated.value_at graph env 312 (.add 310 311)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_313 (env : ℕ → ℝ) :
    Annotated.value graph env 313 = Annotated.value graph env 281 * Annotated.value graph env 309 := by
  simpa [Instr.value] using Annotated.value_at graph env 313 (.mul 281 309)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_314 (env : ℕ → ℝ) :
    Annotated.value graph env 314 = -Annotated.value graph env 303 := by
  simpa [Instr.value] using Annotated.value_at graph env 314 (.neg 303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_315 (env : ℕ → ℝ) :
    Annotated.value graph env 315 = Annotated.value graph env 313 + Annotated.value graph env 314 := by
  simpa [Instr.value] using Annotated.value_at graph env 315 (.add 313 314)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_316 (env : ℕ → ℝ) :
    Annotated.value graph env 316 = Annotated.value graph env 281 * Annotated.value graph env 312 := by
  simpa [Instr.value] using Annotated.value_at graph env 316 (.mul 281 312)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_317 (env : ℕ → ℝ) :
    Annotated.value graph env 317 = -Annotated.value graph env 306 := by
  simpa [Instr.value] using Annotated.value_at graph env 317 (.neg 306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_318 (env : ℕ → ℝ) :
    Annotated.value graph env 318 = Annotated.value graph env 316 + Annotated.value graph env 317 := by
  simpa [Instr.value] using Annotated.value_at graph env 318 (.add 316 317)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_319 (env : ℕ → ℝ) :
    Annotated.value graph env 319 = Annotated.value graph env 281 * Annotated.value graph env 315 := by
  simpa [Instr.value] using Annotated.value_at graph env 319 (.mul 281 315)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_320 (env : ℕ → ℝ) :
    Annotated.value graph env 320 = -Annotated.value graph env 309 := by
  simpa [Instr.value] using Annotated.value_at graph env 320 (.neg 309)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_321 (env : ℕ → ℝ) :
    Annotated.value graph env 321 = Annotated.value graph env 319 + Annotated.value graph env 320 := by
  simpa [Instr.value] using Annotated.value_at graph env 321 (.add 319 320)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_322 (env : ℕ → ℝ) :
    Annotated.value graph env 322 = Real.sqrt (Annotated.value graph env 4) := by
  simpa [Instr.value] using Annotated.value_at graph env 322 (.sqrt 4 1)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_323 (env : ℕ → ℝ) :
    Annotated.value graph env 323 = Annotated.value graph env 4 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 323 (.add 4 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_324 (env : ℕ → ℝ) :
    Annotated.value graph env 324 = Real.sqrt (Annotated.value graph env 323) := by
  simpa [Instr.value] using Annotated.value_at graph env 324 (.sqrt 323 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_325 (env : ℕ → ℝ) :
    Annotated.value graph env 325 = Annotated.value graph env 322 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 325 (.mul 322 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_326 (env : ℕ → ℝ) :
    Annotated.value graph env 326 = Annotated.value graph env 322 * Annotated.value graph env 278 := by
  simpa [Instr.value] using Annotated.value_at graph env 326 (.mul 322 278)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_327 (env : ℕ → ℝ) :
    Annotated.value graph env 327 = Annotated.value graph env 322 * Annotated.value graph env 283 := by
  simpa [Instr.value] using Annotated.value_at graph env 327 (.mul 322 283)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_328 (env : ℕ → ℝ) :
    Annotated.value graph env 328 = Annotated.value graph env 322 * Annotated.value graph env 288 := by
  simpa [Instr.value] using Annotated.value_at graph env 328 (.mul 322 288)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_329 (env : ℕ → ℝ) :
    Annotated.value graph env 329 = Annotated.value graph env 322 * Annotated.value graph env 294 := by
  simpa [Instr.value] using Annotated.value_at graph env 329 (.mul 322 294)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_330 (env : ℕ → ℝ) :
    Annotated.value graph env 330 = Annotated.value graph env 322 * Annotated.value graph env 300 := by
  simpa [Instr.value] using Annotated.value_at graph env 330 (.mul 322 300)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_331 (env : ℕ → ℝ) :
    Annotated.value graph env 331 = Annotated.value graph env 322 * Annotated.value graph env 306 := by
  simpa [Instr.value] using Annotated.value_at graph env 331 (.mul 322 306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_332 (env : ℕ → ℝ) :
    Annotated.value graph env 332 = Annotated.value graph env 322 * Annotated.value graph env 312 := by
  simpa [Instr.value] using Annotated.value_at graph env 332 (.mul 322 312)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_333 (env : ℕ → ℝ) :
    Annotated.value graph env 333 = Annotated.value graph env 322 * Annotated.value graph env 318 := by
  simpa [Instr.value] using Annotated.value_at graph env 333 (.mul 322 318)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_334 (env : ℕ → ℝ) :
    Annotated.value graph env 334 = Annotated.value graph env 324 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 334 (.mul 324 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_335 (env : ℕ → ℝ) :
    Annotated.value graph env 335 = Annotated.value graph env 324 * Annotated.value graph env 279 := by
  simpa [Instr.value] using Annotated.value_at graph env 335 (.mul 324 279)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_336 (env : ℕ → ℝ) :
    Annotated.value graph env 336 = Annotated.value graph env 324 * Annotated.value graph env 285 := by
  simpa [Instr.value] using Annotated.value_at graph env 336 (.mul 324 285)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_337 (env : ℕ → ℝ) :
    Annotated.value graph env 337 = Annotated.value graph env 324 * Annotated.value graph env 291 := by
  simpa [Instr.value] using Annotated.value_at graph env 337 (.mul 324 291)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_338 (env : ℕ → ℝ) :
    Annotated.value graph env 338 = Annotated.value graph env 324 * Annotated.value graph env 297 := by
  simpa [Instr.value] using Annotated.value_at graph env 338 (.mul 324 297)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_339 (env : ℕ → ℝ) :
    Annotated.value graph env 339 = Annotated.value graph env 324 * Annotated.value graph env 303 := by
  simpa [Instr.value] using Annotated.value_at graph env 339 (.mul 324 303)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_340 (env : ℕ → ℝ) :
    Annotated.value graph env 340 = Annotated.value graph env 324 * Annotated.value graph env 309 := by
  simpa [Instr.value] using Annotated.value_at graph env 340 (.mul 324 309)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_341 (env : ℕ → ℝ) :
    Annotated.value graph env 341 = Annotated.value graph env 324 * Annotated.value graph env 315 := by
  simpa [Instr.value] using Annotated.value_at graph env 341 (.mul 324 315)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_342 (env : ℕ → ℝ) :
    Annotated.value graph env 342 = Annotated.value graph env 324 * Annotated.value graph env 321 := by
  simpa [Instr.value] using Annotated.value_at graph env 342 (.mul 324 321)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_343 (env : ℕ → ℝ) :
    Annotated.value graph env 343 = Annotated.value graph env 325 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 343 (.mul 325 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_344 (env : ℕ → ℝ) :
    Annotated.value graph env 344 = Annotated.value graph env 4 * Annotated.value graph env 343 := by
  simpa [Instr.value] using Annotated.value_at graph env 344 (.mul 4 343)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_345 (env : ℕ → ℝ) :
    Annotated.value graph env 345 = Annotated.value graph env 5 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 345 (.mul 5 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_346 (env : ℕ → ℝ) :
    Annotated.value graph env 346 = -Annotated.value graph env 345 := by
  simpa [Instr.value] using Annotated.value_at graph env 346 (.neg 345)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_347 (env : ℕ → ℝ) :
    Annotated.value graph env 347 = Annotated.value graph env 344 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 347 (.add 344 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_348 (env : ℕ → ℝ) :
    Annotated.value graph env 348 = Annotated.value graph env 4 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 348 (.mul 4 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_349 (env : ℕ → ℝ) :
    Annotated.value graph env 349 = Annotated.value graph env 5 * Annotated.value graph env 343 := by
  simpa [Instr.value] using Annotated.value_at graph env 349 (.mul 5 343)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_350 (env : ℕ → ℝ) :
    Annotated.value graph env 350 = Annotated.value graph env 348 + Annotated.value graph env 349 := by
  simpa [Instr.value] using Annotated.value_at graph env 350 (.add 348 349)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_351 (env : ℕ → ℝ) :
    Annotated.value graph env 351 = Annotated.value graph env 5 + Annotated.value graph env 347 := by
  simpa [Instr.value] using Annotated.value_at graph env 351 (.add 5 347)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_352 (env : ℕ → ℝ) :
    Annotated.value graph env 352 = Annotated.value graph env 5 + Annotated.value graph env 350 := by
  simpa [Instr.value] using Annotated.value_at graph env 352 (.add 5 350)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_353 (env : ℕ → ℝ) :
    Annotated.value graph env 353 = (-2 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 353 (.integer (-2))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_354 (env : ℕ → ℝ) :
    Annotated.value graph env 354 = Annotated.value graph env 334 * Annotated.value graph env 353 := by
  simpa [Instr.value] using Annotated.value_at graph env 354 (.mul 334 353)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_355 (env : ℕ → ℝ) :
    Annotated.value graph env 355 = Annotated.value graph env 4 * Annotated.value graph env 354 := by
  simpa [Instr.value] using Annotated.value_at graph env 355 (.mul 4 354)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_356 (env : ℕ → ℝ) :
    Annotated.value graph env 356 = Annotated.value graph env 355 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 356 (.add 355 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_357 (env : ℕ → ℝ) :
    Annotated.value graph env 357 = Annotated.value graph env 5 * Annotated.value graph env 354 := by
  simpa [Instr.value] using Annotated.value_at graph env 357 (.mul 5 354)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_358 (env : ℕ → ℝ) :
    Annotated.value graph env 358 = Annotated.value graph env 348 + Annotated.value graph env 357 := by
  simpa [Instr.value] using Annotated.value_at graph env 358 (.add 348 357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_359 (env : ℕ → ℝ) :
    Annotated.value graph env 359 = Annotated.value graph env 5 + Annotated.value graph env 356 := by
  simpa [Instr.value] using Annotated.value_at graph env 359 (.add 5 356)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_360 (env : ℕ → ℝ) :
    Annotated.value graph env 360 = Annotated.value graph env 5 + Annotated.value graph env 358 := by
  simpa [Instr.value] using Annotated.value_at graph env 360 (.add 5 358)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_361 (env : ℕ → ℝ) :
    Annotated.value graph env 361 = Annotated.value graph env 326 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 361 (.mul 326 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_362 (env : ℕ → ℝ) :
    Annotated.value graph env 362 = Annotated.value graph env 25 * Annotated.value graph env 361 := by
  simpa [Instr.value] using Annotated.value_at graph env 362 (.mul 25 361)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_363 (env : ℕ → ℝ) :
    Annotated.value graph env 363 = Annotated.value graph env 28 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 363 (.mul 28 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_364 (env : ℕ → ℝ) :
    Annotated.value graph env 364 = -Annotated.value graph env 363 := by
  simpa [Instr.value] using Annotated.value_at graph env 364 (.neg 363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_365 (env : ℕ → ℝ) :
    Annotated.value graph env 365 = Annotated.value graph env 362 + Annotated.value graph env 364 := by
  simpa [Instr.value] using Annotated.value_at graph env 365 (.add 362 364)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_366 (env : ℕ → ℝ) :
    Annotated.value graph env 366 = Annotated.value graph env 25 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 366 (.mul 25 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_367 (env : ℕ → ℝ) :
    Annotated.value graph env 367 = Annotated.value graph env 28 * Annotated.value graph env 361 := by
  simpa [Instr.value] using Annotated.value_at graph env 367 (.mul 28 361)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_368 (env : ℕ → ℝ) :
    Annotated.value graph env 368 = Annotated.value graph env 366 + Annotated.value graph env 367 := by
  simpa [Instr.value] using Annotated.value_at graph env 368 (.add 366 367)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_369 (env : ℕ → ℝ) :
    Annotated.value graph env 369 = Annotated.value graph env 351 + Annotated.value graph env 365 := by
  simpa [Instr.value] using Annotated.value_at graph env 369 (.add 351 365)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_370 (env : ℕ → ℝ) :
    Annotated.value graph env 370 = Annotated.value graph env 352 + Annotated.value graph env 368 := by
  simpa [Instr.value] using Annotated.value_at graph env 370 (.add 352 368)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_371 (env : ℕ → ℝ) :
    Annotated.value graph env 371 = (-6 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 371 (.integer (-6))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_372 (env : ℕ → ℝ) :
    Annotated.value graph env 372 = Annotated.value graph env 335 * Annotated.value graph env 371 := by
  simpa [Instr.value] using Annotated.value_at graph env 372 (.mul 335 371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_373 (env : ℕ → ℝ) :
    Annotated.value graph env 373 = Annotated.value graph env 25 * Annotated.value graph env 372 := by
  simpa [Instr.value] using Annotated.value_at graph env 373 (.mul 25 372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_374 (env : ℕ → ℝ) :
    Annotated.value graph env 374 = Annotated.value graph env 373 + Annotated.value graph env 364 := by
  simpa [Instr.value] using Annotated.value_at graph env 374 (.add 373 364)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_375 (env : ℕ → ℝ) :
    Annotated.value graph env 375 = Annotated.value graph env 28 * Annotated.value graph env 372 := by
  simpa [Instr.value] using Annotated.value_at graph env 375 (.mul 28 372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_376 (env : ℕ → ℝ) :
    Annotated.value graph env 376 = Annotated.value graph env 366 + Annotated.value graph env 375 := by
  simpa [Instr.value] using Annotated.value_at graph env 376 (.add 366 375)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_377 (env : ℕ → ℝ) :
    Annotated.value graph env 377 = Annotated.value graph env 359 + Annotated.value graph env 374 := by
  simpa [Instr.value] using Annotated.value_at graph env 377 (.add 359 374)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_378 (env : ℕ → ℝ) :
    Annotated.value graph env 378 = Annotated.value graph env 360 + Annotated.value graph env 376 := by
  simpa [Instr.value] using Annotated.value_at graph env 378 (.add 360 376)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_379 (env : ℕ → ℝ) :
    Annotated.value graph env 379 = Annotated.value graph env 327 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 379 (.mul 327 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_380 (env : ℕ → ℝ) :
    Annotated.value graph env 380 = Annotated.value graph env 39 * Annotated.value graph env 379 := by
  simpa [Instr.value] using Annotated.value_at graph env 380 (.mul 39 379)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_381 (env : ℕ → ℝ) :
    Annotated.value graph env 381 = Annotated.value graph env 42 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 381 (.mul 42 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_382 (env : ℕ → ℝ) :
    Annotated.value graph env 382 = -Annotated.value graph env 381 := by
  simpa [Instr.value] using Annotated.value_at graph env 382 (.neg 381)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_383 (env : ℕ → ℝ) :
    Annotated.value graph env 383 = Annotated.value graph env 380 + Annotated.value graph env 382 := by
  simpa [Instr.value] using Annotated.value_at graph env 383 (.add 380 382)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_384 (env : ℕ → ℝ) :
    Annotated.value graph env 384 = Annotated.value graph env 39 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 384 (.mul 39 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_385 (env : ℕ → ℝ) :
    Annotated.value graph env 385 = Annotated.value graph env 42 * Annotated.value graph env 379 := by
  simpa [Instr.value] using Annotated.value_at graph env 385 (.mul 42 379)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_386 (env : ℕ → ℝ) :
    Annotated.value graph env 386 = Annotated.value graph env 384 + Annotated.value graph env 385 := by
  simpa [Instr.value] using Annotated.value_at graph env 386 (.add 384 385)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_387 (env : ℕ → ℝ) :
    Annotated.value graph env 387 = Annotated.value graph env 369 + Annotated.value graph env 383 := by
  simpa [Instr.value] using Annotated.value_at graph env 387 (.add 369 383)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_388 (env : ℕ → ℝ) :
    Annotated.value graph env 388 = Annotated.value graph env 370 + Annotated.value graph env 386 := by
  simpa [Instr.value] using Annotated.value_at graph env 388 (.add 370 386)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_389 (env : ℕ → ℝ) :
    Annotated.value graph env 389 = (-10 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 389 (.integer (-10))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_390 (env : ℕ → ℝ) :
    Annotated.value graph env 390 = Annotated.value graph env 336 * Annotated.value graph env 389 := by
  simpa [Instr.value] using Annotated.value_at graph env 390 (.mul 336 389)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_391 (env : ℕ → ℝ) :
    Annotated.value graph env 391 = Annotated.value graph env 39 * Annotated.value graph env 390 := by
  simpa [Instr.value] using Annotated.value_at graph env 391 (.mul 39 390)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_392 (env : ℕ → ℝ) :
    Annotated.value graph env 392 = Annotated.value graph env 391 + Annotated.value graph env 382 := by
  simpa [Instr.value] using Annotated.value_at graph env 392 (.add 391 382)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_393 (env : ℕ → ℝ) :
    Annotated.value graph env 393 = Annotated.value graph env 42 * Annotated.value graph env 390 := by
  simpa [Instr.value] using Annotated.value_at graph env 393 (.mul 42 390)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_394 (env : ℕ → ℝ) :
    Annotated.value graph env 394 = Annotated.value graph env 384 + Annotated.value graph env 393 := by
  simpa [Instr.value] using Annotated.value_at graph env 394 (.add 384 393)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_395 (env : ℕ → ℝ) :
    Annotated.value graph env 395 = Annotated.value graph env 377 + Annotated.value graph env 392 := by
  simpa [Instr.value] using Annotated.value_at graph env 395 (.add 377 392)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_396 (env : ℕ → ℝ) :
    Annotated.value graph env 396 = Annotated.value graph env 378 + Annotated.value graph env 394 := by
  simpa [Instr.value] using Annotated.value_at graph env 396 (.add 378 394)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_397 (env : ℕ → ℝ) :
    Annotated.value graph env 397 = Annotated.value graph env 328 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 397 (.mul 328 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_398 (env : ℕ → ℝ) :
    Annotated.value graph env 398 = Annotated.value graph env 60 * Annotated.value graph env 397 := by
  simpa [Instr.value] using Annotated.value_at graph env 398 (.mul 60 397)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_399 (env : ℕ → ℝ) :
    Annotated.value graph env 399 = Annotated.value graph env 63 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 399 (.mul 63 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_400 (env : ℕ → ℝ) :
    Annotated.value graph env 400 = -Annotated.value graph env 399 := by
  simpa [Instr.value] using Annotated.value_at graph env 400 (.neg 399)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_401 (env : ℕ → ℝ) :
    Annotated.value graph env 401 = Annotated.value graph env 398 + Annotated.value graph env 400 := by
  simpa [Instr.value] using Annotated.value_at graph env 401 (.add 398 400)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_402 (env : ℕ → ℝ) :
    Annotated.value graph env 402 = Annotated.value graph env 60 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 402 (.mul 60 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_403 (env : ℕ → ℝ) :
    Annotated.value graph env 403 = Annotated.value graph env 63 * Annotated.value graph env 397 := by
  simpa [Instr.value] using Annotated.value_at graph env 403 (.mul 63 397)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_404 (env : ℕ → ℝ) :
    Annotated.value graph env 404 = Annotated.value graph env 402 + Annotated.value graph env 403 := by
  simpa [Instr.value] using Annotated.value_at graph env 404 (.add 402 403)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_405 (env : ℕ → ℝ) :
    Annotated.value graph env 405 = Annotated.value graph env 387 + Annotated.value graph env 401 := by
  simpa [Instr.value] using Annotated.value_at graph env 405 (.add 387 401)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_406 (env : ℕ → ℝ) :
    Annotated.value graph env 406 = Annotated.value graph env 388 + Annotated.value graph env 404 := by
  simpa [Instr.value] using Annotated.value_at graph env 406 (.add 388 404)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_407 (env : ℕ → ℝ) :
    Annotated.value graph env 407 = (-14 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 407 (.integer (-14))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_408 (env : ℕ → ℝ) :
    Annotated.value graph env 408 = Annotated.value graph env 337 * Annotated.value graph env 407 := by
  simpa [Instr.value] using Annotated.value_at graph env 408 (.mul 337 407)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_409 (env : ℕ → ℝ) :
    Annotated.value graph env 409 = Annotated.value graph env 60 * Annotated.value graph env 408 := by
  simpa [Instr.value] using Annotated.value_at graph env 409 (.mul 60 408)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_410 (env : ℕ → ℝ) :
    Annotated.value graph env 410 = Annotated.value graph env 409 + Annotated.value graph env 400 := by
  simpa [Instr.value] using Annotated.value_at graph env 410 (.add 409 400)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_411 (env : ℕ → ℝ) :
    Annotated.value graph env 411 = Annotated.value graph env 63 * Annotated.value graph env 408 := by
  simpa [Instr.value] using Annotated.value_at graph env 411 (.mul 63 408)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_412 (env : ℕ → ℝ) :
    Annotated.value graph env 412 = Annotated.value graph env 402 + Annotated.value graph env 411 := by
  simpa [Instr.value] using Annotated.value_at graph env 412 (.add 402 411)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_413 (env : ℕ → ℝ) :
    Annotated.value graph env 413 = Annotated.value graph env 395 + Annotated.value graph env 410 := by
  simpa [Instr.value] using Annotated.value_at graph env 413 (.add 395 410)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_414 (env : ℕ → ℝ) :
    Annotated.value graph env 414 = Annotated.value graph env 396 + Annotated.value graph env 412 := by
  simpa [Instr.value] using Annotated.value_at graph env 414 (.add 396 412)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_415 (env : ℕ → ℝ) :
    Annotated.value graph env 415 = Annotated.value graph env 329 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 415 (.mul 329 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_416 (env : ℕ → ℝ) :
    Annotated.value graph env 416 = Annotated.value graph env 88 * Annotated.value graph env 415 := by
  simpa [Instr.value] using Annotated.value_at graph env 416 (.mul 88 415)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_417 (env : ℕ → ℝ) :
    Annotated.value graph env 417 = Annotated.value graph env 91 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 417 (.mul 91 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_418 (env : ℕ → ℝ) :
    Annotated.value graph env 418 = -Annotated.value graph env 417 := by
  simpa [Instr.value] using Annotated.value_at graph env 418 (.neg 417)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_419 (env : ℕ → ℝ) :
    Annotated.value graph env 419 = Annotated.value graph env 416 + Annotated.value graph env 418 := by
  simpa [Instr.value] using Annotated.value_at graph env 419 (.add 416 418)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_420 (env : ℕ → ℝ) :
    Annotated.value graph env 420 = Annotated.value graph env 88 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 420 (.mul 88 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_421 (env : ℕ → ℝ) :
    Annotated.value graph env 421 = Annotated.value graph env 91 * Annotated.value graph env 415 := by
  simpa [Instr.value] using Annotated.value_at graph env 421 (.mul 91 415)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_422 (env : ℕ → ℝ) :
    Annotated.value graph env 422 = Annotated.value graph env 420 + Annotated.value graph env 421 := by
  simpa [Instr.value] using Annotated.value_at graph env 422 (.add 420 421)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_423 (env : ℕ → ℝ) :
    Annotated.value graph env 423 = Annotated.value graph env 405 + Annotated.value graph env 419 := by
  simpa [Instr.value] using Annotated.value_at graph env 423 (.add 405 419)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_424 (env : ℕ → ℝ) :
    Annotated.value graph env 424 = Annotated.value graph env 406 + Annotated.value graph env 422 := by
  simpa [Instr.value] using Annotated.value_at graph env 424 (.add 406 422)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_425 (env : ℕ → ℝ) :
    Annotated.value graph env 425 = (-18 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 425 (.integer (-18))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_426 (env : ℕ → ℝ) :
    Annotated.value graph env 426 = Annotated.value graph env 338 * Annotated.value graph env 425 := by
  simpa [Instr.value] using Annotated.value_at graph env 426 (.mul 338 425)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_427 (env : ℕ → ℝ) :
    Annotated.value graph env 427 = Annotated.value graph env 88 * Annotated.value graph env 426 := by
  simpa [Instr.value] using Annotated.value_at graph env 427 (.mul 88 426)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_428 (env : ℕ → ℝ) :
    Annotated.value graph env 428 = Annotated.value graph env 427 + Annotated.value graph env 418 := by
  simpa [Instr.value] using Annotated.value_at graph env 428 (.add 427 418)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_429 (env : ℕ → ℝ) :
    Annotated.value graph env 429 = Annotated.value graph env 91 * Annotated.value graph env 426 := by
  simpa [Instr.value] using Annotated.value_at graph env 429 (.mul 91 426)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_430 (env : ℕ → ℝ) :
    Annotated.value graph env 430 = Annotated.value graph env 420 + Annotated.value graph env 429 := by
  simpa [Instr.value] using Annotated.value_at graph env 430 (.add 420 429)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_431 (env : ℕ → ℝ) :
    Annotated.value graph env 431 = Annotated.value graph env 413 + Annotated.value graph env 428 := by
  simpa [Instr.value] using Annotated.value_at graph env 431 (.add 413 428)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_432 (env : ℕ → ℝ) :
    Annotated.value graph env 432 = Annotated.value graph env 414 + Annotated.value graph env 430 := by
  simpa [Instr.value] using Annotated.value_at graph env 432 (.add 414 430)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_433 (env : ℕ → ℝ) :
    Annotated.value graph env 433 = Annotated.value graph env 330 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 433 (.mul 330 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_434 (env : ℕ → ℝ) :
    Annotated.value graph env 434 = Annotated.value graph env 123 * Annotated.value graph env 433 := by
  simpa [Instr.value] using Annotated.value_at graph env 434 (.mul 123 433)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_435 (env : ℕ → ℝ) :
    Annotated.value graph env 435 = Annotated.value graph env 126 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 435 (.mul 126 5)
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
    Annotated.value graph env 438 = Annotated.value graph env 123 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 438 (.mul 123 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_439 (env : ℕ → ℝ) :
    Annotated.value graph env 439 = Annotated.value graph env 126 * Annotated.value graph env 433 := by
  simpa [Instr.value] using Annotated.value_at graph env 439 (.mul 126 433)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_440 (env : ℕ → ℝ) :
    Annotated.value graph env 440 = Annotated.value graph env 438 + Annotated.value graph env 439 := by
  simpa [Instr.value] using Annotated.value_at graph env 440 (.add 438 439)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_441 (env : ℕ → ℝ) :
    Annotated.value graph env 441 = Annotated.value graph env 423 + Annotated.value graph env 437 := by
  simpa [Instr.value] using Annotated.value_at graph env 441 (.add 423 437)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_442 (env : ℕ → ℝ) :
    Annotated.value graph env 442 = Annotated.value graph env 424 + Annotated.value graph env 440 := by
  simpa [Instr.value] using Annotated.value_at graph env 442 (.add 424 440)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_443 (env : ℕ → ℝ) :
    Annotated.value graph env 443 = (-22 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 443 (.integer (-22))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_444 (env : ℕ → ℝ) :
    Annotated.value graph env 444 = Annotated.value graph env 339 * Annotated.value graph env 443 := by
  simpa [Instr.value] using Annotated.value_at graph env 444 (.mul 339 443)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_445 (env : ℕ → ℝ) :
    Annotated.value graph env 445 = Annotated.value graph env 123 * Annotated.value graph env 444 := by
  simpa [Instr.value] using Annotated.value_at graph env 445 (.mul 123 444)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_446 (env : ℕ → ℝ) :
    Annotated.value graph env 446 = Annotated.value graph env 445 + Annotated.value graph env 436 := by
  simpa [Instr.value] using Annotated.value_at graph env 446 (.add 445 436)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_447 (env : ℕ → ℝ) :
    Annotated.value graph env 447 = Annotated.value graph env 126 * Annotated.value graph env 444 := by
  simpa [Instr.value] using Annotated.value_at graph env 447 (.mul 126 444)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_448 (env : ℕ → ℝ) :
    Annotated.value graph env 448 = Annotated.value graph env 438 + Annotated.value graph env 447 := by
  simpa [Instr.value] using Annotated.value_at graph env 448 (.add 438 447)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_449 (env : ℕ → ℝ) :
    Annotated.value graph env 449 = Annotated.value graph env 431 + Annotated.value graph env 446 := by
  simpa [Instr.value] using Annotated.value_at graph env 449 (.add 431 446)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_450 (env : ℕ → ℝ) :
    Annotated.value graph env 450 = Annotated.value graph env 432 + Annotated.value graph env 448 := by
  simpa [Instr.value] using Annotated.value_at graph env 450 (.add 432 448)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_451 (env : ℕ → ℝ) :
    Annotated.value graph env 451 = Annotated.value graph env 331 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 451 (.mul 331 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_452 (env : ℕ → ℝ) :
    Annotated.value graph env 452 = Annotated.value graph env 165 * Annotated.value graph env 451 := by
  simpa [Instr.value] using Annotated.value_at graph env 452 (.mul 165 451)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_453 (env : ℕ → ℝ) :
    Annotated.value graph env 453 = Annotated.value graph env 168 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 453 (.mul 168 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_454 (env : ℕ → ℝ) :
    Annotated.value graph env 454 = -Annotated.value graph env 453 := by
  simpa [Instr.value] using Annotated.value_at graph env 454 (.neg 453)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_455 (env : ℕ → ℝ) :
    Annotated.value graph env 455 = Annotated.value graph env 452 + Annotated.value graph env 454 := by
  simpa [Instr.value] using Annotated.value_at graph env 455 (.add 452 454)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_456 (env : ℕ → ℝ) :
    Annotated.value graph env 456 = Annotated.value graph env 165 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 456 (.mul 165 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_457 (env : ℕ → ℝ) :
    Annotated.value graph env 457 = Annotated.value graph env 168 * Annotated.value graph env 451 := by
  simpa [Instr.value] using Annotated.value_at graph env 457 (.mul 168 451)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_458 (env : ℕ → ℝ) :
    Annotated.value graph env 458 = Annotated.value graph env 456 + Annotated.value graph env 457 := by
  simpa [Instr.value] using Annotated.value_at graph env 458 (.add 456 457)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_459 (env : ℕ → ℝ) :
    Annotated.value graph env 459 = Annotated.value graph env 441 + Annotated.value graph env 455 := by
  simpa [Instr.value] using Annotated.value_at graph env 459 (.add 441 455)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_460 (env : ℕ → ℝ) :
    Annotated.value graph env 460 = Annotated.value graph env 442 + Annotated.value graph env 458 := by
  simpa [Instr.value] using Annotated.value_at graph env 460 (.add 442 458)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_461 (env : ℕ → ℝ) :
    Annotated.value graph env 461 = (-26 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 461 (.integer (-26))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_462 (env : ℕ → ℝ) :
    Annotated.value graph env 462 = Annotated.value graph env 340 * Annotated.value graph env 461 := by
  simpa [Instr.value] using Annotated.value_at graph env 462 (.mul 340 461)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_463 (env : ℕ → ℝ) :
    Annotated.value graph env 463 = Annotated.value graph env 165 * Annotated.value graph env 462 := by
  simpa [Instr.value] using Annotated.value_at graph env 463 (.mul 165 462)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_464 (env : ℕ → ℝ) :
    Annotated.value graph env 464 = Annotated.value graph env 463 + Annotated.value graph env 454 := by
  simpa [Instr.value] using Annotated.value_at graph env 464 (.add 463 454)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_465 (env : ℕ → ℝ) :
    Annotated.value graph env 465 = Annotated.value graph env 168 * Annotated.value graph env 462 := by
  simpa [Instr.value] using Annotated.value_at graph env 465 (.mul 168 462)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_466 (env : ℕ → ℝ) :
    Annotated.value graph env 466 = Annotated.value graph env 456 + Annotated.value graph env 465 := by
  simpa [Instr.value] using Annotated.value_at graph env 466 (.add 456 465)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_467 (env : ℕ → ℝ) :
    Annotated.value graph env 467 = Annotated.value graph env 449 + Annotated.value graph env 464 := by
  simpa [Instr.value] using Annotated.value_at graph env 467 (.add 449 464)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_468 (env : ℕ → ℝ) :
    Annotated.value graph env 468 = Annotated.value graph env 450 + Annotated.value graph env 466 := by
  simpa [Instr.value] using Annotated.value_at graph env 468 (.add 450 466)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_469 (env : ℕ → ℝ) :
    Annotated.value graph env 469 = Annotated.value graph env 332 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 469 (.mul 332 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_470 (env : ℕ → ℝ) :
    Annotated.value graph env 470 = Annotated.value graph env 214 * Annotated.value graph env 469 := by
  simpa [Instr.value] using Annotated.value_at graph env 470 (.mul 214 469)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_471 (env : ℕ → ℝ) :
    Annotated.value graph env 471 = Annotated.value graph env 217 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 471 (.mul 217 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_472 (env : ℕ → ℝ) :
    Annotated.value graph env 472 = -Annotated.value graph env 471 := by
  simpa [Instr.value] using Annotated.value_at graph env 472 (.neg 471)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_473 (env : ℕ → ℝ) :
    Annotated.value graph env 473 = Annotated.value graph env 470 + Annotated.value graph env 472 := by
  simpa [Instr.value] using Annotated.value_at graph env 473 (.add 470 472)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_474 (env : ℕ → ℝ) :
    Annotated.value graph env 474 = Annotated.value graph env 214 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 474 (.mul 214 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_475 (env : ℕ → ℝ) :
    Annotated.value graph env 475 = Annotated.value graph env 217 * Annotated.value graph env 469 := by
  simpa [Instr.value] using Annotated.value_at graph env 475 (.mul 217 469)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_476 (env : ℕ → ℝ) :
    Annotated.value graph env 476 = Annotated.value graph env 474 + Annotated.value graph env 475 := by
  simpa [Instr.value] using Annotated.value_at graph env 476 (.add 474 475)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_477 (env : ℕ → ℝ) :
    Annotated.value graph env 477 = Annotated.value graph env 459 + Annotated.value graph env 473 := by
  simpa [Instr.value] using Annotated.value_at graph env 477 (.add 459 473)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_478 (env : ℕ → ℝ) :
    Annotated.value graph env 478 = Annotated.value graph env 460 + Annotated.value graph env 476 := by
  simpa [Instr.value] using Annotated.value_at graph env 478 (.add 460 476)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_479 (env : ℕ → ℝ) :
    Annotated.value graph env 479 = (-30 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 479 (.integer (-30))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_480 (env : ℕ → ℝ) :
    Annotated.value graph env 480 = Annotated.value graph env 341 * Annotated.value graph env 479 := by
  simpa [Instr.value] using Annotated.value_at graph env 480 (.mul 341 479)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_481 (env : ℕ → ℝ) :
    Annotated.value graph env 481 = Annotated.value graph env 214 * Annotated.value graph env 480 := by
  simpa [Instr.value] using Annotated.value_at graph env 481 (.mul 214 480)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_482 (env : ℕ → ℝ) :
    Annotated.value graph env 482 = Annotated.value graph env 481 + Annotated.value graph env 472 := by
  simpa [Instr.value] using Annotated.value_at graph env 482 (.add 481 472)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_483 (env : ℕ → ℝ) :
    Annotated.value graph env 483 = Annotated.value graph env 217 * Annotated.value graph env 480 := by
  simpa [Instr.value] using Annotated.value_at graph env 483 (.mul 217 480)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_484 (env : ℕ → ℝ) :
    Annotated.value graph env 484 = Annotated.value graph env 474 + Annotated.value graph env 483 := by
  simpa [Instr.value] using Annotated.value_at graph env 484 (.add 474 483)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_485 (env : ℕ → ℝ) :
    Annotated.value graph env 485 = Annotated.value graph env 467 + Annotated.value graph env 482 := by
  simpa [Instr.value] using Annotated.value_at graph env 485 (.add 467 482)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_486 (env : ℕ → ℝ) :
    Annotated.value graph env 486 = Annotated.value graph env 468 + Annotated.value graph env 484 := by
  simpa [Instr.value] using Annotated.value_at graph env 486 (.add 468 484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_487 (env : ℕ → ℝ) :
    Annotated.value graph env 487 = Annotated.value graph env 333 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 487 (.mul 333 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_488 (env : ℕ → ℝ) :
    Annotated.value graph env 488 = Annotated.value graph env 270 * Annotated.value graph env 487 := by
  simpa [Instr.value] using Annotated.value_at graph env 488 (.mul 270 487)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_489 (env : ℕ → ℝ) :
    Annotated.value graph env 489 = Annotated.value graph env 273 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 489 (.mul 273 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_490 (env : ℕ → ℝ) :
    Annotated.value graph env 490 = -Annotated.value graph env 489 := by
  simpa [Instr.value] using Annotated.value_at graph env 490 (.neg 489)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_491 (env : ℕ → ℝ) :
    Annotated.value graph env 491 = Annotated.value graph env 488 + Annotated.value graph env 490 := by
  simpa [Instr.value] using Annotated.value_at graph env 491 (.add 488 490)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_492 (env : ℕ → ℝ) :
    Annotated.value graph env 492 = Annotated.value graph env 270 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 492 (.mul 270 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_493 (env : ℕ → ℝ) :
    Annotated.value graph env 493 = Annotated.value graph env 273 * Annotated.value graph env 487 := by
  simpa [Instr.value] using Annotated.value_at graph env 493 (.mul 273 487)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_494 (env : ℕ → ℝ) :
    Annotated.value graph env 494 = Annotated.value graph env 492 + Annotated.value graph env 493 := by
  simpa [Instr.value] using Annotated.value_at graph env 494 (.add 492 493)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_495 (env : ℕ → ℝ) :
    Annotated.value graph env 495 = Annotated.value graph env 477 + Annotated.value graph env 491 := by
  simpa [Instr.value] using Annotated.value_at graph env 495 (.add 477 491)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_496 (env : ℕ → ℝ) :
    Annotated.value graph env 496 = Annotated.value graph env 478 + Annotated.value graph env 494 := by
  simpa [Instr.value] using Annotated.value_at graph env 496 (.add 478 494)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_497 (env : ℕ → ℝ) :
    Annotated.value graph env 497 = (-34 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 497 (.integer (-34))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_498 (env : ℕ → ℝ) :
    Annotated.value graph env 498 = Annotated.value graph env 342 * Annotated.value graph env 497 := by
  simpa [Instr.value] using Annotated.value_at graph env 498 (.mul 342 497)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_499 (env : ℕ → ℝ) :
    Annotated.value graph env 499 = Annotated.value graph env 270 * Annotated.value graph env 498 := by
  simpa [Instr.value] using Annotated.value_at graph env 499 (.mul 270 498)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_500 (env : ℕ → ℝ) :
    Annotated.value graph env 500 = Annotated.value graph env 499 + Annotated.value graph env 490 := by
  simpa [Instr.value] using Annotated.value_at graph env 500 (.add 499 490)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_501 (env : ℕ → ℝ) :
    Annotated.value graph env 501 = Annotated.value graph env 273 * Annotated.value graph env 498 := by
  simpa [Instr.value] using Annotated.value_at graph env 501 (.mul 273 498)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_502 (env : ℕ → ℝ) :
    Annotated.value graph env 502 = Annotated.value graph env 492 + Annotated.value graph env 501 := by
  simpa [Instr.value] using Annotated.value_at graph env 502 (.add 492 501)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_503 (env : ℕ → ℝ) :
    Annotated.value graph env 503 = Annotated.value graph env 485 + Annotated.value graph env 500 := by
  simpa [Instr.value] using Annotated.value_at graph env 503 (.add 485 500)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_504 (env : ℕ → ℝ) :
    Annotated.value graph env 504 = Annotated.value graph env 486 + Annotated.value graph env 502 := by
  simpa [Instr.value] using Annotated.value_at graph env 504 (.add 486 502)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_505 (env : ℕ → ℝ) :
    Annotated.value graph env 505 = env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 505 (.input 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_506 (env : ℕ → ℝ) :
    Annotated.value graph env 506 = Annotated.value graph env 495 + Annotated.value graph env 505 := by
  simpa [Instr.value] using Annotated.value_at graph env 506 (.add 495 505)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_507 (env : ℕ → ℝ) :
    Annotated.value graph env 507 = env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 507 (.input 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_508 (env : ℕ → ℝ) :
    Annotated.value graph env 508 = Annotated.value graph env 496 + Annotated.value graph env 507 := by
  simpa [Instr.value] using Annotated.value_at graph env 508 (.add 496 507)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_509 (env : ℕ → ℝ) :
    Annotated.value graph env 509 = env 6 := by
  simpa [Instr.value] using Annotated.value_at graph env 509 (.input 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_510 (env : ℕ → ℝ) :
    Annotated.value graph env 510 = Annotated.value graph env 503 + Annotated.value graph env 509 := by
  simpa [Instr.value] using Annotated.value_at graph env 510 (.add 503 509)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_511 (env : ℕ → ℝ) :
    Annotated.value graph env 511 = env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 511 (.input 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_512 (env : ℕ → ℝ) :
    Annotated.value graph env 512 = Annotated.value graph env 504 + Annotated.value graph env 511 := by
  simpa [Instr.value] using Annotated.value_at graph env 512 (.add 504 511)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_513 (env : ℕ → ℝ) :
    Annotated.value graph env 513 = Annotated.value graph env 2 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 513 (.mul 2 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_514 (env : ℕ → ℝ) :
    Annotated.value graph env 514 = Annotated.value graph env 513 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 514 (.add 513 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_515 (env : ℕ → ℝ) :
    Annotated.value graph env 515 = Annotated.value graph env 513 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 515 (.add 513 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_516 (env : ℕ → ℝ) :
    Annotated.value graph env 516 = Annotated.value graph env 513 * Annotated.value graph env 514 := by
  simpa [Instr.value] using Annotated.value_at graph env 516 (.mul 513 514)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_517 (env : ℕ → ℝ) :
    Annotated.value graph env 517 = Annotated.value graph env 516 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 517 (.add 516 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_518 (env : ℕ → ℝ) :
    Annotated.value graph env 518 = Annotated.value graph env 513 * Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 518 (.mul 513 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_519 (env : ℕ → ℝ) :
    Annotated.value graph env 519 = Annotated.value graph env 518 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 519 (.add 518 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_520 (env : ℕ → ℝ) :
    Annotated.value graph env 520 = Annotated.value graph env 513 * Annotated.value graph env 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 520 (.mul 513 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_521 (env : ℕ → ℝ) :
    Annotated.value graph env 521 = Annotated.value graph env 520 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 521 (.add 520 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_522 (env : ℕ → ℝ) :
    Annotated.value graph env 522 = Annotated.value graph env 513 * Annotated.value graph env 517 := by
  simpa [Instr.value] using Annotated.value_at graph env 522 (.mul 513 517)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_523 (env : ℕ → ℝ) :
    Annotated.value graph env 523 = -Annotated.value graph env 514 := by
  simpa [Instr.value] using Annotated.value_at graph env 523 (.neg 514)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_524 (env : ℕ → ℝ) :
    Annotated.value graph env 524 = Annotated.value graph env 522 + Annotated.value graph env 523 := by
  simpa [Instr.value] using Annotated.value_at graph env 524 (.add 522 523)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_525 (env : ℕ → ℝ) :
    Annotated.value graph env 525 = Annotated.value graph env 513 * Annotated.value graph env 519 := by
  simpa [Instr.value] using Annotated.value_at graph env 525 (.mul 513 519)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_526 (env : ℕ → ℝ) :
    Annotated.value graph env 526 = -Annotated.value graph env 515 := by
  simpa [Instr.value] using Annotated.value_at graph env 526 (.neg 515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_527 (env : ℕ → ℝ) :
    Annotated.value graph env 527 = Annotated.value graph env 525 + Annotated.value graph env 526 := by
  simpa [Instr.value] using Annotated.value_at graph env 527 (.add 525 526)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_528 (env : ℕ → ℝ) :
    Annotated.value graph env 528 = Annotated.value graph env 513 * Annotated.value graph env 521 := by
  simpa [Instr.value] using Annotated.value_at graph env 528 (.mul 513 521)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_529 (env : ℕ → ℝ) :
    Annotated.value graph env 529 = -Annotated.value graph env 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 529 (.neg 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_530 (env : ℕ → ℝ) :
    Annotated.value graph env 530 = Annotated.value graph env 528 + Annotated.value graph env 529 := by
  simpa [Instr.value] using Annotated.value_at graph env 530 (.add 528 529)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_531 (env : ℕ → ℝ) :
    Annotated.value graph env 531 = Annotated.value graph env 513 * Annotated.value graph env 524 := by
  simpa [Instr.value] using Annotated.value_at graph env 531 (.mul 513 524)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_532 (env : ℕ → ℝ) :
    Annotated.value graph env 532 = -Annotated.value graph env 517 := by
  simpa [Instr.value] using Annotated.value_at graph env 532 (.neg 517)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_533 (env : ℕ → ℝ) :
    Annotated.value graph env 533 = Annotated.value graph env 531 + Annotated.value graph env 532 := by
  simpa [Instr.value] using Annotated.value_at graph env 533 (.add 531 532)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_534 (env : ℕ → ℝ) :
    Annotated.value graph env 534 = Annotated.value graph env 513 * Annotated.value graph env 527 := by
  simpa [Instr.value] using Annotated.value_at graph env 534 (.mul 513 527)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_535 (env : ℕ → ℝ) :
    Annotated.value graph env 535 = -Annotated.value graph env 519 := by
  simpa [Instr.value] using Annotated.value_at graph env 535 (.neg 519)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_536 (env : ℕ → ℝ) :
    Annotated.value graph env 536 = Annotated.value graph env 534 + Annotated.value graph env 535 := by
  simpa [Instr.value] using Annotated.value_at graph env 536 (.add 534 535)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_537 (env : ℕ → ℝ) :
    Annotated.value graph env 537 = Annotated.value graph env 513 * Annotated.value graph env 530 := by
  simpa [Instr.value] using Annotated.value_at graph env 537 (.mul 513 530)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_538 (env : ℕ → ℝ) :
    Annotated.value graph env 538 = -Annotated.value graph env 521 := by
  simpa [Instr.value] using Annotated.value_at graph env 538 (.neg 521)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_539 (env : ℕ → ℝ) :
    Annotated.value graph env 539 = Annotated.value graph env 537 + Annotated.value graph env 538 := by
  simpa [Instr.value] using Annotated.value_at graph env 539 (.add 537 538)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_540 (env : ℕ → ℝ) :
    Annotated.value graph env 540 = Annotated.value graph env 513 * Annotated.value graph env 533 := by
  simpa [Instr.value] using Annotated.value_at graph env 540 (.mul 513 533)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_541 (env : ℕ → ℝ) :
    Annotated.value graph env 541 = -Annotated.value graph env 524 := by
  simpa [Instr.value] using Annotated.value_at graph env 541 (.neg 524)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_542 (env : ℕ → ℝ) :
    Annotated.value graph env 542 = Annotated.value graph env 540 + Annotated.value graph env 541 := by
  simpa [Instr.value] using Annotated.value_at graph env 542 (.add 540 541)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_543 (env : ℕ → ℝ) :
    Annotated.value graph env 543 = Annotated.value graph env 513 * Annotated.value graph env 536 := by
  simpa [Instr.value] using Annotated.value_at graph env 543 (.mul 513 536)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_544 (env : ℕ → ℝ) :
    Annotated.value graph env 544 = -Annotated.value graph env 527 := by
  simpa [Instr.value] using Annotated.value_at graph env 544 (.neg 527)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_545 (env : ℕ → ℝ) :
    Annotated.value graph env 545 = Annotated.value graph env 543 + Annotated.value graph env 544 := by
  simpa [Instr.value] using Annotated.value_at graph env 545 (.add 543 544)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_546 (env : ℕ → ℝ) :
    Annotated.value graph env 546 = Annotated.value graph env 513 * Annotated.value graph env 539 := by
  simpa [Instr.value] using Annotated.value_at graph env 546 (.mul 513 539)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_547 (env : ℕ → ℝ) :
    Annotated.value graph env 547 = -Annotated.value graph env 530 := by
  simpa [Instr.value] using Annotated.value_at graph env 547 (.neg 530)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_548 (env : ℕ → ℝ) :
    Annotated.value graph env 548 = Annotated.value graph env 546 + Annotated.value graph env 547 := by
  simpa [Instr.value] using Annotated.value_at graph env 548 (.add 546 547)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_549 (env : ℕ → ℝ) :
    Annotated.value graph env 549 = Annotated.value graph env 513 * Annotated.value graph env 542 := by
  simpa [Instr.value] using Annotated.value_at graph env 549 (.mul 513 542)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_550 (env : ℕ → ℝ) :
    Annotated.value graph env 550 = -Annotated.value graph env 533 := by
  simpa [Instr.value] using Annotated.value_at graph env 550 (.neg 533)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_551 (env : ℕ → ℝ) :
    Annotated.value graph env 551 = Annotated.value graph env 549 + Annotated.value graph env 550 := by
  simpa [Instr.value] using Annotated.value_at graph env 551 (.add 549 550)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_552 (env : ℕ → ℝ) :
    Annotated.value graph env 552 = Annotated.value graph env 513 * Annotated.value graph env 545 := by
  simpa [Instr.value] using Annotated.value_at graph env 552 (.mul 513 545)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_553 (env : ℕ → ℝ) :
    Annotated.value graph env 553 = -Annotated.value graph env 536 := by
  simpa [Instr.value] using Annotated.value_at graph env 553 (.neg 536)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_554 (env : ℕ → ℝ) :
    Annotated.value graph env 554 = Annotated.value graph env 552 + Annotated.value graph env 553 := by
  simpa [Instr.value] using Annotated.value_at graph env 554 (.add 552 553)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_555 (env : ℕ → ℝ) :
    Annotated.value graph env 555 = Annotated.value graph env 513 * Annotated.value graph env 548 := by
  simpa [Instr.value] using Annotated.value_at graph env 555 (.mul 513 548)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_556 (env : ℕ → ℝ) :
    Annotated.value graph env 556 = -Annotated.value graph env 539 := by
  simpa [Instr.value] using Annotated.value_at graph env 556 (.neg 539)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_557 (env : ℕ → ℝ) :
    Annotated.value graph env 557 = Annotated.value graph env 555 + Annotated.value graph env 556 := by
  simpa [Instr.value] using Annotated.value_at graph env 557 (.add 555 556)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_558 (env : ℕ → ℝ) :
    Annotated.value graph env 558 = Annotated.value graph env 513 * Annotated.value graph env 551 := by
  simpa [Instr.value] using Annotated.value_at graph env 558 (.mul 513 551)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_559 (env : ℕ → ℝ) :
    Annotated.value graph env 559 = -Annotated.value graph env 542 := by
  simpa [Instr.value] using Annotated.value_at graph env 559 (.neg 542)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_560 (env : ℕ → ℝ) :
    Annotated.value graph env 560 = Annotated.value graph env 558 + Annotated.value graph env 559 := by
  simpa [Instr.value] using Annotated.value_at graph env 560 (.add 558 559)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_561 (env : ℕ → ℝ) :
    Annotated.value graph env 561 = Annotated.value graph env 513 * Annotated.value graph env 554 := by
  simpa [Instr.value] using Annotated.value_at graph env 561 (.mul 513 554)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_562 (env : ℕ → ℝ) :
    Annotated.value graph env 562 = -Annotated.value graph env 545 := by
  simpa [Instr.value] using Annotated.value_at graph env 562 (.neg 545)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_563 (env : ℕ → ℝ) :
    Annotated.value graph env 563 = Annotated.value graph env 561 + Annotated.value graph env 562 := by
  simpa [Instr.value] using Annotated.value_at graph env 563 (.add 561 562)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_564 (env : ℕ → ℝ) :
    Annotated.value graph env 564 = Annotated.value graph env 513 * Annotated.value graph env 557 := by
  simpa [Instr.value] using Annotated.value_at graph env 564 (.mul 513 557)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_565 (env : ℕ → ℝ) :
    Annotated.value graph env 565 = -Annotated.value graph env 548 := by
  simpa [Instr.value] using Annotated.value_at graph env 565 (.neg 548)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_566 (env : ℕ → ℝ) :
    Annotated.value graph env 566 = Annotated.value graph env 564 + Annotated.value graph env 565 := by
  simpa [Instr.value] using Annotated.value_at graph env 566 (.add 564 565)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_567 (env : ℕ → ℝ) :
    Annotated.value graph env 567 = Annotated.value graph env 4 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 567 (.mul 4 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_568 (env : ℕ → ℝ) :
    Annotated.value graph env 568 = Annotated.value graph env 567 + Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 568 (.add 567 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_569 (env : ℕ → ℝ) :
    Annotated.value graph env 569 = Annotated.value graph env 361 * Annotated.value graph env 568 := by
  simpa [Instr.value] using Annotated.value_at graph env 569 (.mul 361 568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_570 (env : ℕ → ℝ) :
    Annotated.value graph env 570 = Annotated.value graph env 4 * Annotated.value graph env 569 := by
  simpa [Instr.value] using Annotated.value_at graph env 570 (.mul 4 569)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_571 (env : ℕ → ℝ) :
    Annotated.value graph env 571 = Annotated.value graph env 570 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 571 (.add 570 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_572 (env : ℕ → ℝ) :
    Annotated.value graph env 572 = Annotated.value graph env 5 * Annotated.value graph env 569 := by
  simpa [Instr.value] using Annotated.value_at graph env 572 (.mul 5 569)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_573 (env : ℕ → ℝ) :
    Annotated.value graph env 573 = Annotated.value graph env 348 + Annotated.value graph env 572 := by
  simpa [Instr.value] using Annotated.value_at graph env 573 (.add 348 572)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_574 (env : ℕ → ℝ) :
    Annotated.value graph env 574 = Annotated.value graph env 5 + Annotated.value graph env 571 := by
  simpa [Instr.value] using Annotated.value_at graph env 574 (.add 5 571)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_575 (env : ℕ → ℝ) :
    Annotated.value graph env 575 = Annotated.value graph env 5 + Annotated.value graph env 573 := by
  simpa [Instr.value] using Annotated.value_at graph env 575 (.add 5 573)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_576 (env : ℕ → ℝ) :
    Annotated.value graph env 576 = Annotated.value graph env 335 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 576 (.mul 335 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_577 (env : ℕ → ℝ) :
    Annotated.value graph env 577 = Annotated.value graph env 576 * Annotated.value graph env 568 := by
  simpa [Instr.value] using Annotated.value_at graph env 577 (.mul 576 568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_578 (env : ℕ → ℝ) :
    Annotated.value graph env 578 = Annotated.value graph env 4 * Annotated.value graph env 577 := by
  simpa [Instr.value] using Annotated.value_at graph env 578 (.mul 4 577)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_579 (env : ℕ → ℝ) :
    Annotated.value graph env 579 = Annotated.value graph env 578 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 579 (.add 578 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_580 (env : ℕ → ℝ) :
    Annotated.value graph env 580 = Annotated.value graph env 5 * Annotated.value graph env 577 := by
  simpa [Instr.value] using Annotated.value_at graph env 580 (.mul 5 577)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_581 (env : ℕ → ℝ) :
    Annotated.value graph env 581 = Annotated.value graph env 348 + Annotated.value graph env 580 := by
  simpa [Instr.value] using Annotated.value_at graph env 581 (.add 348 580)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_582 (env : ℕ → ℝ) :
    Annotated.value graph env 582 = Annotated.value graph env 5 + Annotated.value graph env 579 := by
  simpa [Instr.value] using Annotated.value_at graph env 582 (.add 5 579)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_583 (env : ℕ → ℝ) :
    Annotated.value graph env 583 = Annotated.value graph env 5 + Annotated.value graph env 581 := by
  simpa [Instr.value] using Annotated.value_at graph env 583 (.add 5 581)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_584 (env : ℕ → ℝ) :
    Annotated.value graph env 584 = Annotated.value graph env 372 * Annotated.value graph env 568 := by
  simpa [Instr.value] using Annotated.value_at graph env 584 (.mul 372 568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_585 (env : ℕ → ℝ) :
    Annotated.value graph env 585 = Annotated.value graph env 4 * Annotated.value graph env 584 := by
  simpa [Instr.value] using Annotated.value_at graph env 585 (.mul 4 584)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_586 (env : ℕ → ℝ) :
    Annotated.value graph env 586 = Annotated.value graph env 585 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 586 (.add 585 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_587 (env : ℕ → ℝ) :
    Annotated.value graph env 587 = Annotated.value graph env 5 * Annotated.value graph env 584 := by
  simpa [Instr.value] using Annotated.value_at graph env 587 (.mul 5 584)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_588 (env : ℕ → ℝ) :
    Annotated.value graph env 588 = Annotated.value graph env 348 + Annotated.value graph env 587 := by
  simpa [Instr.value] using Annotated.value_at graph env 588 (.add 348 587)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_589 (env : ℕ → ℝ) :
    Annotated.value graph env 589 = Annotated.value graph env 5 + Annotated.value graph env 586 := by
  simpa [Instr.value] using Annotated.value_at graph env 589 (.add 5 586)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_590 (env : ℕ → ℝ) :
    Annotated.value graph env 590 = Annotated.value graph env 5 + Annotated.value graph env 588 := by
  simpa [Instr.value] using Annotated.value_at graph env 590 (.add 5 588)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_591 (env : ℕ → ℝ) :
    Annotated.value graph env 591 = (6 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 591 (.integer 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_592 (env : ℕ → ℝ) :
    Annotated.value graph env 592 = Annotated.value graph env 326 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 592 (.mul 326 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_593 (env : ℕ → ℝ) :
    Annotated.value graph env 593 = Annotated.value graph env 592 * Annotated.value graph env 568 := by
  simpa [Instr.value] using Annotated.value_at graph env 593 (.mul 592 568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_594 (env : ℕ → ℝ) :
    Annotated.value graph env 594 = Annotated.value graph env 4 * Annotated.value graph env 593 := by
  simpa [Instr.value] using Annotated.value_at graph env 594 (.mul 4 593)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_595 (env : ℕ → ℝ) :
    Annotated.value graph env 595 = Annotated.value graph env 594 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 595 (.add 594 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_596 (env : ℕ → ℝ) :
    Annotated.value graph env 596 = Annotated.value graph env 5 * Annotated.value graph env 593 := by
  simpa [Instr.value] using Annotated.value_at graph env 596 (.mul 5 593)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_597 (env : ℕ → ℝ) :
    Annotated.value graph env 597 = Annotated.value graph env 348 + Annotated.value graph env 596 := by
  simpa [Instr.value] using Annotated.value_at graph env 597 (.add 348 596)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_598 (env : ℕ → ℝ) :
    Annotated.value graph env 598 = Annotated.value graph env 5 + Annotated.value graph env 595 := by
  simpa [Instr.value] using Annotated.value_at graph env 598 (.add 5 595)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_599 (env : ℕ → ℝ) :
    Annotated.value graph env 599 = Annotated.value graph env 5 + Annotated.value graph env 597 := by
  simpa [Instr.value] using Annotated.value_at graph env 599 (.add 5 597)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_600 (env : ℕ → ℝ) :
    Annotated.value graph env 600 = Annotated.value graph env 4 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 600 (.mul 4 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_601 (env : ℕ → ℝ) :
    Annotated.value graph env 601 = Annotated.value graph env 600 + Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 601 (.add 600 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_602 (env : ℕ → ℝ) :
    Annotated.value graph env 602 = Annotated.value graph env 514 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 602 (.mul 514 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_603 (env : ℕ → ℝ) :
    Annotated.value graph env 603 = Annotated.value graph env 601 + Annotated.value graph env 602 := by
  simpa [Instr.value] using Annotated.value_at graph env 603 (.add 601 602)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_604 (env : ℕ → ℝ) :
    Annotated.value graph env 604 = Annotated.value graph env 515 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 604 (.mul 515 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_605 (env : ℕ → ℝ) :
    Annotated.value graph env 605 = Annotated.value graph env 601 + Annotated.value graph env 604 := by
  simpa [Instr.value] using Annotated.value_at graph env 605 (.add 601 604)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_606 (env : ℕ → ℝ) :
    Annotated.value graph env 606 = Annotated.value graph env 379 * Annotated.value graph env 603 := by
  simpa [Instr.value] using Annotated.value_at graph env 606 (.mul 379 603)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_607 (env : ℕ → ℝ) :
    Annotated.value graph env 607 = Annotated.value graph env 32 * Annotated.value graph env 606 := by
  simpa [Instr.value] using Annotated.value_at graph env 607 (.mul 32 606)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_608 (env : ℕ → ℝ) :
    Annotated.value graph env 608 = Annotated.value graph env 35 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 608 (.mul 35 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_609 (env : ℕ → ℝ) :
    Annotated.value graph env 609 = -Annotated.value graph env 608 := by
  simpa [Instr.value] using Annotated.value_at graph env 609 (.neg 608)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_610 (env : ℕ → ℝ) :
    Annotated.value graph env 610 = Annotated.value graph env 607 + Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 610 (.add 607 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_611 (env : ℕ → ℝ) :
    Annotated.value graph env 611 = Annotated.value graph env 32 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 611 (.mul 32 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_612 (env : ℕ → ℝ) :
    Annotated.value graph env 612 = Annotated.value graph env 35 * Annotated.value graph env 606 := by
  simpa [Instr.value] using Annotated.value_at graph env 612 (.mul 35 606)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_613 (env : ℕ → ℝ) :
    Annotated.value graph env 613 = Annotated.value graph env 611 + Annotated.value graph env 612 := by
  simpa [Instr.value] using Annotated.value_at graph env 613 (.add 611 612)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_614 (env : ℕ → ℝ) :
    Annotated.value graph env 614 = Annotated.value graph env 574 + Annotated.value graph env 610 := by
  simpa [Instr.value] using Annotated.value_at graph env 614 (.add 574 610)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_615 (env : ℕ → ℝ) :
    Annotated.value graph env 615 = Annotated.value graph env 575 + Annotated.value graph env 613 := by
  simpa [Instr.value] using Annotated.value_at graph env 615 (.add 575 613)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_616 (env : ℕ → ℝ) :
    Annotated.value graph env 616 = Annotated.value graph env 336 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 616 (.mul 336 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_617 (env : ℕ → ℝ) :
    Annotated.value graph env 617 = Annotated.value graph env 616 * Annotated.value graph env 605 := by
  simpa [Instr.value] using Annotated.value_at graph env 617 (.mul 616 605)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_618 (env : ℕ → ℝ) :
    Annotated.value graph env 618 = Annotated.value graph env 32 * Annotated.value graph env 617 := by
  simpa [Instr.value] using Annotated.value_at graph env 618 (.mul 32 617)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_619 (env : ℕ → ℝ) :
    Annotated.value graph env 619 = Annotated.value graph env 618 + Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 619 (.add 618 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_620 (env : ℕ → ℝ) :
    Annotated.value graph env 620 = Annotated.value graph env 35 * Annotated.value graph env 617 := by
  simpa [Instr.value] using Annotated.value_at graph env 620 (.mul 35 617)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_621 (env : ℕ → ℝ) :
    Annotated.value graph env 621 = Annotated.value graph env 611 + Annotated.value graph env 620 := by
  simpa [Instr.value] using Annotated.value_at graph env 621 (.add 611 620)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_622 (env : ℕ → ℝ) :
    Annotated.value graph env 622 = Annotated.value graph env 582 + Annotated.value graph env 619 := by
  simpa [Instr.value] using Annotated.value_at graph env 622 (.add 582 619)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_623 (env : ℕ → ℝ) :
    Annotated.value graph env 623 = Annotated.value graph env 583 + Annotated.value graph env 621 := by
  simpa [Instr.value] using Annotated.value_at graph env 623 (.add 583 621)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_624 (env : ℕ → ℝ) :
    Annotated.value graph env 624 = Annotated.value graph env 390 * Annotated.value graph env 603 := by
  simpa [Instr.value] using Annotated.value_at graph env 624 (.mul 390 603)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_625 (env : ℕ → ℝ) :
    Annotated.value graph env 625 = Annotated.value graph env 32 * Annotated.value graph env 624 := by
  simpa [Instr.value] using Annotated.value_at graph env 625 (.mul 32 624)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_626 (env : ℕ → ℝ) :
    Annotated.value graph env 626 = Annotated.value graph env 625 + Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 626 (.add 625 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_627 (env : ℕ → ℝ) :
    Annotated.value graph env 627 = Annotated.value graph env 35 * Annotated.value graph env 624 := by
  simpa [Instr.value] using Annotated.value_at graph env 627 (.mul 35 624)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_628 (env : ℕ → ℝ) :
    Annotated.value graph env 628 = Annotated.value graph env 611 + Annotated.value graph env 627 := by
  simpa [Instr.value] using Annotated.value_at graph env 628 (.add 611 627)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_629 (env : ℕ → ℝ) :
    Annotated.value graph env 629 = Annotated.value graph env 589 + Annotated.value graph env 626 := by
  simpa [Instr.value] using Annotated.value_at graph env 629 (.add 589 626)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_630 (env : ℕ → ℝ) :
    Annotated.value graph env 630 = Annotated.value graph env 590 + Annotated.value graph env 628 := by
  simpa [Instr.value] using Annotated.value_at graph env 630 (.add 590 628)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_631 (env : ℕ → ℝ) :
    Annotated.value graph env 631 = (10 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 631 (.integer 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_632 (env : ℕ → ℝ) :
    Annotated.value graph env 632 = Annotated.value graph env 327 * Annotated.value graph env 631 := by
  simpa [Instr.value] using Annotated.value_at graph env 632 (.mul 327 631)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_633 (env : ℕ → ℝ) :
    Annotated.value graph env 633 = Annotated.value graph env 632 * Annotated.value graph env 605 := by
  simpa [Instr.value] using Annotated.value_at graph env 633 (.mul 632 605)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_634 (env : ℕ → ℝ) :
    Annotated.value graph env 634 = Annotated.value graph env 32 * Annotated.value graph env 633 := by
  simpa [Instr.value] using Annotated.value_at graph env 634 (.mul 32 633)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_635 (env : ℕ → ℝ) :
    Annotated.value graph env 635 = Annotated.value graph env 634 + Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 635 (.add 634 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_636 (env : ℕ → ℝ) :
    Annotated.value graph env 636 = Annotated.value graph env 35 * Annotated.value graph env 633 := by
  simpa [Instr.value] using Annotated.value_at graph env 636 (.mul 35 633)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_637 (env : ℕ → ℝ) :
    Annotated.value graph env 637 = Annotated.value graph env 611 + Annotated.value graph env 636 := by
  simpa [Instr.value] using Annotated.value_at graph env 637 (.add 611 636)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_638 (env : ℕ → ℝ) :
    Annotated.value graph env 638 = Annotated.value graph env 598 + Annotated.value graph env 635 := by
  simpa [Instr.value] using Annotated.value_at graph env 638 (.add 598 635)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_639 (env : ℕ → ℝ) :
    Annotated.value graph env 639 = Annotated.value graph env 599 + Annotated.value graph env 637 := by
  simpa [Instr.value] using Annotated.value_at graph env 639 (.add 599 637)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_640 (env : ℕ → ℝ) :
    Annotated.value graph env 640 = Annotated.value graph env 4 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 640 (.add 4 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_641 (env : ℕ → ℝ) :
    Annotated.value graph env 641 = Annotated.value graph env 327 * Annotated.value graph env 640 := by
  simpa [Instr.value] using Annotated.value_at graph env 641 (.mul 327 640)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_642 (env : ℕ → ℝ) :
    Annotated.value graph env 642 = Annotated.value graph env 25 * Annotated.value graph env 641 := by
  simpa [Instr.value] using Annotated.value_at graph env 642 (.mul 25 641)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_643 (env : ℕ → ℝ) :
    Annotated.value graph env 643 = Annotated.value graph env 642 + Annotated.value graph env 364 := by
  simpa [Instr.value] using Annotated.value_at graph env 643 (.add 642 364)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_644 (env : ℕ → ℝ) :
    Annotated.value graph env 644 = Annotated.value graph env 28 * Annotated.value graph env 641 := by
  simpa [Instr.value] using Annotated.value_at graph env 644 (.mul 28 641)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_645 (env : ℕ → ℝ) :
    Annotated.value graph env 645 = Annotated.value graph env 366 + Annotated.value graph env 644 := by
  simpa [Instr.value] using Annotated.value_at graph env 645 (.add 366 644)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_646 (env : ℕ → ℝ) :
    Annotated.value graph env 646 = Annotated.value graph env 5 + Annotated.value graph env 643 := by
  simpa [Instr.value] using Annotated.value_at graph env 646 (.add 5 643)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_647 (env : ℕ → ℝ) :
    Annotated.value graph env 647 = Annotated.value graph env 5 + Annotated.value graph env 645 := by
  simpa [Instr.value] using Annotated.value_at graph env 647 (.add 5 645)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_648 (env : ℕ → ℝ) :
    Annotated.value graph env 648 = Annotated.value graph env 4 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 648 (.mul 4 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_649 (env : ℕ → ℝ) :
    Annotated.value graph env 649 = Annotated.value graph env 648 + Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 649 (.add 648 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_650 (env : ℕ → ℝ) :
    Annotated.value graph env 650 = Annotated.value graph env 514 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 650 (.mul 514 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_651 (env : ℕ → ℝ) :
    Annotated.value graph env 651 = Annotated.value graph env 649 + Annotated.value graph env 650 := by
  simpa [Instr.value] using Annotated.value_at graph env 651 (.add 649 650)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_652 (env : ℕ → ℝ) :
    Annotated.value graph env 652 = Annotated.value graph env 517 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 652 (.mul 517 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_653 (env : ℕ → ℝ) :
    Annotated.value graph env 653 = Annotated.value graph env 651 + Annotated.value graph env 652 := by
  simpa [Instr.value] using Annotated.value_at graph env 653 (.add 651 652)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_654 (env : ℕ → ℝ) :
    Annotated.value graph env 654 = Annotated.value graph env 515 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 654 (.mul 515 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_655 (env : ℕ → ℝ) :
    Annotated.value graph env 655 = Annotated.value graph env 649 + Annotated.value graph env 654 := by
  simpa [Instr.value] using Annotated.value_at graph env 655 (.add 649 654)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_656 (env : ℕ → ℝ) :
    Annotated.value graph env 656 = Annotated.value graph env 519 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 656 (.mul 519 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_657 (env : ℕ → ℝ) :
    Annotated.value graph env 657 = Annotated.value graph env 655 + Annotated.value graph env 656 := by
  simpa [Instr.value] using Annotated.value_at graph env 657 (.add 655 656)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_658 (env : ℕ → ℝ) :
    Annotated.value graph env 658 = Annotated.value graph env 397 * Annotated.value graph env 653 := by
  simpa [Instr.value] using Annotated.value_at graph env 658 (.mul 397 653)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_659 (env : ℕ → ℝ) :
    Annotated.value graph env 659 = Annotated.value graph env 53 * Annotated.value graph env 658 := by
  simpa [Instr.value] using Annotated.value_at graph env 659 (.mul 53 658)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_660 (env : ℕ → ℝ) :
    Annotated.value graph env 660 = Annotated.value graph env 56 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 660 (.mul 56 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_661 (env : ℕ → ℝ) :
    Annotated.value graph env 661 = -Annotated.value graph env 660 := by
  simpa [Instr.value] using Annotated.value_at graph env 661 (.neg 660)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_662 (env : ℕ → ℝ) :
    Annotated.value graph env 662 = Annotated.value graph env 659 + Annotated.value graph env 661 := by
  simpa [Instr.value] using Annotated.value_at graph env 662 (.add 659 661)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_663 (env : ℕ → ℝ) :
    Annotated.value graph env 663 = Annotated.value graph env 53 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 663 (.mul 53 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_664 (env : ℕ → ℝ) :
    Annotated.value graph env 664 = Annotated.value graph env 56 * Annotated.value graph env 658 := by
  simpa [Instr.value] using Annotated.value_at graph env 664 (.mul 56 658)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_665 (env : ℕ → ℝ) :
    Annotated.value graph env 665 = Annotated.value graph env 663 + Annotated.value graph env 664 := by
  simpa [Instr.value] using Annotated.value_at graph env 665 (.add 663 664)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_666 (env : ℕ → ℝ) :
    Annotated.value graph env 666 = Annotated.value graph env 614 + Annotated.value graph env 662 := by
  simpa [Instr.value] using Annotated.value_at graph env 666 (.add 614 662)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_667 (env : ℕ → ℝ) :
    Annotated.value graph env 667 = Annotated.value graph env 615 + Annotated.value graph env 665 := by
  simpa [Instr.value] using Annotated.value_at graph env 667 (.add 615 665)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_668 (env : ℕ → ℝ) :
    Annotated.value graph env 668 = Annotated.value graph env 337 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 668 (.mul 337 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_669 (env : ℕ → ℝ) :
    Annotated.value graph env 669 = Annotated.value graph env 668 * Annotated.value graph env 657 := by
  simpa [Instr.value] using Annotated.value_at graph env 669 (.mul 668 657)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_670 (env : ℕ → ℝ) :
    Annotated.value graph env 670 = Annotated.value graph env 53 * Annotated.value graph env 669 := by
  simpa [Instr.value] using Annotated.value_at graph env 670 (.mul 53 669)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_671 (env : ℕ → ℝ) :
    Annotated.value graph env 671 = Annotated.value graph env 670 + Annotated.value graph env 661 := by
  simpa [Instr.value] using Annotated.value_at graph env 671 (.add 670 661)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_672 (env : ℕ → ℝ) :
    Annotated.value graph env 672 = Annotated.value graph env 56 * Annotated.value graph env 669 := by
  simpa [Instr.value] using Annotated.value_at graph env 672 (.mul 56 669)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_673 (env : ℕ → ℝ) :
    Annotated.value graph env 673 = Annotated.value graph env 663 + Annotated.value graph env 672 := by
  simpa [Instr.value] using Annotated.value_at graph env 673 (.add 663 672)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_674 (env : ℕ → ℝ) :
    Annotated.value graph env 674 = Annotated.value graph env 622 + Annotated.value graph env 671 := by
  simpa [Instr.value] using Annotated.value_at graph env 674 (.add 622 671)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_675 (env : ℕ → ℝ) :
    Annotated.value graph env 675 = Annotated.value graph env 623 + Annotated.value graph env 673 := by
  simpa [Instr.value] using Annotated.value_at graph env 675 (.add 623 673)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_676 (env : ℕ → ℝ) :
    Annotated.value graph env 676 = Annotated.value graph env 408 * Annotated.value graph env 653 := by
  simpa [Instr.value] using Annotated.value_at graph env 676 (.mul 408 653)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_677 (env : ℕ → ℝ) :
    Annotated.value graph env 677 = Annotated.value graph env 53 * Annotated.value graph env 676 := by
  simpa [Instr.value] using Annotated.value_at graph env 677 (.mul 53 676)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_678 (env : ℕ → ℝ) :
    Annotated.value graph env 678 = Annotated.value graph env 677 + Annotated.value graph env 661 := by
  simpa [Instr.value] using Annotated.value_at graph env 678 (.add 677 661)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_679 (env : ℕ → ℝ) :
    Annotated.value graph env 679 = Annotated.value graph env 56 * Annotated.value graph env 676 := by
  simpa [Instr.value] using Annotated.value_at graph env 679 (.mul 56 676)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_680 (env : ℕ → ℝ) :
    Annotated.value graph env 680 = Annotated.value graph env 663 + Annotated.value graph env 679 := by
  simpa [Instr.value] using Annotated.value_at graph env 680 (.add 663 679)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_681 (env : ℕ → ℝ) :
    Annotated.value graph env 681 = Annotated.value graph env 629 + Annotated.value graph env 678 := by
  simpa [Instr.value] using Annotated.value_at graph env 681 (.add 629 678)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_682 (env : ℕ → ℝ) :
    Annotated.value graph env 682 = Annotated.value graph env 630 + Annotated.value graph env 680 := by
  simpa [Instr.value] using Annotated.value_at graph env 682 (.add 630 680)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_683 (env : ℕ → ℝ) :
    Annotated.value graph env 683 = (14 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 683 (.integer 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_684 (env : ℕ → ℝ) :
    Annotated.value graph env 684 = Annotated.value graph env 328 * Annotated.value graph env 683 := by
  simpa [Instr.value] using Annotated.value_at graph env 684 (.mul 328 683)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_685 (env : ℕ → ℝ) :
    Annotated.value graph env 685 = Annotated.value graph env 684 * Annotated.value graph env 657 := by
  simpa [Instr.value] using Annotated.value_at graph env 685 (.mul 684 657)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_686 (env : ℕ → ℝ) :
    Annotated.value graph env 686 = Annotated.value graph env 53 * Annotated.value graph env 685 := by
  simpa [Instr.value] using Annotated.value_at graph env 686 (.mul 53 685)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_687 (env : ℕ → ℝ) :
    Annotated.value graph env 687 = Annotated.value graph env 686 + Annotated.value graph env 661 := by
  simpa [Instr.value] using Annotated.value_at graph env 687 (.add 686 661)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_688 (env : ℕ → ℝ) :
    Annotated.value graph env 688 = Annotated.value graph env 56 * Annotated.value graph env 685 := by
  simpa [Instr.value] using Annotated.value_at graph env 688 (.mul 56 685)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_689 (env : ℕ → ℝ) :
    Annotated.value graph env 689 = Annotated.value graph env 663 + Annotated.value graph env 688 := by
  simpa [Instr.value] using Annotated.value_at graph env 689 (.add 663 688)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_690 (env : ℕ → ℝ) :
    Annotated.value graph env 690 = Annotated.value graph env 638 + Annotated.value graph env 687 := by
  simpa [Instr.value] using Annotated.value_at graph env 690 (.add 638 687)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_691 (env : ℕ → ℝ) :
    Annotated.value graph env 691 = Annotated.value graph env 639 + Annotated.value graph env 689 := by
  simpa [Instr.value] using Annotated.value_at graph env 691 (.add 639 689)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_692 (env : ℕ → ℝ) :
    Annotated.value graph env 692 = Annotated.value graph env 2 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 692 (.mul 2 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_693 (env : ℕ → ℝ) :
    Annotated.value graph env 693 = Annotated.value graph env 274 + Annotated.value graph env 692 := by
  simpa [Instr.value] using Annotated.value_at graph env 693 (.add 274 692)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_694 (env : ℕ → ℝ) :
    Annotated.value graph env 694 = Annotated.value graph env 521 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 694 (.mul 521 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_695 (env : ℕ → ℝ) :
    Annotated.value graph env 695 = Annotated.value graph env 693 + Annotated.value graph env 694 := by
  simpa [Instr.value] using Annotated.value_at graph env 695 (.add 693 694)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_696 (env : ℕ → ℝ) :
    Annotated.value graph env 696 = Annotated.value graph env 695 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 696 (.add 695 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_697 (env : ℕ → ℝ) :
    Annotated.value graph env 697 = Annotated.value graph env 328 * Annotated.value graph env 696 := by
  simpa [Instr.value] using Annotated.value_at graph env 697 (.mul 328 696)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_698 (env : ℕ → ℝ) :
    Annotated.value graph env 698 = Annotated.value graph env 46 * Annotated.value graph env 697 := by
  simpa [Instr.value] using Annotated.value_at graph env 698 (.mul 46 697)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_699 (env : ℕ → ℝ) :
    Annotated.value graph env 699 = Annotated.value graph env 49 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 699 (.mul 49 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_700 (env : ℕ → ℝ) :
    Annotated.value graph env 700 = -Annotated.value graph env 699 := by
  simpa [Instr.value] using Annotated.value_at graph env 700 (.neg 699)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_701 (env : ℕ → ℝ) :
    Annotated.value graph env 701 = Annotated.value graph env 698 + Annotated.value graph env 700 := by
  simpa [Instr.value] using Annotated.value_at graph env 701 (.add 698 700)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_702 (env : ℕ → ℝ) :
    Annotated.value graph env 702 = Annotated.value graph env 46 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 702 (.mul 46 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_703 (env : ℕ → ℝ) :
    Annotated.value graph env 703 = Annotated.value graph env 49 * Annotated.value graph env 697 := by
  simpa [Instr.value] using Annotated.value_at graph env 703 (.mul 49 697)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_704 (env : ℕ → ℝ) :
    Annotated.value graph env 704 = Annotated.value graph env 702 + Annotated.value graph env 703 := by
  simpa [Instr.value] using Annotated.value_at graph env 704 (.add 702 703)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_705 (env : ℕ → ℝ) :
    Annotated.value graph env 705 = Annotated.value graph env 646 + Annotated.value graph env 701 := by
  simpa [Instr.value] using Annotated.value_at graph env 705 (.add 646 701)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_706 (env : ℕ → ℝ) :
    Annotated.value graph env 706 = Annotated.value graph env 647 + Annotated.value graph env 704 := by
  simpa [Instr.value] using Annotated.value_at graph env 706 (.add 647 704)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_707 (env : ℕ → ℝ) :
    Annotated.value graph env 707 = Annotated.value graph env 275 + Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 707 (.add 275 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_708 (env : ℕ → ℝ) :
    Annotated.value graph env 708 = Annotated.value graph env 514 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 708 (.mul 514 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_709 (env : ℕ → ℝ) :
    Annotated.value graph env 709 = Annotated.value graph env 707 + Annotated.value graph env 708 := by
  simpa [Instr.value] using Annotated.value_at graph env 709 (.add 707 708)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_710 (env : ℕ → ℝ) :
    Annotated.value graph env 710 = Annotated.value graph env 517 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 710 (.mul 517 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_711 (env : ℕ → ℝ) :
    Annotated.value graph env 711 = Annotated.value graph env 709 + Annotated.value graph env 710 := by
  simpa [Instr.value] using Annotated.value_at graph env 711 (.add 709 710)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_712 (env : ℕ → ℝ) :
    Annotated.value graph env 712 = Annotated.value graph env 524 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 712 (.mul 524 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_713 (env : ℕ → ℝ) :
    Annotated.value graph env 713 = Annotated.value graph env 711 + Annotated.value graph env 712 := by
  simpa [Instr.value] using Annotated.value_at graph env 713 (.add 711 712)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_714 (env : ℕ → ℝ) :
    Annotated.value graph env 714 = Annotated.value graph env 515 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 714 (.mul 515 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_715 (env : ℕ → ℝ) :
    Annotated.value graph env 715 = Annotated.value graph env 707 + Annotated.value graph env 714 := by
  simpa [Instr.value] using Annotated.value_at graph env 715 (.add 707 714)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_716 (env : ℕ → ℝ) :
    Annotated.value graph env 716 = Annotated.value graph env 519 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 716 (.mul 519 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_717 (env : ℕ → ℝ) :
    Annotated.value graph env 717 = Annotated.value graph env 715 + Annotated.value graph env 716 := by
  simpa [Instr.value] using Annotated.value_at graph env 717 (.add 715 716)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_718 (env : ℕ → ℝ) :
    Annotated.value graph env 718 = Annotated.value graph env 527 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 718 (.mul 527 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_719 (env : ℕ → ℝ) :
    Annotated.value graph env 719 = Annotated.value graph env 717 + Annotated.value graph env 718 := by
  simpa [Instr.value] using Annotated.value_at graph env 719 (.add 717 718)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_720 (env : ℕ → ℝ) :
    Annotated.value graph env 720 = Annotated.value graph env 415 * Annotated.value graph env 713 := by
  simpa [Instr.value] using Annotated.value_at graph env 720 (.mul 415 713)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_721 (env : ℕ → ℝ) :
    Annotated.value graph env 721 = Annotated.value graph env 81 * Annotated.value graph env 720 := by
  simpa [Instr.value] using Annotated.value_at graph env 721 (.mul 81 720)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_722 (env : ℕ → ℝ) :
    Annotated.value graph env 722 = Annotated.value graph env 84 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 722 (.mul 84 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_723 (env : ℕ → ℝ) :
    Annotated.value graph env 723 = -Annotated.value graph env 722 := by
  simpa [Instr.value] using Annotated.value_at graph env 723 (.neg 722)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_724 (env : ℕ → ℝ) :
    Annotated.value graph env 724 = Annotated.value graph env 721 + Annotated.value graph env 723 := by
  simpa [Instr.value] using Annotated.value_at graph env 724 (.add 721 723)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_725 (env : ℕ → ℝ) :
    Annotated.value graph env 725 = Annotated.value graph env 81 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 725 (.mul 81 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_726 (env : ℕ → ℝ) :
    Annotated.value graph env 726 = Annotated.value graph env 84 * Annotated.value graph env 720 := by
  simpa [Instr.value] using Annotated.value_at graph env 726 (.mul 84 720)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_727 (env : ℕ → ℝ) :
    Annotated.value graph env 727 = Annotated.value graph env 725 + Annotated.value graph env 726 := by
  simpa [Instr.value] using Annotated.value_at graph env 727 (.add 725 726)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_728 (env : ℕ → ℝ) :
    Annotated.value graph env 728 = Annotated.value graph env 666 + Annotated.value graph env 724 := by
  simpa [Instr.value] using Annotated.value_at graph env 728 (.add 666 724)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_729 (env : ℕ → ℝ) :
    Annotated.value graph env 729 = Annotated.value graph env 667 + Annotated.value graph env 727 := by
  simpa [Instr.value] using Annotated.value_at graph env 729 (.add 667 727)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_730 (env : ℕ → ℝ) :
    Annotated.value graph env 730 = Annotated.value graph env 338 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 730 (.mul 338 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_731 (env : ℕ → ℝ) :
    Annotated.value graph env 731 = Annotated.value graph env 730 * Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 731 (.mul 730 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_732 (env : ℕ → ℝ) :
    Annotated.value graph env 732 = Annotated.value graph env 81 * Annotated.value graph env 731 := by
  simpa [Instr.value] using Annotated.value_at graph env 732 (.mul 81 731)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_733 (env : ℕ → ℝ) :
    Annotated.value graph env 733 = Annotated.value graph env 732 + Annotated.value graph env 723 := by
  simpa [Instr.value] using Annotated.value_at graph env 733 (.add 732 723)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_734 (env : ℕ → ℝ) :
    Annotated.value graph env 734 = Annotated.value graph env 84 * Annotated.value graph env 731 := by
  simpa [Instr.value] using Annotated.value_at graph env 734 (.mul 84 731)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_735 (env : ℕ → ℝ) :
    Annotated.value graph env 735 = Annotated.value graph env 725 + Annotated.value graph env 734 := by
  simpa [Instr.value] using Annotated.value_at graph env 735 (.add 725 734)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_736 (env : ℕ → ℝ) :
    Annotated.value graph env 736 = Annotated.value graph env 674 + Annotated.value graph env 733 := by
  simpa [Instr.value] using Annotated.value_at graph env 736 (.add 674 733)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_737 (env : ℕ → ℝ) :
    Annotated.value graph env 737 = Annotated.value graph env 675 + Annotated.value graph env 735 := by
  simpa [Instr.value] using Annotated.value_at graph env 737 (.add 675 735)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_738 (env : ℕ → ℝ) :
    Annotated.value graph env 738 = Annotated.value graph env 426 * Annotated.value graph env 713 := by
  simpa [Instr.value] using Annotated.value_at graph env 738 (.mul 426 713)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_739 (env : ℕ → ℝ) :
    Annotated.value graph env 739 = Annotated.value graph env 81 * Annotated.value graph env 738 := by
  simpa [Instr.value] using Annotated.value_at graph env 739 (.mul 81 738)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_740 (env : ℕ → ℝ) :
    Annotated.value graph env 740 = Annotated.value graph env 739 + Annotated.value graph env 723 := by
  simpa [Instr.value] using Annotated.value_at graph env 740 (.add 739 723)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_741 (env : ℕ → ℝ) :
    Annotated.value graph env 741 = Annotated.value graph env 84 * Annotated.value graph env 738 := by
  simpa [Instr.value] using Annotated.value_at graph env 741 (.mul 84 738)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_742 (env : ℕ → ℝ) :
    Annotated.value graph env 742 = Annotated.value graph env 725 + Annotated.value graph env 741 := by
  simpa [Instr.value] using Annotated.value_at graph env 742 (.add 725 741)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_743 (env : ℕ → ℝ) :
    Annotated.value graph env 743 = Annotated.value graph env 681 + Annotated.value graph env 740 := by
  simpa [Instr.value] using Annotated.value_at graph env 743 (.add 681 740)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_744 (env : ℕ → ℝ) :
    Annotated.value graph env 744 = Annotated.value graph env 682 + Annotated.value graph env 742 := by
  simpa [Instr.value] using Annotated.value_at graph env 744 (.add 682 742)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_745 (env : ℕ → ℝ) :
    Annotated.value graph env 745 = (18 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 745 (.integer 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_746 (env : ℕ → ℝ) :
    Annotated.value graph env 746 = Annotated.value graph env 329 * Annotated.value graph env 745 := by
  simpa [Instr.value] using Annotated.value_at graph env 746 (.mul 329 745)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_747 (env : ℕ → ℝ) :
    Annotated.value graph env 747 = Annotated.value graph env 746 * Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 747 (.mul 746 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_748 (env : ℕ → ℝ) :
    Annotated.value graph env 748 = Annotated.value graph env 81 * Annotated.value graph env 747 := by
  simpa [Instr.value] using Annotated.value_at graph env 748 (.mul 81 747)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_749 (env : ℕ → ℝ) :
    Annotated.value graph env 749 = Annotated.value graph env 748 + Annotated.value graph env 723 := by
  simpa [Instr.value] using Annotated.value_at graph env 749 (.add 748 723)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_750 (env : ℕ → ℝ) :
    Annotated.value graph env 750 = Annotated.value graph env 84 * Annotated.value graph env 747 := by
  simpa [Instr.value] using Annotated.value_at graph env 750 (.mul 84 747)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_751 (env : ℕ → ℝ) :
    Annotated.value graph env 751 = Annotated.value graph env 725 + Annotated.value graph env 750 := by
  simpa [Instr.value] using Annotated.value_at graph env 751 (.add 725 750)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_752 (env : ℕ → ℝ) :
    Annotated.value graph env 752 = Annotated.value graph env 690 + Annotated.value graph env 749 := by
  simpa [Instr.value] using Annotated.value_at graph env 752 (.add 690 749)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_753 (env : ℕ → ℝ) :
    Annotated.value graph env 753 = Annotated.value graph env 691 + Annotated.value graph env 751 := by
  simpa [Instr.value] using Annotated.value_at graph env 753 (.add 691 751)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_754 (env : ℕ → ℝ) :
    Annotated.value graph env 754 = (12 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 754 (.integer 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_755 (env : ℕ → ℝ) :
    Annotated.value graph env 755 = Annotated.value graph env 2 * Annotated.value graph env 754 := by
  simpa [Instr.value] using Annotated.value_at graph env 755 (.mul 2 754)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_756 (env : ℕ → ℝ) :
    Annotated.value graph env 756 = Annotated.value graph env 631 + Annotated.value graph env 755 := by
  simpa [Instr.value] using Annotated.value_at graph env 756 (.add 631 755)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_757 (env : ℕ → ℝ) :
    Annotated.value graph env 757 = (8 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 757 (.integer 8)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_758 (env : ℕ → ℝ) :
    Annotated.value graph env 758 = Annotated.value graph env 521 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 758 (.mul 521 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_759 (env : ℕ → ℝ) :
    Annotated.value graph env 759 = Annotated.value graph env 756 + Annotated.value graph env 758 := by
  simpa [Instr.value] using Annotated.value_at graph env 759 (.add 756 758)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_760 (env : ℕ → ℝ) :
    Annotated.value graph env 760 = Annotated.value graph env 530 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 760 (.mul 530 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_761 (env : ℕ → ℝ) :
    Annotated.value graph env 761 = Annotated.value graph env 759 + Annotated.value graph env 760 := by
  simpa [Instr.value] using Annotated.value_at graph env 761 (.add 759 760)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_762 (env : ℕ → ℝ) :
    Annotated.value graph env 762 = Annotated.value graph env 761 + Annotated.value graph env 692 := by
  simpa [Instr.value] using Annotated.value_at graph env 762 (.add 761 692)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_763 (env : ℕ → ℝ) :
    Annotated.value graph env 763 = Annotated.value graph env 762 + Annotated.value graph env 694 := by
  simpa [Instr.value] using Annotated.value_at graph env 763 (.add 762 694)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_764 (env : ℕ → ℝ) :
    Annotated.value graph env 764 = Annotated.value graph env 763 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 764 (.add 763 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_765 (env : ℕ → ℝ) :
    Annotated.value graph env 765 = Annotated.value graph env 329 * Annotated.value graph env 764 := by
  simpa [Instr.value] using Annotated.value_at graph env 765 (.mul 329 764)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_766 (env : ℕ → ℝ) :
    Annotated.value graph env 766 = Annotated.value graph env 74 * Annotated.value graph env 765 := by
  simpa [Instr.value] using Annotated.value_at graph env 766 (.mul 74 765)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_767 (env : ℕ → ℝ) :
    Annotated.value graph env 767 = Annotated.value graph env 77 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 767 (.mul 77 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_768 (env : ℕ → ℝ) :
    Annotated.value graph env 768 = -Annotated.value graph env 767 := by
  simpa [Instr.value] using Annotated.value_at graph env 768 (.neg 767)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_769 (env : ℕ → ℝ) :
    Annotated.value graph env 769 = Annotated.value graph env 766 + Annotated.value graph env 768 := by
  simpa [Instr.value] using Annotated.value_at graph env 769 (.add 766 768)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_770 (env : ℕ → ℝ) :
    Annotated.value graph env 770 = Annotated.value graph env 74 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 770 (.mul 74 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_771 (env : ℕ → ℝ) :
    Annotated.value graph env 771 = Annotated.value graph env 77 * Annotated.value graph env 765 := by
  simpa [Instr.value] using Annotated.value_at graph env 771 (.mul 77 765)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_772 (env : ℕ → ℝ) :
    Annotated.value graph env 772 = Annotated.value graph env 770 + Annotated.value graph env 771 := by
  simpa [Instr.value] using Annotated.value_at graph env 772 (.add 770 771)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_773 (env : ℕ → ℝ) :
    Annotated.value graph env 773 = Annotated.value graph env 705 + Annotated.value graph env 769 := by
  simpa [Instr.value] using Annotated.value_at graph env 773 (.add 705 769)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_774 (env : ℕ → ℝ) :
    Annotated.value graph env 774 = Annotated.value graph env 706 + Annotated.value graph env 772 := by
  simpa [Instr.value] using Annotated.value_at graph env 774 (.add 706 772)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_775 (env : ℕ → ℝ) :
    Annotated.value graph env 775 = (5 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 775 (.integer 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_776 (env : ℕ → ℝ) :
    Annotated.value graph env 776 = Annotated.value graph env 4 * Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 776 (.mul 4 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_777 (env : ℕ → ℝ) :
    Annotated.value graph env 777 = Annotated.value graph env 776 + Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 777 (.add 776 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_778 (env : ℕ → ℝ) :
    Annotated.value graph env 778 = Annotated.value graph env 514 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 778 (.mul 514 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_779 (env : ℕ → ℝ) :
    Annotated.value graph env 779 = Annotated.value graph env 777 + Annotated.value graph env 778 := by
  simpa [Instr.value] using Annotated.value_at graph env 779 (.add 777 778)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_780 (env : ℕ → ℝ) :
    Annotated.value graph env 780 = Annotated.value graph env 517 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 780 (.mul 517 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_781 (env : ℕ → ℝ) :
    Annotated.value graph env 781 = Annotated.value graph env 779 + Annotated.value graph env 780 := by
  simpa [Instr.value] using Annotated.value_at graph env 781 (.add 779 780)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_782 (env : ℕ → ℝ) :
    Annotated.value graph env 782 = Annotated.value graph env 524 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 782 (.mul 524 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_783 (env : ℕ → ℝ) :
    Annotated.value graph env 783 = Annotated.value graph env 781 + Annotated.value graph env 782 := by
  simpa [Instr.value] using Annotated.value_at graph env 783 (.add 781 782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_784 (env : ℕ → ℝ) :
    Annotated.value graph env 784 = Annotated.value graph env 533 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 784 (.mul 533 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_785 (env : ℕ → ℝ) :
    Annotated.value graph env 785 = Annotated.value graph env 783 + Annotated.value graph env 784 := by
  simpa [Instr.value] using Annotated.value_at graph env 785 (.add 783 784)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_786 (env : ℕ → ℝ) :
    Annotated.value graph env 786 = Annotated.value graph env 515 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 786 (.mul 515 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_787 (env : ℕ → ℝ) :
    Annotated.value graph env 787 = Annotated.value graph env 777 + Annotated.value graph env 786 := by
  simpa [Instr.value] using Annotated.value_at graph env 787 (.add 777 786)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_788 (env : ℕ → ℝ) :
    Annotated.value graph env 788 = Annotated.value graph env 519 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 788 (.mul 519 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_789 (env : ℕ → ℝ) :
    Annotated.value graph env 789 = Annotated.value graph env 787 + Annotated.value graph env 788 := by
  simpa [Instr.value] using Annotated.value_at graph env 789 (.add 787 788)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_790 (env : ℕ → ℝ) :
    Annotated.value graph env 790 = Annotated.value graph env 527 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 790 (.mul 527 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_791 (env : ℕ → ℝ) :
    Annotated.value graph env 791 = Annotated.value graph env 789 + Annotated.value graph env 790 := by
  simpa [Instr.value] using Annotated.value_at graph env 791 (.add 789 790)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_792 (env : ℕ → ℝ) :
    Annotated.value graph env 792 = Annotated.value graph env 536 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 792 (.mul 536 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_793 (env : ℕ → ℝ) :
    Annotated.value graph env 793 = Annotated.value graph env 791 + Annotated.value graph env 792 := by
  simpa [Instr.value] using Annotated.value_at graph env 793 (.add 791 792)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_794 (env : ℕ → ℝ) :
    Annotated.value graph env 794 = Annotated.value graph env 433 * Annotated.value graph env 785 := by
  simpa [Instr.value] using Annotated.value_at graph env 794 (.mul 433 785)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_795 (env : ℕ → ℝ) :
    Annotated.value graph env 795 = Annotated.value graph env 116 * Annotated.value graph env 794 := by
  simpa [Instr.value] using Annotated.value_at graph env 795 (.mul 116 794)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_796 (env : ℕ → ℝ) :
    Annotated.value graph env 796 = Annotated.value graph env 119 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 796 (.mul 119 5)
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
    Annotated.value graph env 799 = Annotated.value graph env 116 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 799 (.mul 116 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_800 (env : ℕ → ℝ) :
    Annotated.value graph env 800 = Annotated.value graph env 119 * Annotated.value graph env 794 := by
  simpa [Instr.value] using Annotated.value_at graph env 800 (.mul 119 794)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_801 (env : ℕ → ℝ) :
    Annotated.value graph env 801 = Annotated.value graph env 799 + Annotated.value graph env 800 := by
  simpa [Instr.value] using Annotated.value_at graph env 801 (.add 799 800)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_802 (env : ℕ → ℝ) :
    Annotated.value graph env 802 = Annotated.value graph env 728 + Annotated.value graph env 798 := by
  simpa [Instr.value] using Annotated.value_at graph env 802 (.add 728 798)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_803 (env : ℕ → ℝ) :
    Annotated.value graph env 803 = Annotated.value graph env 729 + Annotated.value graph env 801 := by
  simpa [Instr.value] using Annotated.value_at graph env 803 (.add 729 801)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_804 (env : ℕ → ℝ) :
    Annotated.value graph env 804 = Annotated.value graph env 339 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 804 (.mul 339 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_805 (env : ℕ → ℝ) :
    Annotated.value graph env 805 = Annotated.value graph env 804 * Annotated.value graph env 793 := by
  simpa [Instr.value] using Annotated.value_at graph env 805 (.mul 804 793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_806 (env : ℕ → ℝ) :
    Annotated.value graph env 806 = Annotated.value graph env 116 * Annotated.value graph env 805 := by
  simpa [Instr.value] using Annotated.value_at graph env 806 (.mul 116 805)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_807 (env : ℕ → ℝ) :
    Annotated.value graph env 807 = Annotated.value graph env 806 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 807 (.add 806 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_808 (env : ℕ → ℝ) :
    Annotated.value graph env 808 = Annotated.value graph env 119 * Annotated.value graph env 805 := by
  simpa [Instr.value] using Annotated.value_at graph env 808 (.mul 119 805)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_809 (env : ℕ → ℝ) :
    Annotated.value graph env 809 = Annotated.value graph env 799 + Annotated.value graph env 808 := by
  simpa [Instr.value] using Annotated.value_at graph env 809 (.add 799 808)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_810 (env : ℕ → ℝ) :
    Annotated.value graph env 810 = Annotated.value graph env 736 + Annotated.value graph env 807 := by
  simpa [Instr.value] using Annotated.value_at graph env 810 (.add 736 807)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_811 (env : ℕ → ℝ) :
    Annotated.value graph env 811 = Annotated.value graph env 737 + Annotated.value graph env 809 := by
  simpa [Instr.value] using Annotated.value_at graph env 811 (.add 737 809)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_812 (env : ℕ → ℝ) :
    Annotated.value graph env 812 = Annotated.value graph env 444 * Annotated.value graph env 785 := by
  simpa [Instr.value] using Annotated.value_at graph env 812 (.mul 444 785)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_813 (env : ℕ → ℝ) :
    Annotated.value graph env 813 = Annotated.value graph env 116 * Annotated.value graph env 812 := by
  simpa [Instr.value] using Annotated.value_at graph env 813 (.mul 116 812)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_814 (env : ℕ → ℝ) :
    Annotated.value graph env 814 = Annotated.value graph env 813 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 814 (.add 813 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_815 (env : ℕ → ℝ) :
    Annotated.value graph env 815 = Annotated.value graph env 119 * Annotated.value graph env 812 := by
  simpa [Instr.value] using Annotated.value_at graph env 815 (.mul 119 812)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_816 (env : ℕ → ℝ) :
    Annotated.value graph env 816 = Annotated.value graph env 799 + Annotated.value graph env 815 := by
  simpa [Instr.value] using Annotated.value_at graph env 816 (.add 799 815)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_817 (env : ℕ → ℝ) :
    Annotated.value graph env 817 = Annotated.value graph env 743 + Annotated.value graph env 814 := by
  simpa [Instr.value] using Annotated.value_at graph env 817 (.add 743 814)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_818 (env : ℕ → ℝ) :
    Annotated.value graph env 818 = Annotated.value graph env 744 + Annotated.value graph env 816 := by
  simpa [Instr.value] using Annotated.value_at graph env 818 (.add 744 816)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_819 (env : ℕ → ℝ) :
    Annotated.value graph env 819 = (22 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 819 (.integer 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_820 (env : ℕ → ℝ) :
    Annotated.value graph env 820 = Annotated.value graph env 330 * Annotated.value graph env 819 := by
  simpa [Instr.value] using Annotated.value_at graph env 820 (.mul 330 819)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_821 (env : ℕ → ℝ) :
    Annotated.value graph env 821 = Annotated.value graph env 820 * Annotated.value graph env 793 := by
  simpa [Instr.value] using Annotated.value_at graph env 821 (.mul 820 793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_822 (env : ℕ → ℝ) :
    Annotated.value graph env 822 = Annotated.value graph env 116 * Annotated.value graph env 821 := by
  simpa [Instr.value] using Annotated.value_at graph env 822 (.mul 116 821)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_823 (env : ℕ → ℝ) :
    Annotated.value graph env 823 = Annotated.value graph env 822 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 823 (.add 822 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_824 (env : ℕ → ℝ) :
    Annotated.value graph env 824 = Annotated.value graph env 119 * Annotated.value graph env 821 := by
  simpa [Instr.value] using Annotated.value_at graph env 824 (.mul 119 821)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_825 (env : ℕ → ℝ) :
    Annotated.value graph env 825 = Annotated.value graph env 799 + Annotated.value graph env 824 := by
  simpa [Instr.value] using Annotated.value_at graph env 825 (.add 799 824)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_826 (env : ℕ → ℝ) :
    Annotated.value graph env 826 = Annotated.value graph env 752 + Annotated.value graph env 823 := by
  simpa [Instr.value] using Annotated.value_at graph env 826 (.add 752 823)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_827 (env : ℕ → ℝ) :
    Annotated.value graph env 827 = Annotated.value graph env 753 + Annotated.value graph env 825 := by
  simpa [Instr.value] using Annotated.value_at graph env 827 (.add 753 825)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_828 (env : ℕ → ℝ) :
    Annotated.value graph env 828 = (20 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 828 (.integer 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_829 (env : ℕ → ℝ) :
    Annotated.value graph env 829 = Annotated.value graph env 2 * Annotated.value graph env 828 := by
  simpa [Instr.value] using Annotated.value_at graph env 829 (.mul 2 828)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_830 (env : ℕ → ℝ) :
    Annotated.value graph env 830 = Annotated.value graph env 828 + Annotated.value graph env 829 := by
  simpa [Instr.value] using Annotated.value_at graph env 830 (.add 828 829)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_831 (env : ℕ → ℝ) :
    Annotated.value graph env 831 = (15 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 831 (.integer 15)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_832 (env : ℕ → ℝ) :
    Annotated.value graph env 832 = Annotated.value graph env 521 * Annotated.value graph env 831 := by
  simpa [Instr.value] using Annotated.value_at graph env 832 (.mul 521 831)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_833 (env : ℕ → ℝ) :
    Annotated.value graph env 833 = Annotated.value graph env 830 + Annotated.value graph env 832 := by
  simpa [Instr.value] using Annotated.value_at graph env 833 (.add 830 832)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_834 (env : ℕ → ℝ) :
    Annotated.value graph env 834 = Annotated.value graph env 530 * Annotated.value graph env 631 := by
  simpa [Instr.value] using Annotated.value_at graph env 834 (.mul 530 631)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_835 (env : ℕ → ℝ) :
    Annotated.value graph env 835 = Annotated.value graph env 833 + Annotated.value graph env 834 := by
  simpa [Instr.value] using Annotated.value_at graph env 835 (.add 833 834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_836 (env : ℕ → ℝ) :
    Annotated.value graph env 836 = Annotated.value graph env 539 * Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 836 (.mul 539 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_837 (env : ℕ → ℝ) :
    Annotated.value graph env 837 = Annotated.value graph env 835 + Annotated.value graph env 836 := by
  simpa [Instr.value] using Annotated.value_at graph env 837 (.add 835 836)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_838 (env : ℕ → ℝ) :
    Annotated.value graph env 838 = Annotated.value graph env 837 + Annotated.value graph env 755 := by
  simpa [Instr.value] using Annotated.value_at graph env 838 (.add 837 755)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_839 (env : ℕ → ℝ) :
    Annotated.value graph env 839 = Annotated.value graph env 838 + Annotated.value graph env 758 := by
  simpa [Instr.value] using Annotated.value_at graph env 839 (.add 838 758)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_840 (env : ℕ → ℝ) :
    Annotated.value graph env 840 = Annotated.value graph env 839 + Annotated.value graph env 760 := by
  simpa [Instr.value] using Annotated.value_at graph env 840 (.add 839 760)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_841 (env : ℕ → ℝ) :
    Annotated.value graph env 841 = Annotated.value graph env 840 + Annotated.value graph env 692 := by
  simpa [Instr.value] using Annotated.value_at graph env 841 (.add 840 692)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_842 (env : ℕ → ℝ) :
    Annotated.value graph env 842 = Annotated.value graph env 841 + Annotated.value graph env 694 := by
  simpa [Instr.value] using Annotated.value_at graph env 842 (.add 841 694)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_843 (env : ℕ → ℝ) :
    Annotated.value graph env 843 = Annotated.value graph env 842 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 843 (.add 842 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_844 (env : ℕ → ℝ) :
    Annotated.value graph env 844 = Annotated.value graph env 330 * Annotated.value graph env 843 := by
  simpa [Instr.value] using Annotated.value_at graph env 844 (.mul 330 843)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_845 (env : ℕ → ℝ) :
    Annotated.value graph env 845 = Annotated.value graph env 109 * Annotated.value graph env 844 := by
  simpa [Instr.value] using Annotated.value_at graph env 845 (.mul 109 844)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_846 (env : ℕ → ℝ) :
    Annotated.value graph env 846 = Annotated.value graph env 112 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 846 (.mul 112 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_847 (env : ℕ → ℝ) :
    Annotated.value graph env 847 = -Annotated.value graph env 846 := by
  simpa [Instr.value] using Annotated.value_at graph env 847 (.neg 846)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_848 (env : ℕ → ℝ) :
    Annotated.value graph env 848 = Annotated.value graph env 845 + Annotated.value graph env 847 := by
  simpa [Instr.value] using Annotated.value_at graph env 848 (.add 845 847)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_849 (env : ℕ → ℝ) :
    Annotated.value graph env 849 = Annotated.value graph env 109 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 849 (.mul 109 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_850 (env : ℕ → ℝ) :
    Annotated.value graph env 850 = Annotated.value graph env 112 * Annotated.value graph env 844 := by
  simpa [Instr.value] using Annotated.value_at graph env 850 (.mul 112 844)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_851 (env : ℕ → ℝ) :
    Annotated.value graph env 851 = Annotated.value graph env 849 + Annotated.value graph env 850 := by
  simpa [Instr.value] using Annotated.value_at graph env 851 (.add 849 850)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_852 (env : ℕ → ℝ) :
    Annotated.value graph env 852 = Annotated.value graph env 773 + Annotated.value graph env 848 := by
  simpa [Instr.value] using Annotated.value_at graph env 852 (.add 773 848)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_853 (env : ℕ → ℝ) :
    Annotated.value graph env 853 = Annotated.value graph env 774 + Annotated.value graph env 851 := by
  simpa [Instr.value] using Annotated.value_at graph env 853 (.add 774 851)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_854 (env : ℕ → ℝ) :
    Annotated.value graph env 854 = Annotated.value graph env 4 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 854 (.mul 4 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_855 (env : ℕ → ℝ) :
    Annotated.value graph env 855 = Annotated.value graph env 854 + Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 855 (.add 854 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_856 (env : ℕ → ℝ) :
    Annotated.value graph env 856 = Annotated.value graph env 514 * Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 856 (.mul 514 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_857 (env : ℕ → ℝ) :
    Annotated.value graph env 857 = Annotated.value graph env 855 + Annotated.value graph env 856 := by
  simpa [Instr.value] using Annotated.value_at graph env 857 (.add 855 856)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_858 (env : ℕ → ℝ) :
    Annotated.value graph env 858 = Annotated.value graph env 517 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 858 (.mul 517 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_859 (env : ℕ → ℝ) :
    Annotated.value graph env 859 = Annotated.value graph env 857 + Annotated.value graph env 858 := by
  simpa [Instr.value] using Annotated.value_at graph env 859 (.add 857 858)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_860 (env : ℕ → ℝ) :
    Annotated.value graph env 860 = Annotated.value graph env 524 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 860 (.mul 524 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_861 (env : ℕ → ℝ) :
    Annotated.value graph env 861 = Annotated.value graph env 859 + Annotated.value graph env 860 := by
  simpa [Instr.value] using Annotated.value_at graph env 861 (.add 859 860)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_862 (env : ℕ → ℝ) :
    Annotated.value graph env 862 = Annotated.value graph env 533 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 862 (.mul 533 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_863 (env : ℕ → ℝ) :
    Annotated.value graph env 863 = Annotated.value graph env 861 + Annotated.value graph env 862 := by
  simpa [Instr.value] using Annotated.value_at graph env 863 (.add 861 862)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_864 (env : ℕ → ℝ) :
    Annotated.value graph env 864 = Annotated.value graph env 542 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 864 (.mul 542 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_865 (env : ℕ → ℝ) :
    Annotated.value graph env 865 = Annotated.value graph env 863 + Annotated.value graph env 864 := by
  simpa [Instr.value] using Annotated.value_at graph env 865 (.add 863 864)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_866 (env : ℕ → ℝ) :
    Annotated.value graph env 866 = Annotated.value graph env 515 * Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 866 (.mul 515 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_867 (env : ℕ → ℝ) :
    Annotated.value graph env 867 = Annotated.value graph env 855 + Annotated.value graph env 866 := by
  simpa [Instr.value] using Annotated.value_at graph env 867 (.add 855 866)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_868 (env : ℕ → ℝ) :
    Annotated.value graph env 868 = Annotated.value graph env 519 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 868 (.mul 519 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_869 (env : ℕ → ℝ) :
    Annotated.value graph env 869 = Annotated.value graph env 867 + Annotated.value graph env 868 := by
  simpa [Instr.value] using Annotated.value_at graph env 869 (.add 867 868)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_870 (env : ℕ → ℝ) :
    Annotated.value graph env 870 = Annotated.value graph env 527 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 870 (.mul 527 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_871 (env : ℕ → ℝ) :
    Annotated.value graph env 871 = Annotated.value graph env 869 + Annotated.value graph env 870 := by
  simpa [Instr.value] using Annotated.value_at graph env 871 (.add 869 870)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_872 (env : ℕ → ℝ) :
    Annotated.value graph env 872 = Annotated.value graph env 536 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 872 (.mul 536 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_873 (env : ℕ → ℝ) :
    Annotated.value graph env 873 = Annotated.value graph env 871 + Annotated.value graph env 872 := by
  simpa [Instr.value] using Annotated.value_at graph env 873 (.add 871 872)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_874 (env : ℕ → ℝ) :
    Annotated.value graph env 874 = Annotated.value graph env 545 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 874 (.mul 545 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_875 (env : ℕ → ℝ) :
    Annotated.value graph env 875 = Annotated.value graph env 873 + Annotated.value graph env 874 := by
  simpa [Instr.value] using Annotated.value_at graph env 875 (.add 873 874)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_876 (env : ℕ → ℝ) :
    Annotated.value graph env 876 = Annotated.value graph env 451 * Annotated.value graph env 865 := by
  simpa [Instr.value] using Annotated.value_at graph env 876 (.mul 451 865)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_877 (env : ℕ → ℝ) :
    Annotated.value graph env 877 = Annotated.value graph env 158 * Annotated.value graph env 876 := by
  simpa [Instr.value] using Annotated.value_at graph env 877 (.mul 158 876)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_878 (env : ℕ → ℝ) :
    Annotated.value graph env 878 = Annotated.value graph env 161 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 878 (.mul 161 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_879 (env : ℕ → ℝ) :
    Annotated.value graph env 879 = -Annotated.value graph env 878 := by
  simpa [Instr.value] using Annotated.value_at graph env 879 (.neg 878)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_880 (env : ℕ → ℝ) :
    Annotated.value graph env 880 = Annotated.value graph env 877 + Annotated.value graph env 879 := by
  simpa [Instr.value] using Annotated.value_at graph env 880 (.add 877 879)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_881 (env : ℕ → ℝ) :
    Annotated.value graph env 881 = Annotated.value graph env 158 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 881 (.mul 158 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_882 (env : ℕ → ℝ) :
    Annotated.value graph env 882 = Annotated.value graph env 161 * Annotated.value graph env 876 := by
  simpa [Instr.value] using Annotated.value_at graph env 882 (.mul 161 876)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_883 (env : ℕ → ℝ) :
    Annotated.value graph env 883 = Annotated.value graph env 881 + Annotated.value graph env 882 := by
  simpa [Instr.value] using Annotated.value_at graph env 883 (.add 881 882)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_884 (env : ℕ → ℝ) :
    Annotated.value graph env 884 = Annotated.value graph env 802 + Annotated.value graph env 880 := by
  simpa [Instr.value] using Annotated.value_at graph env 884 (.add 802 880)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_885 (env : ℕ → ℝ) :
    Annotated.value graph env 885 = Annotated.value graph env 803 + Annotated.value graph env 883 := by
  simpa [Instr.value] using Annotated.value_at graph env 885 (.add 803 883)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_886 (env : ℕ → ℝ) :
    Annotated.value graph env 886 = Annotated.value graph env 340 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 886 (.mul 340 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_887 (env : ℕ → ℝ) :
    Annotated.value graph env 887 = Annotated.value graph env 886 * Annotated.value graph env 875 := by
  simpa [Instr.value] using Annotated.value_at graph env 887 (.mul 886 875)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_888 (env : ℕ → ℝ) :
    Annotated.value graph env 888 = Annotated.value graph env 158 * Annotated.value graph env 887 := by
  simpa [Instr.value] using Annotated.value_at graph env 888 (.mul 158 887)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_889 (env : ℕ → ℝ) :
    Annotated.value graph env 889 = Annotated.value graph env 888 + Annotated.value graph env 879 := by
  simpa [Instr.value] using Annotated.value_at graph env 889 (.add 888 879)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_890 (env : ℕ → ℝ) :
    Annotated.value graph env 890 = Annotated.value graph env 161 * Annotated.value graph env 887 := by
  simpa [Instr.value] using Annotated.value_at graph env 890 (.mul 161 887)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_891 (env : ℕ → ℝ) :
    Annotated.value graph env 891 = Annotated.value graph env 881 + Annotated.value graph env 890 := by
  simpa [Instr.value] using Annotated.value_at graph env 891 (.add 881 890)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_892 (env : ℕ → ℝ) :
    Annotated.value graph env 892 = Annotated.value graph env 810 + Annotated.value graph env 889 := by
  simpa [Instr.value] using Annotated.value_at graph env 892 (.add 810 889)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_893 (env : ℕ → ℝ) :
    Annotated.value graph env 893 = Annotated.value graph env 811 + Annotated.value graph env 891 := by
  simpa [Instr.value] using Annotated.value_at graph env 893 (.add 811 891)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_894 (env : ℕ → ℝ) :
    Annotated.value graph env 894 = Annotated.value graph env 462 * Annotated.value graph env 865 := by
  simpa [Instr.value] using Annotated.value_at graph env 894 (.mul 462 865)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_895 (env : ℕ → ℝ) :
    Annotated.value graph env 895 = Annotated.value graph env 158 * Annotated.value graph env 894 := by
  simpa [Instr.value] using Annotated.value_at graph env 895 (.mul 158 894)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_896 (env : ℕ → ℝ) :
    Annotated.value graph env 896 = Annotated.value graph env 895 + Annotated.value graph env 879 := by
  simpa [Instr.value] using Annotated.value_at graph env 896 (.add 895 879)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_897 (env : ℕ → ℝ) :
    Annotated.value graph env 897 = Annotated.value graph env 161 * Annotated.value graph env 894 := by
  simpa [Instr.value] using Annotated.value_at graph env 897 (.mul 161 894)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_898 (env : ℕ → ℝ) :
    Annotated.value graph env 898 = Annotated.value graph env 881 + Annotated.value graph env 897 := by
  simpa [Instr.value] using Annotated.value_at graph env 898 (.add 881 897)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_899 (env : ℕ → ℝ) :
    Annotated.value graph env 899 = Annotated.value graph env 817 + Annotated.value graph env 896 := by
  simpa [Instr.value] using Annotated.value_at graph env 899 (.add 817 896)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_900 (env : ℕ → ℝ) :
    Annotated.value graph env 900 = Annotated.value graph env 818 + Annotated.value graph env 898 := by
  simpa [Instr.value] using Annotated.value_at graph env 900 (.add 818 898)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_901 (env : ℕ → ℝ) :
    Annotated.value graph env 901 = (26 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 901 (.integer 26)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_902 (env : ℕ → ℝ) :
    Annotated.value graph env 902 = Annotated.value graph env 331 * Annotated.value graph env 901 := by
  simpa [Instr.value] using Annotated.value_at graph env 902 (.mul 331 901)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_903 (env : ℕ → ℝ) :
    Annotated.value graph env 903 = Annotated.value graph env 902 * Annotated.value graph env 875 := by
  simpa [Instr.value] using Annotated.value_at graph env 903 (.mul 902 875)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_904 (env : ℕ → ℝ) :
    Annotated.value graph env 904 = Annotated.value graph env 158 * Annotated.value graph env 903 := by
  simpa [Instr.value] using Annotated.value_at graph env 904 (.mul 158 903)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_905 (env : ℕ → ℝ) :
    Annotated.value graph env 905 = Annotated.value graph env 904 + Annotated.value graph env 879 := by
  simpa [Instr.value] using Annotated.value_at graph env 905 (.add 904 879)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_906 (env : ℕ → ℝ) :
    Annotated.value graph env 906 = Annotated.value graph env 161 * Annotated.value graph env 903 := by
  simpa [Instr.value] using Annotated.value_at graph env 906 (.mul 161 903)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_907 (env : ℕ → ℝ) :
    Annotated.value graph env 907 = Annotated.value graph env 881 + Annotated.value graph env 906 := by
  simpa [Instr.value] using Annotated.value_at graph env 907 (.add 881 906)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_908 (env : ℕ → ℝ) :
    Annotated.value graph env 908 = Annotated.value graph env 826 + Annotated.value graph env 905 := by
  simpa [Instr.value] using Annotated.value_at graph env 908 (.add 826 905)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_909 (env : ℕ → ℝ) :
    Annotated.value graph env 909 = Annotated.value graph env 827 + Annotated.value graph env 907 := by
  simpa [Instr.value] using Annotated.value_at graph env 909 (.add 827 907)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_910 (env : ℕ → ℝ) :
    Annotated.value graph env 910 = (35 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 910 (.integer 35)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_911 (env : ℕ → ℝ) :
    Annotated.value graph env 911 = (30 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 911 (.integer 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_912 (env : ℕ → ℝ) :
    Annotated.value graph env 912 = Annotated.value graph env 2 * Annotated.value graph env 911 := by
  simpa [Instr.value] using Annotated.value_at graph env 912 (.mul 2 911)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_913 (env : ℕ → ℝ) :
    Annotated.value graph env 913 = Annotated.value graph env 910 + Annotated.value graph env 912 := by
  simpa [Instr.value] using Annotated.value_at graph env 913 (.add 910 912)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_914 (env : ℕ → ℝ) :
    Annotated.value graph env 914 = (24 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 914 (.integer 24)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_915 (env : ℕ → ℝ) :
    Annotated.value graph env 915 = Annotated.value graph env 521 * Annotated.value graph env 914 := by
  simpa [Instr.value] using Annotated.value_at graph env 915 (.mul 521 914)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_916 (env : ℕ → ℝ) :
    Annotated.value graph env 916 = Annotated.value graph env 913 + Annotated.value graph env 915 := by
  simpa [Instr.value] using Annotated.value_at graph env 916 (.add 913 915)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_917 (env : ℕ → ℝ) :
    Annotated.value graph env 917 = Annotated.value graph env 530 * Annotated.value graph env 745 := by
  simpa [Instr.value] using Annotated.value_at graph env 917 (.mul 530 745)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_918 (env : ℕ → ℝ) :
    Annotated.value graph env 918 = Annotated.value graph env 916 + Annotated.value graph env 917 := by
  simpa [Instr.value] using Annotated.value_at graph env 918 (.add 916 917)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_919 (env : ℕ → ℝ) :
    Annotated.value graph env 919 = Annotated.value graph env 539 * Annotated.value graph env 754 := by
  simpa [Instr.value] using Annotated.value_at graph env 919 (.mul 539 754)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_920 (env : ℕ → ℝ) :
    Annotated.value graph env 920 = Annotated.value graph env 918 + Annotated.value graph env 919 := by
  simpa [Instr.value] using Annotated.value_at graph env 920 (.add 918 919)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_921 (env : ℕ → ℝ) :
    Annotated.value graph env 921 = Annotated.value graph env 548 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 921 (.mul 548 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_922 (env : ℕ → ℝ) :
    Annotated.value graph env 922 = Annotated.value graph env 920 + Annotated.value graph env 921 := by
  simpa [Instr.value] using Annotated.value_at graph env 922 (.add 920 921)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_923 (env : ℕ → ℝ) :
    Annotated.value graph env 923 = Annotated.value graph env 922 + Annotated.value graph env 829 := by
  simpa [Instr.value] using Annotated.value_at graph env 923 (.add 922 829)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_924 (env : ℕ → ℝ) :
    Annotated.value graph env 924 = Annotated.value graph env 923 + Annotated.value graph env 832 := by
  simpa [Instr.value] using Annotated.value_at graph env 924 (.add 923 832)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_925 (env : ℕ → ℝ) :
    Annotated.value graph env 925 = Annotated.value graph env 924 + Annotated.value graph env 834 := by
  simpa [Instr.value] using Annotated.value_at graph env 925 (.add 924 834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_926 (env : ℕ → ℝ) :
    Annotated.value graph env 926 = Annotated.value graph env 925 + Annotated.value graph env 836 := by
  simpa [Instr.value] using Annotated.value_at graph env 926 (.add 925 836)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_927 (env : ℕ → ℝ) :
    Annotated.value graph env 927 = Annotated.value graph env 926 + Annotated.value graph env 755 := by
  simpa [Instr.value] using Annotated.value_at graph env 927 (.add 926 755)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_928 (env : ℕ → ℝ) :
    Annotated.value graph env 928 = Annotated.value graph env 927 + Annotated.value graph env 758 := by
  simpa [Instr.value] using Annotated.value_at graph env 928 (.add 927 758)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_929 (env : ℕ → ℝ) :
    Annotated.value graph env 929 = Annotated.value graph env 928 + Annotated.value graph env 760 := by
  simpa [Instr.value] using Annotated.value_at graph env 929 (.add 928 760)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_930 (env : ℕ → ℝ) :
    Annotated.value graph env 930 = Annotated.value graph env 929 + Annotated.value graph env 692 := by
  simpa [Instr.value] using Annotated.value_at graph env 930 (.add 929 692)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_931 (env : ℕ → ℝ) :
    Annotated.value graph env 931 = Annotated.value graph env 930 + Annotated.value graph env 694 := by
  simpa [Instr.value] using Annotated.value_at graph env 931 (.add 930 694)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_932 (env : ℕ → ℝ) :
    Annotated.value graph env 932 = Annotated.value graph env 931 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 932 (.add 931 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_933 (env : ℕ → ℝ) :
    Annotated.value graph env 933 = Annotated.value graph env 331 * Annotated.value graph env 932 := by
  simpa [Instr.value] using Annotated.value_at graph env 933 (.mul 331 932)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_934 (env : ℕ → ℝ) :
    Annotated.value graph env 934 = Annotated.value graph env 151 * Annotated.value graph env 933 := by
  simpa [Instr.value] using Annotated.value_at graph env 934 (.mul 151 933)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_935 (env : ℕ → ℝ) :
    Annotated.value graph env 935 = Annotated.value graph env 154 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 935 (.mul 154 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_936 (env : ℕ → ℝ) :
    Annotated.value graph env 936 = -Annotated.value graph env 935 := by
  simpa [Instr.value] using Annotated.value_at graph env 936 (.neg 935)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_937 (env : ℕ → ℝ) :
    Annotated.value graph env 937 = Annotated.value graph env 934 + Annotated.value graph env 936 := by
  simpa [Instr.value] using Annotated.value_at graph env 937 (.add 934 936)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_938 (env : ℕ → ℝ) :
    Annotated.value graph env 938 = Annotated.value graph env 151 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 938 (.mul 151 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_939 (env : ℕ → ℝ) :
    Annotated.value graph env 939 = Annotated.value graph env 154 * Annotated.value graph env 933 := by
  simpa [Instr.value] using Annotated.value_at graph env 939 (.mul 154 933)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_940 (env : ℕ → ℝ) :
    Annotated.value graph env 940 = Annotated.value graph env 938 + Annotated.value graph env 939 := by
  simpa [Instr.value] using Annotated.value_at graph env 940 (.add 938 939)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_941 (env : ℕ → ℝ) :
    Annotated.value graph env 941 = Annotated.value graph env 852 + Annotated.value graph env 937 := by
  simpa [Instr.value] using Annotated.value_at graph env 941 (.add 852 937)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_942 (env : ℕ → ℝ) :
    Annotated.value graph env 942 = Annotated.value graph env 853 + Annotated.value graph env 940 := by
  simpa [Instr.value] using Annotated.value_at graph env 942 (.add 853 940)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_943 (env : ℕ → ℝ) :
    Annotated.value graph env 943 = (7 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 943 (.integer 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_944 (env : ℕ → ℝ) :
    Annotated.value graph env 944 = Annotated.value graph env 4 * Annotated.value graph env 943 := by
  simpa [Instr.value] using Annotated.value_at graph env 944 (.mul 4 943)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_945 (env : ℕ → ℝ) :
    Annotated.value graph env 945 = Annotated.value graph env 944 + Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 945 (.add 944 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_946 (env : ℕ → ℝ) :
    Annotated.value graph env 946 = Annotated.value graph env 514 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 946 (.mul 514 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_947 (env : ℕ → ℝ) :
    Annotated.value graph env 947 = Annotated.value graph env 945 + Annotated.value graph env 946 := by
  simpa [Instr.value] using Annotated.value_at graph env 947 (.add 945 946)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_948 (env : ℕ → ℝ) :
    Annotated.value graph env 948 = Annotated.value graph env 517 * Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 948 (.mul 517 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_949 (env : ℕ → ℝ) :
    Annotated.value graph env 949 = Annotated.value graph env 947 + Annotated.value graph env 948 := by
  simpa [Instr.value] using Annotated.value_at graph env 949 (.add 947 948)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_950 (env : ℕ → ℝ) :
    Annotated.value graph env 950 = Annotated.value graph env 524 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 950 (.mul 524 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_951 (env : ℕ → ℝ) :
    Annotated.value graph env 951 = Annotated.value graph env 949 + Annotated.value graph env 950 := by
  simpa [Instr.value] using Annotated.value_at graph env 951 (.add 949 950)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_952 (env : ℕ → ℝ) :
    Annotated.value graph env 952 = Annotated.value graph env 533 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 952 (.mul 533 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_953 (env : ℕ → ℝ) :
    Annotated.value graph env 953 = Annotated.value graph env 951 + Annotated.value graph env 952 := by
  simpa [Instr.value] using Annotated.value_at graph env 953 (.add 951 952)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_954 (env : ℕ → ℝ) :
    Annotated.value graph env 954 = Annotated.value graph env 542 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 954 (.mul 542 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_955 (env : ℕ → ℝ) :
    Annotated.value graph env 955 = Annotated.value graph env 953 + Annotated.value graph env 954 := by
  simpa [Instr.value] using Annotated.value_at graph env 955 (.add 953 954)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_956 (env : ℕ → ℝ) :
    Annotated.value graph env 956 = Annotated.value graph env 551 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 956 (.mul 551 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_957 (env : ℕ → ℝ) :
    Annotated.value graph env 957 = Annotated.value graph env 955 + Annotated.value graph env 956 := by
  simpa [Instr.value] using Annotated.value_at graph env 957 (.add 955 956)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_958 (env : ℕ → ℝ) :
    Annotated.value graph env 958 = Annotated.value graph env 515 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 958 (.mul 515 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_959 (env : ℕ → ℝ) :
    Annotated.value graph env 959 = Annotated.value graph env 945 + Annotated.value graph env 958 := by
  simpa [Instr.value] using Annotated.value_at graph env 959 (.add 945 958)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_960 (env : ℕ → ℝ) :
    Annotated.value graph env 960 = Annotated.value graph env 519 * Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 960 (.mul 519 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_961 (env : ℕ → ℝ) :
    Annotated.value graph env 961 = Annotated.value graph env 959 + Annotated.value graph env 960 := by
  simpa [Instr.value] using Annotated.value_at graph env 961 (.add 959 960)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_962 (env : ℕ → ℝ) :
    Annotated.value graph env 962 = Annotated.value graph env 527 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 962 (.mul 527 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_963 (env : ℕ → ℝ) :
    Annotated.value graph env 963 = Annotated.value graph env 961 + Annotated.value graph env 962 := by
  simpa [Instr.value] using Annotated.value_at graph env 963 (.add 961 962)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_964 (env : ℕ → ℝ) :
    Annotated.value graph env 964 = Annotated.value graph env 536 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 964 (.mul 536 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_965 (env : ℕ → ℝ) :
    Annotated.value graph env 965 = Annotated.value graph env 963 + Annotated.value graph env 964 := by
  simpa [Instr.value] using Annotated.value_at graph env 965 (.add 963 964)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_966 (env : ℕ → ℝ) :
    Annotated.value graph env 966 = Annotated.value graph env 545 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 966 (.mul 545 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_967 (env : ℕ → ℝ) :
    Annotated.value graph env 967 = Annotated.value graph env 965 + Annotated.value graph env 966 := by
  simpa [Instr.value] using Annotated.value_at graph env 967 (.add 965 966)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_968 (env : ℕ → ℝ) :
    Annotated.value graph env 968 = Annotated.value graph env 554 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 968 (.mul 554 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_969 (env : ℕ → ℝ) :
    Annotated.value graph env 969 = Annotated.value graph env 967 + Annotated.value graph env 968 := by
  simpa [Instr.value] using Annotated.value_at graph env 969 (.add 967 968)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_970 (env : ℕ → ℝ) :
    Annotated.value graph env 970 = Annotated.value graph env 469 * Annotated.value graph env 957 := by
  simpa [Instr.value] using Annotated.value_at graph env 970 (.mul 469 957)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_971 (env : ℕ → ℝ) :
    Annotated.value graph env 971 = Annotated.value graph env 207 * Annotated.value graph env 970 := by
  simpa [Instr.value] using Annotated.value_at graph env 971 (.mul 207 970)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_972 (env : ℕ → ℝ) :
    Annotated.value graph env 972 = Annotated.value graph env 210 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 972 (.mul 210 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_973 (env : ℕ → ℝ) :
    Annotated.value graph env 973 = -Annotated.value graph env 972 := by
  simpa [Instr.value] using Annotated.value_at graph env 973 (.neg 972)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_974 (env : ℕ → ℝ) :
    Annotated.value graph env 974 = Annotated.value graph env 971 + Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 974 (.add 971 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_975 (env : ℕ → ℝ) :
    Annotated.value graph env 975 = Annotated.value graph env 207 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 975 (.mul 207 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_976 (env : ℕ → ℝ) :
    Annotated.value graph env 976 = Annotated.value graph env 210 * Annotated.value graph env 970 := by
  simpa [Instr.value] using Annotated.value_at graph env 976 (.mul 210 970)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_977 (env : ℕ → ℝ) :
    Annotated.value graph env 977 = Annotated.value graph env 975 + Annotated.value graph env 976 := by
  simpa [Instr.value] using Annotated.value_at graph env 977 (.add 975 976)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_978 (env : ℕ → ℝ) :
    Annotated.value graph env 978 = Annotated.value graph env 884 + Annotated.value graph env 974 := by
  simpa [Instr.value] using Annotated.value_at graph env 978 (.add 884 974)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_979 (env : ℕ → ℝ) :
    Annotated.value graph env 979 = Annotated.value graph env 885 + Annotated.value graph env 977 := by
  simpa [Instr.value] using Annotated.value_at graph env 979 (.add 885 977)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_980 (env : ℕ → ℝ) :
    Annotated.value graph env 980 = Annotated.value graph env 341 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 980 (.mul 341 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_981 (env : ℕ → ℝ) :
    Annotated.value graph env 981 = Annotated.value graph env 980 * Annotated.value graph env 969 := by
  simpa [Instr.value] using Annotated.value_at graph env 981 (.mul 980 969)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_982 (env : ℕ → ℝ) :
    Annotated.value graph env 982 = Annotated.value graph env 207 * Annotated.value graph env 981 := by
  simpa [Instr.value] using Annotated.value_at graph env 982 (.mul 207 981)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_983 (env : ℕ → ℝ) :
    Annotated.value graph env 983 = Annotated.value graph env 982 + Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 983 (.add 982 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_984 (env : ℕ → ℝ) :
    Annotated.value graph env 984 = Annotated.value graph env 210 * Annotated.value graph env 981 := by
  simpa [Instr.value] using Annotated.value_at graph env 984 (.mul 210 981)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_985 (env : ℕ → ℝ) :
    Annotated.value graph env 985 = Annotated.value graph env 975 + Annotated.value graph env 984 := by
  simpa [Instr.value] using Annotated.value_at graph env 985 (.add 975 984)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_986 (env : ℕ → ℝ) :
    Annotated.value graph env 986 = Annotated.value graph env 892 + Annotated.value graph env 983 := by
  simpa [Instr.value] using Annotated.value_at graph env 986 (.add 892 983)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_987 (env : ℕ → ℝ) :
    Annotated.value graph env 987 = Annotated.value graph env 893 + Annotated.value graph env 985 := by
  simpa [Instr.value] using Annotated.value_at graph env 987 (.add 893 985)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_988 (env : ℕ → ℝ) :
    Annotated.value graph env 988 = Annotated.value graph env 480 * Annotated.value graph env 957 := by
  simpa [Instr.value] using Annotated.value_at graph env 988 (.mul 480 957)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_989 (env : ℕ → ℝ) :
    Annotated.value graph env 989 = Annotated.value graph env 207 * Annotated.value graph env 988 := by
  simpa [Instr.value] using Annotated.value_at graph env 989 (.mul 207 988)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_990 (env : ℕ → ℝ) :
    Annotated.value graph env 990 = Annotated.value graph env 989 + Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 990 (.add 989 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_991 (env : ℕ → ℝ) :
    Annotated.value graph env 991 = Annotated.value graph env 210 * Annotated.value graph env 988 := by
  simpa [Instr.value] using Annotated.value_at graph env 991 (.mul 210 988)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_992 (env : ℕ → ℝ) :
    Annotated.value graph env 992 = Annotated.value graph env 975 + Annotated.value graph env 991 := by
  simpa [Instr.value] using Annotated.value_at graph env 992 (.add 975 991)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_993 (env : ℕ → ℝ) :
    Annotated.value graph env 993 = Annotated.value graph env 899 + Annotated.value graph env 990 := by
  simpa [Instr.value] using Annotated.value_at graph env 993 (.add 899 990)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_994 (env : ℕ → ℝ) :
    Annotated.value graph env 994 = Annotated.value graph env 900 + Annotated.value graph env 992 := by
  simpa [Instr.value] using Annotated.value_at graph env 994 (.add 900 992)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_995 (env : ℕ → ℝ) :
    Annotated.value graph env 995 = Annotated.value graph env 332 * Annotated.value graph env 911 := by
  simpa [Instr.value] using Annotated.value_at graph env 995 (.mul 332 911)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_996 (env : ℕ → ℝ) :
    Annotated.value graph env 996 = Annotated.value graph env 995 * Annotated.value graph env 969 := by
  simpa [Instr.value] using Annotated.value_at graph env 996 (.mul 995 969)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_997 (env : ℕ → ℝ) :
    Annotated.value graph env 997 = Annotated.value graph env 207 * Annotated.value graph env 996 := by
  simpa [Instr.value] using Annotated.value_at graph env 997 (.mul 207 996)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_998 (env : ℕ → ℝ) :
    Annotated.value graph env 998 = Annotated.value graph env 997 + Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 998 (.add 997 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_999 (env : ℕ → ℝ) :
    Annotated.value graph env 999 = Annotated.value graph env 210 * Annotated.value graph env 996 := by
  simpa [Instr.value] using Annotated.value_at graph env 999 (.mul 210 996)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1000 (env : ℕ → ℝ) :
    Annotated.value graph env 1000 = Annotated.value graph env 975 + Annotated.value graph env 999 := by
  simpa [Instr.value] using Annotated.value_at graph env 1000 (.add 975 999)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1001 (env : ℕ → ℝ) :
    Annotated.value graph env 1001 = Annotated.value graph env 908 + Annotated.value graph env 998 := by
  simpa [Instr.value] using Annotated.value_at graph env 1001 (.add 908 998)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1002 (env : ℕ → ℝ) :
    Annotated.value graph env 1002 = Annotated.value graph env 909 + Annotated.value graph env 1000 := by
  simpa [Instr.value] using Annotated.value_at graph env 1002 (.add 909 1000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1003 (env : ℕ → ℝ) :
    Annotated.value graph env 1003 = (56 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1003 (.integer 56)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1004 (env : ℕ → ℝ) :
    Annotated.value graph env 1004 = (42 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1004 (.integer 42)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1005 (env : ℕ → ℝ) :
    Annotated.value graph env 1005 = Annotated.value graph env 2 * Annotated.value graph env 1004 := by
  simpa [Instr.value] using Annotated.value_at graph env 1005 (.mul 2 1004)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1006 (env : ℕ → ℝ) :
    Annotated.value graph env 1006 = Annotated.value graph env 1003 + Annotated.value graph env 1005 := by
  simpa [Instr.value] using Annotated.value_at graph env 1006 (.add 1003 1005)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1007 (env : ℕ → ℝ) :
    Annotated.value graph env 1007 = Annotated.value graph env 521 * Annotated.value graph env 910 := by
  simpa [Instr.value] using Annotated.value_at graph env 1007 (.mul 521 910)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1008 (env : ℕ → ℝ) :
    Annotated.value graph env 1008 = Annotated.value graph env 1006 + Annotated.value graph env 1007 := by
  simpa [Instr.value] using Annotated.value_at graph env 1008 (.add 1006 1007)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1009 (env : ℕ → ℝ) :
    Annotated.value graph env 1009 = (28 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1009 (.integer 28)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1010 (env : ℕ → ℝ) :
    Annotated.value graph env 1010 = Annotated.value graph env 530 * Annotated.value graph env 1009 := by
  simpa [Instr.value] using Annotated.value_at graph env 1010 (.mul 530 1009)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1011 (env : ℕ → ℝ) :
    Annotated.value graph env 1011 = Annotated.value graph env 1008 + Annotated.value graph env 1010 := by
  simpa [Instr.value] using Annotated.value_at graph env 1011 (.add 1008 1010)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1012 (env : ℕ → ℝ) :
    Annotated.value graph env 1012 = (21 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1012 (.integer 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1013 (env : ℕ → ℝ) :
    Annotated.value graph env 1013 = Annotated.value graph env 539 * Annotated.value graph env 1012 := by
  simpa [Instr.value] using Annotated.value_at graph env 1013 (.mul 539 1012)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1014 (env : ℕ → ℝ) :
    Annotated.value graph env 1014 = Annotated.value graph env 1011 + Annotated.value graph env 1013 := by
  simpa [Instr.value] using Annotated.value_at graph env 1014 (.add 1011 1013)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1015 (env : ℕ → ℝ) :
    Annotated.value graph env 1015 = Annotated.value graph env 548 * Annotated.value graph env 683 := by
  simpa [Instr.value] using Annotated.value_at graph env 1015 (.mul 548 683)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1016 (env : ℕ → ℝ) :
    Annotated.value graph env 1016 = Annotated.value graph env 1014 + Annotated.value graph env 1015 := by
  simpa [Instr.value] using Annotated.value_at graph env 1016 (.add 1014 1015)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1017 (env : ℕ → ℝ) :
    Annotated.value graph env 1017 = Annotated.value graph env 557 * Annotated.value graph env 943 := by
  simpa [Instr.value] using Annotated.value_at graph env 1017 (.mul 557 943)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1018 (env : ℕ → ℝ) :
    Annotated.value graph env 1018 = Annotated.value graph env 1016 + Annotated.value graph env 1017 := by
  simpa [Instr.value] using Annotated.value_at graph env 1018 (.add 1016 1017)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1019 (env : ℕ → ℝ) :
    Annotated.value graph env 1019 = Annotated.value graph env 1018 + Annotated.value graph env 912 := by
  simpa [Instr.value] using Annotated.value_at graph env 1019 (.add 1018 912)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1020 (env : ℕ → ℝ) :
    Annotated.value graph env 1020 = Annotated.value graph env 1019 + Annotated.value graph env 915 := by
  simpa [Instr.value] using Annotated.value_at graph env 1020 (.add 1019 915)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1021 (env : ℕ → ℝ) :
    Annotated.value graph env 1021 = Annotated.value graph env 1020 + Annotated.value graph env 917 := by
  simpa [Instr.value] using Annotated.value_at graph env 1021 (.add 1020 917)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1022 (env : ℕ → ℝ) :
    Annotated.value graph env 1022 = Annotated.value graph env 1021 + Annotated.value graph env 919 := by
  simpa [Instr.value] using Annotated.value_at graph env 1022 (.add 1021 919)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1023 (env : ℕ → ℝ) :
    Annotated.value graph env 1023 = Annotated.value graph env 1022 + Annotated.value graph env 921 := by
  simpa [Instr.value] using Annotated.value_at graph env 1023 (.add 1022 921)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1024 (env : ℕ → ℝ) :
    Annotated.value graph env 1024 = Annotated.value graph env 1023 + Annotated.value graph env 829 := by
  simpa [Instr.value] using Annotated.value_at graph env 1024 (.add 1023 829)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1025 (env : ℕ → ℝ) :
    Annotated.value graph env 1025 = Annotated.value graph env 1024 + Annotated.value graph env 832 := by
  simpa [Instr.value] using Annotated.value_at graph env 1025 (.add 1024 832)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1026 (env : ℕ → ℝ) :
    Annotated.value graph env 1026 = Annotated.value graph env 1025 + Annotated.value graph env 834 := by
  simpa [Instr.value] using Annotated.value_at graph env 1026 (.add 1025 834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1027 (env : ℕ → ℝ) :
    Annotated.value graph env 1027 = Annotated.value graph env 1026 + Annotated.value graph env 836 := by
  simpa [Instr.value] using Annotated.value_at graph env 1027 (.add 1026 836)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1028 (env : ℕ → ℝ) :
    Annotated.value graph env 1028 = Annotated.value graph env 1027 + Annotated.value graph env 755 := by
  simpa [Instr.value] using Annotated.value_at graph env 1028 (.add 1027 755)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1029 (env : ℕ → ℝ) :
    Annotated.value graph env 1029 = Annotated.value graph env 1028 + Annotated.value graph env 758 := by
  simpa [Instr.value] using Annotated.value_at graph env 1029 (.add 1028 758)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1030 (env : ℕ → ℝ) :
    Annotated.value graph env 1030 = Annotated.value graph env 1029 + Annotated.value graph env 760 := by
  simpa [Instr.value] using Annotated.value_at graph env 1030 (.add 1029 760)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1031 (env : ℕ → ℝ) :
    Annotated.value graph env 1031 = Annotated.value graph env 1030 + Annotated.value graph env 692 := by
  simpa [Instr.value] using Annotated.value_at graph env 1031 (.add 1030 692)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1032 (env : ℕ → ℝ) :
    Annotated.value graph env 1032 = Annotated.value graph env 1031 + Annotated.value graph env 694 := by
  simpa [Instr.value] using Annotated.value_at graph env 1032 (.add 1031 694)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1033 (env : ℕ → ℝ) :
    Annotated.value graph env 1033 = Annotated.value graph env 1032 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 1033 (.add 1032 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1034 (env : ℕ → ℝ) :
    Annotated.value graph env 1034 = Annotated.value graph env 332 * Annotated.value graph env 1033 := by
  simpa [Instr.value] using Annotated.value_at graph env 1034 (.mul 332 1033)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1035 (env : ℕ → ℝ) :
    Annotated.value graph env 1035 = Annotated.value graph env 200 * Annotated.value graph env 1034 := by
  simpa [Instr.value] using Annotated.value_at graph env 1035 (.mul 200 1034)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1036 (env : ℕ → ℝ) :
    Annotated.value graph env 1036 = Annotated.value graph env 203 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1036 (.mul 203 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1037 (env : ℕ → ℝ) :
    Annotated.value graph env 1037 = -Annotated.value graph env 1036 := by
  simpa [Instr.value] using Annotated.value_at graph env 1037 (.neg 1036)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1038 (env : ℕ → ℝ) :
    Annotated.value graph env 1038 = Annotated.value graph env 1035 + Annotated.value graph env 1037 := by
  simpa [Instr.value] using Annotated.value_at graph env 1038 (.add 1035 1037)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1039 (env : ℕ → ℝ) :
    Annotated.value graph env 1039 = Annotated.value graph env 200 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1039 (.mul 200 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1040 (env : ℕ → ℝ) :
    Annotated.value graph env 1040 = Annotated.value graph env 203 * Annotated.value graph env 1034 := by
  simpa [Instr.value] using Annotated.value_at graph env 1040 (.mul 203 1034)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1041 (env : ℕ → ℝ) :
    Annotated.value graph env 1041 = Annotated.value graph env 1039 + Annotated.value graph env 1040 := by
  simpa [Instr.value] using Annotated.value_at graph env 1041 (.add 1039 1040)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1042 (env : ℕ → ℝ) :
    Annotated.value graph env 1042 = Annotated.value graph env 941 + Annotated.value graph env 1038 := by
  simpa [Instr.value] using Annotated.value_at graph env 1042 (.add 941 1038)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1043 (env : ℕ → ℝ) :
    Annotated.value graph env 1043 = Annotated.value graph env 942 + Annotated.value graph env 1041 := by
  simpa [Instr.value] using Annotated.value_at graph env 1043 (.add 942 1041)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1044 (env : ℕ → ℝ) :
    Annotated.value graph env 1044 = Annotated.value graph env 4 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1044 (.mul 4 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1045 (env : ℕ → ℝ) :
    Annotated.value graph env 1045 = Annotated.value graph env 1044 + Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1045 (.add 1044 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1046 (env : ℕ → ℝ) :
    Annotated.value graph env 1046 = Annotated.value graph env 514 * Annotated.value graph env 943 := by
  simpa [Instr.value] using Annotated.value_at graph env 1046 (.mul 514 943)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1047 (env : ℕ → ℝ) :
    Annotated.value graph env 1047 = Annotated.value graph env 1045 + Annotated.value graph env 1046 := by
  simpa [Instr.value] using Annotated.value_at graph env 1047 (.add 1045 1046)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1048 (env : ℕ → ℝ) :
    Annotated.value graph env 1048 = Annotated.value graph env 517 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 1048 (.mul 517 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1049 (env : ℕ → ℝ) :
    Annotated.value graph env 1049 = Annotated.value graph env 1047 + Annotated.value graph env 1048 := by
  simpa [Instr.value] using Annotated.value_at graph env 1049 (.add 1047 1048)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1050 (env : ℕ → ℝ) :
    Annotated.value graph env 1050 = Annotated.value graph env 524 * Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 1050 (.mul 524 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1051 (env : ℕ → ℝ) :
    Annotated.value graph env 1051 = Annotated.value graph env 1049 + Annotated.value graph env 1050 := by
  simpa [Instr.value] using Annotated.value_at graph env 1051 (.add 1049 1050)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1052 (env : ℕ → ℝ) :
    Annotated.value graph env 1052 = Annotated.value graph env 533 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 1052 (.mul 533 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1053 (env : ℕ → ℝ) :
    Annotated.value graph env 1053 = Annotated.value graph env 1051 + Annotated.value graph env 1052 := by
  simpa [Instr.value] using Annotated.value_at graph env 1053 (.add 1051 1052)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1054 (env : ℕ → ℝ) :
    Annotated.value graph env 1054 = Annotated.value graph env 542 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 1054 (.mul 542 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1055 (env : ℕ → ℝ) :
    Annotated.value graph env 1055 = Annotated.value graph env 1053 + Annotated.value graph env 1054 := by
  simpa [Instr.value] using Annotated.value_at graph env 1055 (.add 1053 1054)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1056 (env : ℕ → ℝ) :
    Annotated.value graph env 1056 = Annotated.value graph env 551 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1056 (.mul 551 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1057 (env : ℕ → ℝ) :
    Annotated.value graph env 1057 = Annotated.value graph env 1055 + Annotated.value graph env 1056 := by
  simpa [Instr.value] using Annotated.value_at graph env 1057 (.add 1055 1056)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1058 (env : ℕ → ℝ) :
    Annotated.value graph env 1058 = Annotated.value graph env 560 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1058 (.mul 560 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1059 (env : ℕ → ℝ) :
    Annotated.value graph env 1059 = Annotated.value graph env 1057 + Annotated.value graph env 1058 := by
  simpa [Instr.value] using Annotated.value_at graph env 1059 (.add 1057 1058)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1060 (env : ℕ → ℝ) :
    Annotated.value graph env 1060 = Annotated.value graph env 515 * Annotated.value graph env 943 := by
  simpa [Instr.value] using Annotated.value_at graph env 1060 (.mul 515 943)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1061 (env : ℕ → ℝ) :
    Annotated.value graph env 1061 = Annotated.value graph env 1045 + Annotated.value graph env 1060 := by
  simpa [Instr.value] using Annotated.value_at graph env 1061 (.add 1045 1060)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1062 (env : ℕ → ℝ) :
    Annotated.value graph env 1062 = Annotated.value graph env 519 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 1062 (.mul 519 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1063 (env : ℕ → ℝ) :
    Annotated.value graph env 1063 = Annotated.value graph env 1061 + Annotated.value graph env 1062 := by
  simpa [Instr.value] using Annotated.value_at graph env 1063 (.add 1061 1062)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1064 (env : ℕ → ℝ) :
    Annotated.value graph env 1064 = Annotated.value graph env 527 * Annotated.value graph env 775 := by
  simpa [Instr.value] using Annotated.value_at graph env 1064 (.mul 527 775)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1065 (env : ℕ → ℝ) :
    Annotated.value graph env 1065 = Annotated.value graph env 1063 + Annotated.value graph env 1064 := by
  simpa [Instr.value] using Annotated.value_at graph env 1065 (.add 1063 1064)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1066 (env : ℕ → ℝ) :
    Annotated.value graph env 1066 = Annotated.value graph env 536 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 1066 (.mul 536 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1067 (env : ℕ → ℝ) :
    Annotated.value graph env 1067 = Annotated.value graph env 1065 + Annotated.value graph env 1066 := by
  simpa [Instr.value] using Annotated.value_at graph env 1067 (.add 1065 1066)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1068 (env : ℕ → ℝ) :
    Annotated.value graph env 1068 = Annotated.value graph env 545 * Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 1068 (.mul 545 276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1069 (env : ℕ → ℝ) :
    Annotated.value graph env 1069 = Annotated.value graph env 1067 + Annotated.value graph env 1068 := by
  simpa [Instr.value] using Annotated.value_at graph env 1069 (.add 1067 1068)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1070 (env : ℕ → ℝ) :
    Annotated.value graph env 1070 = Annotated.value graph env 554 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1070 (.mul 554 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1071 (env : ℕ → ℝ) :
    Annotated.value graph env 1071 = Annotated.value graph env 1069 + Annotated.value graph env 1070 := by
  simpa [Instr.value] using Annotated.value_at graph env 1071 (.add 1069 1070)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1072 (env : ℕ → ℝ) :
    Annotated.value graph env 1072 = Annotated.value graph env 563 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1072 (.mul 563 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1073 (env : ℕ → ℝ) :
    Annotated.value graph env 1073 = Annotated.value graph env 1071 + Annotated.value graph env 1072 := by
  simpa [Instr.value] using Annotated.value_at graph env 1073 (.add 1071 1072)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1074 (env : ℕ → ℝ) :
    Annotated.value graph env 1074 = Annotated.value graph env 487 * Annotated.value graph env 1059 := by
  simpa [Instr.value] using Annotated.value_at graph env 1074 (.mul 487 1059)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1075 (env : ℕ → ℝ) :
    Annotated.value graph env 1075 = Annotated.value graph env 263 * Annotated.value graph env 1074 := by
  simpa [Instr.value] using Annotated.value_at graph env 1075 (.mul 263 1074)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1076 (env : ℕ → ℝ) :
    Annotated.value graph env 1076 = Annotated.value graph env 266 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1076 (.mul 266 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1077 (env : ℕ → ℝ) :
    Annotated.value graph env 1077 = -Annotated.value graph env 1076 := by
  simpa [Instr.value] using Annotated.value_at graph env 1077 (.neg 1076)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1078 (env : ℕ → ℝ) :
    Annotated.value graph env 1078 = Annotated.value graph env 1075 + Annotated.value graph env 1077 := by
  simpa [Instr.value] using Annotated.value_at graph env 1078 (.add 1075 1077)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1079 (env : ℕ → ℝ) :
    Annotated.value graph env 1079 = Annotated.value graph env 263 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1079 (.mul 263 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1080 (env : ℕ → ℝ) :
    Annotated.value graph env 1080 = Annotated.value graph env 266 * Annotated.value graph env 1074 := by
  simpa [Instr.value] using Annotated.value_at graph env 1080 (.mul 266 1074)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1081 (env : ℕ → ℝ) :
    Annotated.value graph env 1081 = Annotated.value graph env 1079 + Annotated.value graph env 1080 := by
  simpa [Instr.value] using Annotated.value_at graph env 1081 (.add 1079 1080)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1082 (env : ℕ → ℝ) :
    Annotated.value graph env 1082 = Annotated.value graph env 978 + Annotated.value graph env 1078 := by
  simpa [Instr.value] using Annotated.value_at graph env 1082 (.add 978 1078)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1083 (env : ℕ → ℝ) :
    Annotated.value graph env 1083 = Annotated.value graph env 979 + Annotated.value graph env 1081 := by
  simpa [Instr.value] using Annotated.value_at graph env 1083 (.add 979 1081)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1084 (env : ℕ → ℝ) :
    Annotated.value graph env 1084 = Annotated.value graph env 342 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1084 (.mul 342 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1085 (env : ℕ → ℝ) :
    Annotated.value graph env 1085 = Annotated.value graph env 1084 * Annotated.value graph env 1073 := by
  simpa [Instr.value] using Annotated.value_at graph env 1085 (.mul 1084 1073)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1086 (env : ℕ → ℝ) :
    Annotated.value graph env 1086 = Annotated.value graph env 263 * Annotated.value graph env 1085 := by
  simpa [Instr.value] using Annotated.value_at graph env 1086 (.mul 263 1085)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1087 (env : ℕ → ℝ) :
    Annotated.value graph env 1087 = Annotated.value graph env 1086 + Annotated.value graph env 1077 := by
  simpa [Instr.value] using Annotated.value_at graph env 1087 (.add 1086 1077)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1088 (env : ℕ → ℝ) :
    Annotated.value graph env 1088 = Annotated.value graph env 266 * Annotated.value graph env 1085 := by
  simpa [Instr.value] using Annotated.value_at graph env 1088 (.mul 266 1085)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1089 (env : ℕ → ℝ) :
    Annotated.value graph env 1089 = Annotated.value graph env 1079 + Annotated.value graph env 1088 := by
  simpa [Instr.value] using Annotated.value_at graph env 1089 (.add 1079 1088)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1090 (env : ℕ → ℝ) :
    Annotated.value graph env 1090 = Annotated.value graph env 986 + Annotated.value graph env 1087 := by
  simpa [Instr.value] using Annotated.value_at graph env 1090 (.add 986 1087)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1091 (env : ℕ → ℝ) :
    Annotated.value graph env 1091 = Annotated.value graph env 987 + Annotated.value graph env 1089 := by
  simpa [Instr.value] using Annotated.value_at graph env 1091 (.add 987 1089)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1092 (env : ℕ → ℝ) :
    Annotated.value graph env 1092 = Annotated.value graph env 498 * Annotated.value graph env 1059 := by
  simpa [Instr.value] using Annotated.value_at graph env 1092 (.mul 498 1059)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1093 (env : ℕ → ℝ) :
    Annotated.value graph env 1093 = Annotated.value graph env 263 * Annotated.value graph env 1092 := by
  simpa [Instr.value] using Annotated.value_at graph env 1093 (.mul 263 1092)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1094 (env : ℕ → ℝ) :
    Annotated.value graph env 1094 = Annotated.value graph env 1093 + Annotated.value graph env 1077 := by
  simpa [Instr.value] using Annotated.value_at graph env 1094 (.add 1093 1077)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1095 (env : ℕ → ℝ) :
    Annotated.value graph env 1095 = Annotated.value graph env 266 * Annotated.value graph env 1092 := by
  simpa [Instr.value] using Annotated.value_at graph env 1095 (.mul 266 1092)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1096 (env : ℕ → ℝ) :
    Annotated.value graph env 1096 = Annotated.value graph env 1079 + Annotated.value graph env 1095 := by
  simpa [Instr.value] using Annotated.value_at graph env 1096 (.add 1079 1095)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1097 (env : ℕ → ℝ) :
    Annotated.value graph env 1097 = Annotated.value graph env 993 + Annotated.value graph env 1094 := by
  simpa [Instr.value] using Annotated.value_at graph env 1097 (.add 993 1094)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1098 (env : ℕ → ℝ) :
    Annotated.value graph env 1098 = Annotated.value graph env 994 + Annotated.value graph env 1096 := by
  simpa [Instr.value] using Annotated.value_at graph env 1098 (.add 994 1096)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1099 (env : ℕ → ℝ) :
    Annotated.value graph env 1099 = (34 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1099 (.integer 34)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1100 (env : ℕ → ℝ) :
    Annotated.value graph env 1100 = Annotated.value graph env 333 * Annotated.value graph env 1099 := by
  simpa [Instr.value] using Annotated.value_at graph env 1100 (.mul 333 1099)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1101 (env : ℕ → ℝ) :
    Annotated.value graph env 1101 = Annotated.value graph env 1100 * Annotated.value graph env 1073 := by
  simpa [Instr.value] using Annotated.value_at graph env 1101 (.mul 1100 1073)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1102 (env : ℕ → ℝ) :
    Annotated.value graph env 1102 = Annotated.value graph env 263 * Annotated.value graph env 1101 := by
  simpa [Instr.value] using Annotated.value_at graph env 1102 (.mul 263 1101)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1103 (env : ℕ → ℝ) :
    Annotated.value graph env 1103 = Annotated.value graph env 1102 + Annotated.value graph env 1077 := by
  simpa [Instr.value] using Annotated.value_at graph env 1103 (.add 1102 1077)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1104 (env : ℕ → ℝ) :
    Annotated.value graph env 1104 = Annotated.value graph env 266 * Annotated.value graph env 1101 := by
  simpa [Instr.value] using Annotated.value_at graph env 1104 (.mul 266 1101)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1105 (env : ℕ → ℝ) :
    Annotated.value graph env 1105 = Annotated.value graph env 1079 + Annotated.value graph env 1104 := by
  simpa [Instr.value] using Annotated.value_at graph env 1105 (.add 1079 1104)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1106 (env : ℕ → ℝ) :
    Annotated.value graph env 1106 = Annotated.value graph env 1001 + Annotated.value graph env 1103 := by
  simpa [Instr.value] using Annotated.value_at graph env 1106 (.add 1001 1103)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1107 (env : ℕ → ℝ) :
    Annotated.value graph env 1107 = Annotated.value graph env 1002 + Annotated.value graph env 1105 := by
  simpa [Instr.value] using Annotated.value_at graph env 1107 (.add 1002 1105)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1108 (env : ℕ → ℝ) :
    Annotated.value graph env 1108 = (84 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1108 (.integer 84)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1109 (env : ℕ → ℝ) :
    Annotated.value graph env 1109 = Annotated.value graph env 2 * Annotated.value graph env 1003 := by
  simpa [Instr.value] using Annotated.value_at graph env 1109 (.mul 2 1003)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1110 (env : ℕ → ℝ) :
    Annotated.value graph env 1110 = Annotated.value graph env 1108 + Annotated.value graph env 1109 := by
  simpa [Instr.value] using Annotated.value_at graph env 1110 (.add 1108 1109)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1111 (env : ℕ → ℝ) :
    Annotated.value graph env 1111 = (48 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1111 (.integer 48)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1112 (env : ℕ → ℝ) :
    Annotated.value graph env 1112 = Annotated.value graph env 521 * Annotated.value graph env 1111 := by
  simpa [Instr.value] using Annotated.value_at graph env 1112 (.mul 521 1111)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1113 (env : ℕ → ℝ) :
    Annotated.value graph env 1113 = Annotated.value graph env 1110 + Annotated.value graph env 1112 := by
  simpa [Instr.value] using Annotated.value_at graph env 1113 (.add 1110 1112)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1114 (env : ℕ → ℝ) :
    Annotated.value graph env 1114 = (40 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1114 (.integer 40)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1115 (env : ℕ → ℝ) :
    Annotated.value graph env 1115 = Annotated.value graph env 530 * Annotated.value graph env 1114 := by
  simpa [Instr.value] using Annotated.value_at graph env 1115 (.mul 530 1114)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1116 (env : ℕ → ℝ) :
    Annotated.value graph env 1116 = Annotated.value graph env 1113 + Annotated.value graph env 1115 := by
  simpa [Instr.value] using Annotated.value_at graph env 1116 (.add 1113 1115)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1117 (env : ℕ → ℝ) :
    Annotated.value graph env 1117 = (32 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1117 (.integer 32)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1118 (env : ℕ → ℝ) :
    Annotated.value graph env 1118 = Annotated.value graph env 539 * Annotated.value graph env 1117 := by
  simpa [Instr.value] using Annotated.value_at graph env 1118 (.mul 539 1117)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1119 (env : ℕ → ℝ) :
    Annotated.value graph env 1119 = Annotated.value graph env 1116 + Annotated.value graph env 1118 := by
  simpa [Instr.value] using Annotated.value_at graph env 1119 (.add 1116 1118)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1120 (env : ℕ → ℝ) :
    Annotated.value graph env 1120 = Annotated.value graph env 548 * Annotated.value graph env 914 := by
  simpa [Instr.value] using Annotated.value_at graph env 1120 (.mul 548 914)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1121 (env : ℕ → ℝ) :
    Annotated.value graph env 1121 = Annotated.value graph env 1119 + Annotated.value graph env 1120 := by
  simpa [Instr.value] using Annotated.value_at graph env 1121 (.add 1119 1120)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1122 (env : ℕ → ℝ) :
    Annotated.value graph env 1122 = (16 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1122 (.integer 16)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1123 (env : ℕ → ℝ) :
    Annotated.value graph env 1123 = Annotated.value graph env 557 * Annotated.value graph env 1122 := by
  simpa [Instr.value] using Annotated.value_at graph env 1123 (.mul 557 1122)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1124 (env : ℕ → ℝ) :
    Annotated.value graph env 1124 = Annotated.value graph env 1121 + Annotated.value graph env 1123 := by
  simpa [Instr.value] using Annotated.value_at graph env 1124 (.add 1121 1123)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1125 (env : ℕ → ℝ) :
    Annotated.value graph env 1125 = Annotated.value graph env 566 * Annotated.value graph env 757 := by
  simpa [Instr.value] using Annotated.value_at graph env 1125 (.mul 566 757)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1126 (env : ℕ → ℝ) :
    Annotated.value graph env 1126 = Annotated.value graph env 1124 + Annotated.value graph env 1125 := by
  simpa [Instr.value] using Annotated.value_at graph env 1126 (.add 1124 1125)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1127 (env : ℕ → ℝ) :
    Annotated.value graph env 1127 = Annotated.value graph env 1126 + Annotated.value graph env 1005 := by
  simpa [Instr.value] using Annotated.value_at graph env 1127 (.add 1126 1005)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1128 (env : ℕ → ℝ) :
    Annotated.value graph env 1128 = Annotated.value graph env 1127 + Annotated.value graph env 1007 := by
  simpa [Instr.value] using Annotated.value_at graph env 1128 (.add 1127 1007)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1129 (env : ℕ → ℝ) :
    Annotated.value graph env 1129 = Annotated.value graph env 1128 + Annotated.value graph env 1010 := by
  simpa [Instr.value] using Annotated.value_at graph env 1129 (.add 1128 1010)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1130 (env : ℕ → ℝ) :
    Annotated.value graph env 1130 = Annotated.value graph env 1129 + Annotated.value graph env 1013 := by
  simpa [Instr.value] using Annotated.value_at graph env 1130 (.add 1129 1013)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1131 (env : ℕ → ℝ) :
    Annotated.value graph env 1131 = Annotated.value graph env 1130 + Annotated.value graph env 1015 := by
  simpa [Instr.value] using Annotated.value_at graph env 1131 (.add 1130 1015)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1132 (env : ℕ → ℝ) :
    Annotated.value graph env 1132 = Annotated.value graph env 1131 + Annotated.value graph env 1017 := by
  simpa [Instr.value] using Annotated.value_at graph env 1132 (.add 1131 1017)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1133 (env : ℕ → ℝ) :
    Annotated.value graph env 1133 = Annotated.value graph env 1132 + Annotated.value graph env 912 := by
  simpa [Instr.value] using Annotated.value_at graph env 1133 (.add 1132 912)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1134 (env : ℕ → ℝ) :
    Annotated.value graph env 1134 = Annotated.value graph env 1133 + Annotated.value graph env 915 := by
  simpa [Instr.value] using Annotated.value_at graph env 1134 (.add 1133 915)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1135 (env : ℕ → ℝ) :
    Annotated.value graph env 1135 = Annotated.value graph env 1134 + Annotated.value graph env 917 := by
  simpa [Instr.value] using Annotated.value_at graph env 1135 (.add 1134 917)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1136 (env : ℕ → ℝ) :
    Annotated.value graph env 1136 = Annotated.value graph env 1135 + Annotated.value graph env 919 := by
  simpa [Instr.value] using Annotated.value_at graph env 1136 (.add 1135 919)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1137 (env : ℕ → ℝ) :
    Annotated.value graph env 1137 = Annotated.value graph env 1136 + Annotated.value graph env 921 := by
  simpa [Instr.value] using Annotated.value_at graph env 1137 (.add 1136 921)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1138 (env : ℕ → ℝ) :
    Annotated.value graph env 1138 = Annotated.value graph env 1137 + Annotated.value graph env 829 := by
  simpa [Instr.value] using Annotated.value_at graph env 1138 (.add 1137 829)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1139 (env : ℕ → ℝ) :
    Annotated.value graph env 1139 = Annotated.value graph env 1138 + Annotated.value graph env 832 := by
  simpa [Instr.value] using Annotated.value_at graph env 1139 (.add 1138 832)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1140 (env : ℕ → ℝ) :
    Annotated.value graph env 1140 = Annotated.value graph env 1139 + Annotated.value graph env 834 := by
  simpa [Instr.value] using Annotated.value_at graph env 1140 (.add 1139 834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1141 (env : ℕ → ℝ) :
    Annotated.value graph env 1141 = Annotated.value graph env 1140 + Annotated.value graph env 836 := by
  simpa [Instr.value] using Annotated.value_at graph env 1141 (.add 1140 836)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1142 (env : ℕ → ℝ) :
    Annotated.value graph env 1142 = Annotated.value graph env 1141 + Annotated.value graph env 755 := by
  simpa [Instr.value] using Annotated.value_at graph env 1142 (.add 1141 755)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1143 (env : ℕ → ℝ) :
    Annotated.value graph env 1143 = Annotated.value graph env 1142 + Annotated.value graph env 758 := by
  simpa [Instr.value] using Annotated.value_at graph env 1143 (.add 1142 758)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1144 (env : ℕ → ℝ) :
    Annotated.value graph env 1144 = Annotated.value graph env 1143 + Annotated.value graph env 760 := by
  simpa [Instr.value] using Annotated.value_at graph env 1144 (.add 1143 760)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1145 (env : ℕ → ℝ) :
    Annotated.value graph env 1145 = Annotated.value graph env 1144 + Annotated.value graph env 692 := by
  simpa [Instr.value] using Annotated.value_at graph env 1145 (.add 1144 692)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1146 (env : ℕ → ℝ) :
    Annotated.value graph env 1146 = Annotated.value graph env 1145 + Annotated.value graph env 694 := by
  simpa [Instr.value] using Annotated.value_at graph env 1146 (.add 1145 694)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1147 (env : ℕ → ℝ) :
    Annotated.value graph env 1147 = Annotated.value graph env 1146 + Annotated.value graph env 513 := by
  simpa [Instr.value] using Annotated.value_at graph env 1147 (.add 1146 513)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1148 (env : ℕ → ℝ) :
    Annotated.value graph env 1148 = Annotated.value graph env 333 * Annotated.value graph env 1147 := by
  simpa [Instr.value] using Annotated.value_at graph env 1148 (.mul 333 1147)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1149 (env : ℕ → ℝ) :
    Annotated.value graph env 1149 = Annotated.value graph env 256 * Annotated.value graph env 1148 := by
  simpa [Instr.value] using Annotated.value_at graph env 1149 (.mul 256 1148)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1150 (env : ℕ → ℝ) :
    Annotated.value graph env 1150 = Annotated.value graph env 259 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1150 (.mul 259 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1151 (env : ℕ → ℝ) :
    Annotated.value graph env 1151 = -Annotated.value graph env 1150 := by
  simpa [Instr.value] using Annotated.value_at graph env 1151 (.neg 1150)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1152 (env : ℕ → ℝ) :
    Annotated.value graph env 1152 = Annotated.value graph env 1149 + Annotated.value graph env 1151 := by
  simpa [Instr.value] using Annotated.value_at graph env 1152 (.add 1149 1151)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1153 (env : ℕ → ℝ) :
    Annotated.value graph env 1153 = Annotated.value graph env 256 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1153 (.mul 256 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1154 (env : ℕ → ℝ) :
    Annotated.value graph env 1154 = Annotated.value graph env 259 * Annotated.value graph env 1148 := by
  simpa [Instr.value] using Annotated.value_at graph env 1154 (.mul 259 1148)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1155 (env : ℕ → ℝ) :
    Annotated.value graph env 1155 = Annotated.value graph env 1153 + Annotated.value graph env 1154 := by
  simpa [Instr.value] using Annotated.value_at graph env 1155 (.add 1153 1154)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1156 (env : ℕ → ℝ) :
    Annotated.value graph env 1156 = Annotated.value graph env 1042 + Annotated.value graph env 1152 := by
  simpa [Instr.value] using Annotated.value_at graph env 1156 (.add 1042 1152)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1157 (env : ℕ → ℝ) :
    Annotated.value graph env 1157 = Annotated.value graph env 1043 + Annotated.value graph env 1155 := by
  simpa [Instr.value] using Annotated.value_at graph env 1157 (.add 1043 1155)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1158 (env : ℕ → ℝ) :
    Annotated.value graph env 1158 = env 8 := by
  simpa [Instr.value] using Annotated.value_at graph env 1158 (.input 8)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1159 (env : ℕ → ℝ) :
    Annotated.value graph env 1159 = Annotated.value graph env 1082 + Annotated.value graph env 1158 := by
  simpa [Instr.value] using Annotated.value_at graph env 1159 (.add 1082 1158)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1160 (env : ℕ → ℝ) :
    Annotated.value graph env 1160 = env 9 := by
  simpa [Instr.value] using Annotated.value_at graph env 1160 (.input 9)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1161 (env : ℕ → ℝ) :
    Annotated.value graph env 1161 = Annotated.value graph env 1083 + Annotated.value graph env 1160 := by
  simpa [Instr.value] using Annotated.value_at graph env 1161 (.add 1083 1160)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1162 (env : ℕ → ℝ) :
    Annotated.value graph env 1162 = env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 1162 (.input 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1163 (env : ℕ → ℝ) :
    Annotated.value graph env 1163 = Annotated.value graph env 1090 + Annotated.value graph env 1162 := by
  simpa [Instr.value] using Annotated.value_at graph env 1163 (.add 1090 1162)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1164 (env : ℕ → ℝ) :
    Annotated.value graph env 1164 = env 11 := by
  simpa [Instr.value] using Annotated.value_at graph env 1164 (.input 11)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1165 (env : ℕ → ℝ) :
    Annotated.value graph env 1165 = Annotated.value graph env 1091 + Annotated.value graph env 1164 := by
  simpa [Instr.value] using Annotated.value_at graph env 1165 (.add 1091 1164)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1166 (env : ℕ → ℝ) :
    Annotated.value graph env 1166 = env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1166 (.input 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1167 (env : ℕ → ℝ) :
    Annotated.value graph env 1167 = Annotated.value graph env 1097 + Annotated.value graph env 1166 := by
  simpa [Instr.value] using Annotated.value_at graph env 1167 (.add 1097 1166)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1168 (env : ℕ → ℝ) :
    Annotated.value graph env 1168 = env 13 := by
  simpa [Instr.value] using Annotated.value_at graph env 1168 (.input 13)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1169 (env : ℕ → ℝ) :
    Annotated.value graph env 1169 = Annotated.value graph env 1098 + Annotated.value graph env 1168 := by
  simpa [Instr.value] using Annotated.value_at graph env 1169 (.add 1098 1168)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1170 (env : ℕ → ℝ) :
    Annotated.value graph env 1170 = env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 1170 (.input 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1171 (env : ℕ → ℝ) :
    Annotated.value graph env 1171 = Annotated.value graph env 1106 + Annotated.value graph env 1170 := by
  simpa [Instr.value] using Annotated.value_at graph env 1171 (.add 1106 1170)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1172 (env : ℕ → ℝ) :
    Annotated.value graph env 1172 = env 15 := by
  simpa [Instr.value] using Annotated.value_at graph env 1172 (.input 15)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1173 (env : ℕ → ℝ) :
    Annotated.value graph env 1173 = Annotated.value graph env 1107 + Annotated.value graph env 1172 := by
  simpa [Instr.value] using Annotated.value_at graph env 1173 (.add 1107 1172)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1174 (env : ℕ → ℝ) :
    Annotated.value graph env 1174 = env 16 := by
  simpa [Instr.value] using Annotated.value_at graph env 1174 (.input 16)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1175 (env : ℕ → ℝ) :
    Annotated.value graph env 1175 = Annotated.value graph env 1156 + Annotated.value graph env 1174 := by
  simpa [Instr.value] using Annotated.value_at graph env 1175 (.add 1156 1174)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1176 (env : ℕ → ℝ) :
    Annotated.value graph env 1176 = env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 1176 (.input 17)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1177 (env : ℕ → ℝ) :
    Annotated.value graph env 1177 = Annotated.value graph env 1157 + Annotated.value graph env 1176 := by
  simpa [Instr.value] using Annotated.value_at graph env 1177 (.add 1157 1176)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1178 (env : ℕ → ℝ) :
    Annotated.value graph env 1178 = -Annotated.value graph env 508 := by
  simpa [Instr.value] using Annotated.value_at graph env 1178 (.neg 508)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1179 (env : ℕ → ℝ) :
    Annotated.value graph env 1179 = Annotated.value graph env 506 * Annotated.value graph env 1175 := by
  simpa [Instr.value] using Annotated.value_at graph env 1179 (.mul 506 1175)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1180 (env : ℕ → ℝ) :
    Annotated.value graph env 1180 = Annotated.value graph env 1178 * Annotated.value graph env 1177 := by
  simpa [Instr.value] using Annotated.value_at graph env 1180 (.mul 1178 1177)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1181 (env : ℕ → ℝ) :
    Annotated.value graph env 1181 = -Annotated.value graph env 1180 := by
  simpa [Instr.value] using Annotated.value_at graph env 1181 (.neg 1180)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1182 (env : ℕ → ℝ) :
    Annotated.value graph env 1182 = Annotated.value graph env 1179 + Annotated.value graph env 1181 := by
  simpa [Instr.value] using Annotated.value_at graph env 1182 (.add 1179 1181)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1183 (env : ℕ → ℝ) :
    Annotated.value graph env 1183 = Annotated.value graph env 506 * Annotated.value graph env 1177 := by
  simpa [Instr.value] using Annotated.value_at graph env 1183 (.mul 506 1177)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1184 (env : ℕ → ℝ) :
    Annotated.value graph env 1184 = Annotated.value graph env 1178 * Annotated.value graph env 1175 := by
  simpa [Instr.value] using Annotated.value_at graph env 1184 (.mul 1178 1175)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1185 (env : ℕ → ℝ) :
    Annotated.value graph env 1185 = Annotated.value graph env 1183 + Annotated.value graph env 1184 := by
  simpa [Instr.value] using Annotated.value_at graph env 1185 (.add 1183 1184)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1186 (env : ℕ → ℝ) :
    Annotated.value graph env 1186 = Annotated.value graph env 1182 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 1186 (.mul 1182 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1187 (env : ℕ → ℝ) :
    Annotated.value graph env 1187 = Annotated.value graph env 1185 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1187 (.mul 1185 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1188 (env : ℕ → ℝ) :
    Annotated.value graph env 1188 = -Annotated.value graph env 1187 := by
  simpa [Instr.value] using Annotated.value_at graph env 1188 (.neg 1187)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1189 (env : ℕ → ℝ) :
    Annotated.value graph env 1189 = Annotated.value graph env 1186 + Annotated.value graph env 1188 := by
  simpa [Instr.value] using Annotated.value_at graph env 1189 (.add 1186 1188)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1190 (env : ℕ → ℝ) :
    Annotated.value graph env 1190 = Annotated.value graph env 1182 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1190 (.mul 1182 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1191 (env : ℕ → ℝ) :
    Annotated.value graph env 1191 = Annotated.value graph env 1185 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 1191 (.mul 1185 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1192 (env : ℕ → ℝ) :
    Annotated.value graph env 1192 = Annotated.value graph env 1190 + Annotated.value graph env 1191 := by
  simpa [Instr.value] using Annotated.value_at graph env 1192 (.add 1190 1191)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1193 (env : ℕ → ℝ) :
    Annotated.value graph env 1193 = Annotated.value graph env 1159 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1193 (.pow 1159 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1194 (env : ℕ → ℝ) :
    Annotated.value graph env 1194 = Annotated.value graph env 1161 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1194 (.pow 1161 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1195 (env : ℕ → ℝ) :
    Annotated.value graph env 1195 = Annotated.value graph env 1193 + Annotated.value graph env 1194 := by
  simpa [Instr.value] using Annotated.value_at graph env 1195 (.add 1193 1194)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1196 (env : ℕ → ℝ) :
    Annotated.value graph env 1196 = Annotated.value graph env 2 + Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1196 (.add 2 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1197 (env : ℕ → ℝ) :
    Annotated.value graph env 1197 = 1 / Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1197 (.inv 12 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1198 (env : ℕ → ℝ) :
    Annotated.value graph env 1198 = Annotated.value graph env 1196 * Annotated.value graph env 1197 := by
  simpa [Instr.value] using Annotated.value_at graph env 1198 (.mul 1196 1197)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1199 (env : ℕ → ℝ) :
    Annotated.value graph env 1199 = Annotated.value graph env 1195 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1199 (.mul 1195 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1200 (env : ℕ → ℝ) :
    Annotated.value graph env 1200 = Annotated.value graph env 1163 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1200 (.pow 1163 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1201 (env : ℕ → ℝ) :
    Annotated.value graph env 1201 = Annotated.value graph env 1165 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1201 (.pow 1165 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1202 (env : ℕ → ℝ) :
    Annotated.value graph env 1202 = Annotated.value graph env 1200 + Annotated.value graph env 1201 := by
  simpa [Instr.value] using Annotated.value_at graph env 1202 (.add 1200 1201)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1203 (env : ℕ → ℝ) :
    Annotated.value graph env 1203 = Annotated.value graph env 4 + Annotated.value graph env 529 := by
  simpa [Instr.value] using Annotated.value_at graph env 1203 (.add 4 529)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1204 (env : ℕ → ℝ) :
    Annotated.value graph env 1204 = Annotated.value graph env 1203 * Annotated.value graph env 1197 := by
  simpa [Instr.value] using Annotated.value_at graph env 1204 (.mul 1203 1197)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1205 (env : ℕ → ℝ) :
    Annotated.value graph env 1205 = Annotated.value graph env 1202 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1205 (.mul 1202 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1206 (env : ℕ → ℝ) :
    Annotated.value graph env 1206 = Annotated.value graph env 1199 + Annotated.value graph env 1205 := by
  simpa [Instr.value] using Annotated.value_at graph env 1206 (.add 1199 1205)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1207 (env : ℕ → ℝ) :
    Annotated.value graph env 1207 = (25 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1207 (.integer 25)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1208 (env : ℕ → ℝ) :
    Annotated.value graph env 1208 = 1 / Annotated.value graph env 1207 := by
  simpa [Instr.value] using Annotated.value_at graph env 1208 (.inv 1207 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1209 (env : ℕ → ℝ) :
    Annotated.value graph env 1209 = Annotated.value graph env 914 * Annotated.value graph env 1208 := by
  simpa [Instr.value] using Annotated.value_at graph env 1209 (.mul 914 1208)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1210 (env : ℕ → ℝ) :
    Annotated.value graph env 1210 = Annotated.value graph env 1206 * Annotated.value graph env 1209 := by
  simpa [Instr.value] using Annotated.value_at graph env 1210 (.mul 1206 1209)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1211 (env : ℕ → ℝ) :
    Annotated.value graph env 1211 = Annotated.value graph env 1210 + Annotated.value graph env 1189 := by
  simpa [Instr.value] using Annotated.value_at graph env 1211 (.add 1210 1189)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1212 (env : ℕ → ℝ) :
    Annotated.value graph env 1212 = -Annotated.value graph env 1192 := by
  simpa [Instr.value] using Annotated.value_at graph env 1212 (.neg 1192)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1213 (env : ℕ → ℝ) :
    Annotated.value graph env 1213 = -Annotated.value graph env 1189 := by
  simpa [Instr.value] using Annotated.value_at graph env 1213 (.neg 1189)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1214 (env : ℕ → ℝ) :
    Annotated.value graph env 1214 = Annotated.value graph env 1210 + Annotated.value graph env 1213 := by
  simpa [Instr.value] using Annotated.value_at graph env 1214 (.add 1210 1213)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1215 (env : ℕ → ℝ) :
    Annotated.value graph env 1215 = Annotated.value graph env 506 * Annotated.value graph env 1159 := by
  simpa [Instr.value] using Annotated.value_at graph env 1215 (.mul 506 1159)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1216 (env : ℕ → ℝ) :
    Annotated.value graph env 1216 = Annotated.value graph env 1178 * Annotated.value graph env 1161 := by
  simpa [Instr.value] using Annotated.value_at graph env 1216 (.mul 1178 1161)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1217 (env : ℕ → ℝ) :
    Annotated.value graph env 1217 = -Annotated.value graph env 1216 := by
  simpa [Instr.value] using Annotated.value_at graph env 1217 (.neg 1216)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1218 (env : ℕ → ℝ) :
    Annotated.value graph env 1218 = Annotated.value graph env 1215 + Annotated.value graph env 1217 := by
  simpa [Instr.value] using Annotated.value_at graph env 1218 (.add 1215 1217)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1219 (env : ℕ → ℝ) :
    Annotated.value graph env 1219 = Annotated.value graph env 506 * Annotated.value graph env 1161 := by
  simpa [Instr.value] using Annotated.value_at graph env 1219 (.mul 506 1161)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1220 (env : ℕ → ℝ) :
    Annotated.value graph env 1220 = Annotated.value graph env 1178 * Annotated.value graph env 1159 := by
  simpa [Instr.value] using Annotated.value_at graph env 1220 (.mul 1178 1159)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1221 (env : ℕ → ℝ) :
    Annotated.value graph env 1221 = Annotated.value graph env 1219 + Annotated.value graph env 1220 := by
  simpa [Instr.value] using Annotated.value_at graph env 1221 (.add 1219 1220)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1222 (env : ℕ → ℝ) :
    Annotated.value graph env 1222 = Annotated.value graph env 1218 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1222 (.mul 1218 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1223 (env : ℕ → ℝ) :
    Annotated.value graph env 1223 = Annotated.value graph env 1221 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1223 (.mul 1221 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1224 (env : ℕ → ℝ) :
    Annotated.value graph env 1224 = -Annotated.value graph env 1223 := by
  simpa [Instr.value] using Annotated.value_at graph env 1224 (.neg 1223)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1225 (env : ℕ → ℝ) :
    Annotated.value graph env 1225 = Annotated.value graph env 1222 + Annotated.value graph env 1224 := by
  simpa [Instr.value] using Annotated.value_at graph env 1225 (.add 1222 1224)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1226 (env : ℕ → ℝ) :
    Annotated.value graph env 1226 = Annotated.value graph env 1218 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1226 (.mul 1218 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1227 (env : ℕ → ℝ) :
    Annotated.value graph env 1227 = Annotated.value graph env 1221 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1227 (.mul 1221 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1228 (env : ℕ → ℝ) :
    Annotated.value graph env 1228 = Annotated.value graph env 1226 + Annotated.value graph env 1227 := by
  simpa [Instr.value] using Annotated.value_at graph env 1228 (.add 1226 1227)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1229 (env : ℕ → ℝ) :
    Annotated.value graph env 1229 = -Annotated.value graph env 1228 := by
  simpa [Instr.value] using Annotated.value_at graph env 1229 (.neg 1228)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1230 (env : ℕ → ℝ) :
    Annotated.value graph env 1230 = Annotated.value graph env 506 * Annotated.value graph env 1163 := by
  simpa [Instr.value] using Annotated.value_at graph env 1230 (.mul 506 1163)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1231 (env : ℕ → ℝ) :
    Annotated.value graph env 1231 = Annotated.value graph env 1178 * Annotated.value graph env 1165 := by
  simpa [Instr.value] using Annotated.value_at graph env 1231 (.mul 1178 1165)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1232 (env : ℕ → ℝ) :
    Annotated.value graph env 1232 = -Annotated.value graph env 1231 := by
  simpa [Instr.value] using Annotated.value_at graph env 1232 (.neg 1231)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1233 (env : ℕ → ℝ) :
    Annotated.value graph env 1233 = Annotated.value graph env 1230 + Annotated.value graph env 1232 := by
  simpa [Instr.value] using Annotated.value_at graph env 1233 (.add 1230 1232)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1234 (env : ℕ → ℝ) :
    Annotated.value graph env 1234 = Annotated.value graph env 506 * Annotated.value graph env 1165 := by
  simpa [Instr.value] using Annotated.value_at graph env 1234 (.mul 506 1165)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1235 (env : ℕ → ℝ) :
    Annotated.value graph env 1235 = Annotated.value graph env 1178 * Annotated.value graph env 1163 := by
  simpa [Instr.value] using Annotated.value_at graph env 1235 (.mul 1178 1163)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1236 (env : ℕ → ℝ) :
    Annotated.value graph env 1236 = Annotated.value graph env 1234 + Annotated.value graph env 1235 := by
  simpa [Instr.value] using Annotated.value_at graph env 1236 (.add 1234 1235)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1237 (env : ℕ → ℝ) :
    Annotated.value graph env 1237 = Annotated.value graph env 1233 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1237 (.mul 1233 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1238 (env : ℕ → ℝ) :
    Annotated.value graph env 1238 = Annotated.value graph env 1236 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1238 (.mul 1236 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1239 (env : ℕ → ℝ) :
    Annotated.value graph env 1239 = -Annotated.value graph env 1238 := by
  simpa [Instr.value] using Annotated.value_at graph env 1239 (.neg 1238)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1240 (env : ℕ → ℝ) :
    Annotated.value graph env 1240 = Annotated.value graph env 1237 + Annotated.value graph env 1239 := by
  simpa [Instr.value] using Annotated.value_at graph env 1240 (.add 1237 1239)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1241 (env : ℕ → ℝ) :
    Annotated.value graph env 1241 = Annotated.value graph env 1233 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1241 (.mul 1233 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1242 (env : ℕ → ℝ) :
    Annotated.value graph env 1242 = Annotated.value graph env 1236 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1242 (.mul 1236 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1243 (env : ℕ → ℝ) :
    Annotated.value graph env 1243 = Annotated.value graph env 1241 + Annotated.value graph env 1242 := by
  simpa [Instr.value] using Annotated.value_at graph env 1243 (.add 1241 1242)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1244 (env : ℕ → ℝ) :
    Annotated.value graph env 1244 = -Annotated.value graph env 1243 := by
  simpa [Instr.value] using Annotated.value_at graph env 1244 (.neg 1243)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1245 (env : ℕ → ℝ) :
    Annotated.value graph env 1245 = -Annotated.value graph env 1240 := by
  simpa [Instr.value] using Annotated.value_at graph env 1245 (.neg 1240)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1246 (env : ℕ → ℝ) :
    Annotated.value graph env 1246 = -Annotated.value graph env 512 := by
  simpa [Instr.value] using Annotated.value_at graph env 1246 (.neg 512)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1247 (env : ℕ → ℝ) :
    Annotated.value graph env 1247 = Annotated.value graph env 510 * Annotated.value graph env 1159 := by
  simpa [Instr.value] using Annotated.value_at graph env 1247 (.mul 510 1159)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1248 (env : ℕ → ℝ) :
    Annotated.value graph env 1248 = Annotated.value graph env 1246 * Annotated.value graph env 1161 := by
  simpa [Instr.value] using Annotated.value_at graph env 1248 (.mul 1246 1161)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1249 (env : ℕ → ℝ) :
    Annotated.value graph env 1249 = -Annotated.value graph env 1248 := by
  simpa [Instr.value] using Annotated.value_at graph env 1249 (.neg 1248)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1250 (env : ℕ → ℝ) :
    Annotated.value graph env 1250 = Annotated.value graph env 1247 + Annotated.value graph env 1249 := by
  simpa [Instr.value] using Annotated.value_at graph env 1250 (.add 1247 1249)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1251 (env : ℕ → ℝ) :
    Annotated.value graph env 1251 = Annotated.value graph env 510 * Annotated.value graph env 1161 := by
  simpa [Instr.value] using Annotated.value_at graph env 1251 (.mul 510 1161)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1252 (env : ℕ → ℝ) :
    Annotated.value graph env 1252 = Annotated.value graph env 1246 * Annotated.value graph env 1159 := by
  simpa [Instr.value] using Annotated.value_at graph env 1252 (.mul 1246 1159)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1253 (env : ℕ → ℝ) :
    Annotated.value graph env 1253 = Annotated.value graph env 1251 + Annotated.value graph env 1252 := by
  simpa [Instr.value] using Annotated.value_at graph env 1253 (.add 1251 1252)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1254 (env : ℕ → ℝ) :
    Annotated.value graph env 1254 = Annotated.value graph env 506 * Annotated.value graph env 1167 := by
  simpa [Instr.value] using Annotated.value_at graph env 1254 (.mul 506 1167)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1255 (env : ℕ → ℝ) :
    Annotated.value graph env 1255 = Annotated.value graph env 1178 * Annotated.value graph env 1169 := by
  simpa [Instr.value] using Annotated.value_at graph env 1255 (.mul 1178 1169)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1256 (env : ℕ → ℝ) :
    Annotated.value graph env 1256 = -Annotated.value graph env 1255 := by
  simpa [Instr.value] using Annotated.value_at graph env 1256 (.neg 1255)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1257 (env : ℕ → ℝ) :
    Annotated.value graph env 1257 = Annotated.value graph env 1254 + Annotated.value graph env 1256 := by
  simpa [Instr.value] using Annotated.value_at graph env 1257 (.add 1254 1256)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1258 (env : ℕ → ℝ) :
    Annotated.value graph env 1258 = Annotated.value graph env 506 * Annotated.value graph env 1169 := by
  simpa [Instr.value] using Annotated.value_at graph env 1258 (.mul 506 1169)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1259 (env : ℕ → ℝ) :
    Annotated.value graph env 1259 = Annotated.value graph env 1178 * Annotated.value graph env 1167 := by
  simpa [Instr.value] using Annotated.value_at graph env 1259 (.mul 1178 1167)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1260 (env : ℕ → ℝ) :
    Annotated.value graph env 1260 = Annotated.value graph env 1258 + Annotated.value graph env 1259 := by
  simpa [Instr.value] using Annotated.value_at graph env 1260 (.add 1258 1259)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1261 (env : ℕ → ℝ) :
    Annotated.value graph env 1261 = Annotated.value graph env 1250 + Annotated.value graph env 1257 := by
  simpa [Instr.value] using Annotated.value_at graph env 1261 (.add 1250 1257)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1262 (env : ℕ → ℝ) :
    Annotated.value graph env 1262 = Annotated.value graph env 1253 + Annotated.value graph env 1260 := by
  simpa [Instr.value] using Annotated.value_at graph env 1262 (.add 1253 1260)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1263 (env : ℕ → ℝ) :
    Annotated.value graph env 1263 = Annotated.value graph env 1261 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1263 (.mul 1261 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1264 (env : ℕ → ℝ) :
    Annotated.value graph env 1264 = Annotated.value graph env 1262 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1264 (.mul 1262 5)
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
    Annotated.value graph env 1267 = Annotated.value graph env 1261 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1267 (.mul 1261 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1268 (env : ℕ → ℝ) :
    Annotated.value graph env 1268 = Annotated.value graph env 1262 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1268 (.mul 1262 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1269 (env : ℕ → ℝ) :
    Annotated.value graph env 1269 = Annotated.value graph env 1267 + Annotated.value graph env 1268 := by
  simpa [Instr.value] using Annotated.value_at graph env 1269 (.add 1267 1268)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1270 (env : ℕ → ℝ) :
    Annotated.value graph env 1270 = -Annotated.value graph env 1269 := by
  simpa [Instr.value] using Annotated.value_at graph env 1270 (.neg 1269)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1271 (env : ℕ → ℝ) :
    Annotated.value graph env 1271 = Annotated.value graph env 510 * Annotated.value graph env 1163 := by
  simpa [Instr.value] using Annotated.value_at graph env 1271 (.mul 510 1163)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1272 (env : ℕ → ℝ) :
    Annotated.value graph env 1272 = Annotated.value graph env 1246 * Annotated.value graph env 1165 := by
  simpa [Instr.value] using Annotated.value_at graph env 1272 (.mul 1246 1165)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1273 (env : ℕ → ℝ) :
    Annotated.value graph env 1273 = -Annotated.value graph env 1272 := by
  simpa [Instr.value] using Annotated.value_at graph env 1273 (.neg 1272)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1274 (env : ℕ → ℝ) :
    Annotated.value graph env 1274 = Annotated.value graph env 1271 + Annotated.value graph env 1273 := by
  simpa [Instr.value] using Annotated.value_at graph env 1274 (.add 1271 1273)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1275 (env : ℕ → ℝ) :
    Annotated.value graph env 1275 = Annotated.value graph env 510 * Annotated.value graph env 1165 := by
  simpa [Instr.value] using Annotated.value_at graph env 1275 (.mul 510 1165)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1276 (env : ℕ → ℝ) :
    Annotated.value graph env 1276 = Annotated.value graph env 1246 * Annotated.value graph env 1163 := by
  simpa [Instr.value] using Annotated.value_at graph env 1276 (.mul 1246 1163)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1277 (env : ℕ → ℝ) :
    Annotated.value graph env 1277 = Annotated.value graph env 1275 + Annotated.value graph env 1276 := by
  simpa [Instr.value] using Annotated.value_at graph env 1277 (.add 1275 1276)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1278 (env : ℕ → ℝ) :
    Annotated.value graph env 1278 = Annotated.value graph env 506 * Annotated.value graph env 1171 := by
  simpa [Instr.value] using Annotated.value_at graph env 1278 (.mul 506 1171)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1279 (env : ℕ → ℝ) :
    Annotated.value graph env 1279 = Annotated.value graph env 1178 * Annotated.value graph env 1173 := by
  simpa [Instr.value] using Annotated.value_at graph env 1279 (.mul 1178 1173)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1280 (env : ℕ → ℝ) :
    Annotated.value graph env 1280 = -Annotated.value graph env 1279 := by
  simpa [Instr.value] using Annotated.value_at graph env 1280 (.neg 1279)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1281 (env : ℕ → ℝ) :
    Annotated.value graph env 1281 = Annotated.value graph env 1278 + Annotated.value graph env 1280 := by
  simpa [Instr.value] using Annotated.value_at graph env 1281 (.add 1278 1280)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1282 (env : ℕ → ℝ) :
    Annotated.value graph env 1282 = Annotated.value graph env 506 * Annotated.value graph env 1173 := by
  simpa [Instr.value] using Annotated.value_at graph env 1282 (.mul 506 1173)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1283 (env : ℕ → ℝ) :
    Annotated.value graph env 1283 = Annotated.value graph env 1178 * Annotated.value graph env 1171 := by
  simpa [Instr.value] using Annotated.value_at graph env 1283 (.mul 1178 1171)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1284 (env : ℕ → ℝ) :
    Annotated.value graph env 1284 = Annotated.value graph env 1282 + Annotated.value graph env 1283 := by
  simpa [Instr.value] using Annotated.value_at graph env 1284 (.add 1282 1283)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1285 (env : ℕ → ℝ) :
    Annotated.value graph env 1285 = Annotated.value graph env 1274 + Annotated.value graph env 1281 := by
  simpa [Instr.value] using Annotated.value_at graph env 1285 (.add 1274 1281)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1286 (env : ℕ → ℝ) :
    Annotated.value graph env 1286 = Annotated.value graph env 1277 + Annotated.value graph env 1284 := by
  simpa [Instr.value] using Annotated.value_at graph env 1286 (.add 1277 1284)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1287 (env : ℕ → ℝ) :
    Annotated.value graph env 1287 = Annotated.value graph env 1285 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1287 (.mul 1285 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1288 (env : ℕ → ℝ) :
    Annotated.value graph env 1288 = Annotated.value graph env 1286 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1288 (.mul 1286 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1289 (env : ℕ → ℝ) :
    Annotated.value graph env 1289 = -Annotated.value graph env 1288 := by
  simpa [Instr.value] using Annotated.value_at graph env 1289 (.neg 1288)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1290 (env : ℕ → ℝ) :
    Annotated.value graph env 1290 = Annotated.value graph env 1287 + Annotated.value graph env 1289 := by
  simpa [Instr.value] using Annotated.value_at graph env 1290 (.add 1287 1289)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1291 (env : ℕ → ℝ) :
    Annotated.value graph env 1291 = Annotated.value graph env 1285 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1291 (.mul 1285 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1292 (env : ℕ → ℝ) :
    Annotated.value graph env 1292 = Annotated.value graph env 1286 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1292 (.mul 1286 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1293 (env : ℕ → ℝ) :
    Annotated.value graph env 1293 = Annotated.value graph env 1291 + Annotated.value graph env 1292 := by
  simpa [Instr.value] using Annotated.value_at graph env 1293 (.add 1291 1292)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1294 (env : ℕ → ℝ) :
    Annotated.value graph env 1294 = -Annotated.value graph env 1293 := by
  simpa [Instr.value] using Annotated.value_at graph env 1294 (.neg 1293)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1295 (env : ℕ → ℝ) :
    Annotated.value graph env 1295 = -Annotated.value graph env 1290 := by
  simpa [Instr.value] using Annotated.value_at graph env 1295 (.neg 1290)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1296 (env : ℕ → ℝ) :
    Annotated.value graph env 1296 = Annotated.value graph env 1225 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1296 (.pow 1225 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1297 (env : ℕ → ℝ) :
    Annotated.value graph env 1297 = Annotated.value graph env 1225 * Annotated.value graph env 1229 := by
  simpa [Instr.value] using Annotated.value_at graph env 1297 (.mul 1225 1229)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1298 (env : ℕ → ℝ) :
    Annotated.value graph env 1298 = Annotated.value graph env 1229 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1298 (.pow 1229 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1299 (env : ℕ → ℝ) :
    Annotated.value graph env 1299 = Annotated.value graph env 1296 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1299 (.mul 1296 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1300 (env : ℕ → ℝ) :
    Annotated.value graph env 1300 = Annotated.value graph env 1297 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1300 (.mul 1297 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1301 (env : ℕ → ℝ) :
    Annotated.value graph env 1301 = Annotated.value graph env 1298 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1301 (.mul 1298 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1302 (env : ℕ → ℝ) :
    Annotated.value graph env 1302 = Annotated.value graph env 1244 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1302 (.pow 1244 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1303 (env : ℕ → ℝ) :
    Annotated.value graph env 1303 = Annotated.value graph env 1244 * Annotated.value graph env 1245 := by
  simpa [Instr.value] using Annotated.value_at graph env 1303 (.mul 1244 1245)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1304 (env : ℕ → ℝ) :
    Annotated.value graph env 1304 = Annotated.value graph env 1245 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1304 (.pow 1245 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1305 (env : ℕ → ℝ) :
    Annotated.value graph env 1305 = Annotated.value graph env 1302 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1305 (.mul 1302 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1306 (env : ℕ → ℝ) :
    Annotated.value graph env 1306 = Annotated.value graph env 1303 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1306 (.mul 1303 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1307 (env : ℕ → ℝ) :
    Annotated.value graph env 1307 = Annotated.value graph env 1304 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1307 (.mul 1304 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1308 (env : ℕ → ℝ) :
    Annotated.value graph env 1308 = Annotated.value graph env 1299 + Annotated.value graph env 1305 := by
  simpa [Instr.value] using Annotated.value_at graph env 1308 (.add 1299 1305)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1309 (env : ℕ → ℝ) :
    Annotated.value graph env 1309 = Annotated.value graph env 1300 + Annotated.value graph env 1306 := by
  simpa [Instr.value] using Annotated.value_at graph env 1309 (.add 1300 1306)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1310 (env : ℕ → ℝ) :
    Annotated.value graph env 1310 = Annotated.value graph env 1301 + Annotated.value graph env 1307 := by
  simpa [Instr.value] using Annotated.value_at graph env 1310 (.add 1301 1307)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1311 (env : ℕ → ℝ) :
    Annotated.value graph env 1311 = Annotated.value graph env 1266 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1311 (.pow 1266 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1312 (env : ℕ → ℝ) :
    Annotated.value graph env 1312 = Annotated.value graph env 1266 * Annotated.value graph env 1270 := by
  simpa [Instr.value] using Annotated.value_at graph env 1312 (.mul 1266 1270)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1313 (env : ℕ → ℝ) :
    Annotated.value graph env 1313 = Annotated.value graph env 1270 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1313 (.pow 1270 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1314 (env : ℕ → ℝ) :
    Annotated.value graph env 1314 = Annotated.value graph env 1311 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1314 (.mul 1311 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1315 (env : ℕ → ℝ) :
    Annotated.value graph env 1315 = Annotated.value graph env 1312 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1315 (.mul 1312 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1316 (env : ℕ → ℝ) :
    Annotated.value graph env 1316 = Annotated.value graph env 1313 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1316 (.mul 1313 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1317 (env : ℕ → ℝ) :
    Annotated.value graph env 1317 = Annotated.value graph env 1294 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1317 (.pow 1294 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1318 (env : ℕ → ℝ) :
    Annotated.value graph env 1318 = Annotated.value graph env 1294 * Annotated.value graph env 1295 := by
  simpa [Instr.value] using Annotated.value_at graph env 1318 (.mul 1294 1295)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1319 (env : ℕ → ℝ) :
    Annotated.value graph env 1319 = Annotated.value graph env 1295 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1319 (.pow 1295 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1320 (env : ℕ → ℝ) :
    Annotated.value graph env 1320 = Annotated.value graph env 1317 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1320 (.mul 1317 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1321 (env : ℕ → ℝ) :
    Annotated.value graph env 1321 = Annotated.value graph env 1318 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1321 (.mul 1318 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1322 (env : ℕ → ℝ) :
    Annotated.value graph env 1322 = Annotated.value graph env 1319 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1322 (.mul 1319 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1323 (env : ℕ → ℝ) :
    Annotated.value graph env 1323 = Annotated.value graph env 1314 + Annotated.value graph env 1320 := by
  simpa [Instr.value] using Annotated.value_at graph env 1323 (.add 1314 1320)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1324 (env : ℕ → ℝ) :
    Annotated.value graph env 1324 = Annotated.value graph env 1315 + Annotated.value graph env 1321 := by
  simpa [Instr.value] using Annotated.value_at graph env 1324 (.add 1315 1321)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1325 (env : ℕ → ℝ) :
    Annotated.value graph env 1325 = Annotated.value graph env 1316 + Annotated.value graph env 1322 := by
  simpa [Instr.value] using Annotated.value_at graph env 1325 (.add 1316 1322)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1326 (env : ℕ → ℝ) :
    Annotated.value graph env 1326 = 1 / Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 1326 (.inv 274 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1327 (env : ℕ → ℝ) :
    Annotated.value graph env 1327 = Annotated.value graph env 943 * Annotated.value graph env 1326 := by
  simpa [Instr.value] using Annotated.value_at graph env 1327 (.mul 943 1326)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1328 (env : ℕ → ℝ) :
    Annotated.value graph env 1328 = Annotated.value graph env 1308 * Annotated.value graph env 1327 := by
  simpa [Instr.value] using Annotated.value_at graph env 1328 (.mul 1308 1327)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1329 (env : ℕ → ℝ) :
    Annotated.value graph env 1329 = Annotated.value graph env 1309 * Annotated.value graph env 1327 := by
  simpa [Instr.value] using Annotated.value_at graph env 1329 (.mul 1309 1327)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1330 (env : ℕ → ℝ) :
    Annotated.value graph env 1330 = Annotated.value graph env 1310 * Annotated.value graph env 1327 := by
  simpa [Instr.value] using Annotated.value_at graph env 1330 (.mul 1310 1327)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1331 (env : ℕ → ℝ) :
    Annotated.value graph env 1331 = Annotated.value graph env 1211 + Annotated.value graph env 1328 := by
  simpa [Instr.value] using Annotated.value_at graph env 1331 (.add 1211 1328)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1332 (env : ℕ → ℝ) :
    Annotated.value graph env 1332 = Annotated.value graph env 1212 + Annotated.value graph env 1329 := by
  simpa [Instr.value] using Annotated.value_at graph env 1332 (.add 1212 1329)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1333 (env : ℕ → ℝ) :
    Annotated.value graph env 1333 = Annotated.value graph env 1214 + Annotated.value graph env 1330 := by
  simpa [Instr.value] using Annotated.value_at graph env 1333 (.add 1214 1330)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1334 (env : ℕ → ℝ) :
    Annotated.value graph env 1334 = (31 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1334 (.integer 31)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1335 (env : ℕ → ℝ) :
    Annotated.value graph env 1335 = (4000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1335 (.integer 4000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1336 (env : ℕ → ℝ) :
    Annotated.value graph env 1336 = 1 / Annotated.value graph env 1335 := by
  simpa [Instr.value] using Annotated.value_at graph env 1336 (.inv 1335 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1337 (env : ℕ → ℝ) :
    Annotated.value graph env 1337 = Annotated.value graph env 1334 * Annotated.value graph env 1336 := by
  simpa [Instr.value] using Annotated.value_at graph env 1337 (.mul 1334 1336)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1338 (env : ℕ → ℝ) :
    Annotated.value graph env 1338 = Annotated.value graph env 1323 * Annotated.value graph env 1337 := by
  simpa [Instr.value] using Annotated.value_at graph env 1338 (.mul 1323 1337)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1339 (env : ℕ → ℝ) :
    Annotated.value graph env 1339 = Annotated.value graph env 1324 * Annotated.value graph env 1337 := by
  simpa [Instr.value] using Annotated.value_at graph env 1339 (.mul 1324 1337)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1340 (env : ℕ → ℝ) :
    Annotated.value graph env 1340 = Annotated.value graph env 1325 * Annotated.value graph env 1337 := by
  simpa [Instr.value] using Annotated.value_at graph env 1340 (.mul 1325 1337)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1341 (env : ℕ → ℝ) :
    Annotated.value graph env 1341 = Annotated.value graph env 1331 + Annotated.value graph env 1338 := by
  simpa [Instr.value] using Annotated.value_at graph env 1341 (.add 1331 1338)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1342 (env : ℕ → ℝ) :
    Annotated.value graph env 1342 = Annotated.value graph env 1332 + Annotated.value graph env 1339 := by
  simpa [Instr.value] using Annotated.value_at graph env 1342 (.add 1332 1339)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1343 (env : ℕ → ℝ) :
    Annotated.value graph env 1343 = Annotated.value graph env 1333 + Annotated.value graph env 1340 := by
  simpa [Instr.value] using Annotated.value_at graph env 1343 (.add 1333 1340)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1344 (env : ℕ → ℝ) :
    Annotated.value graph env 1344 = Annotated.value graph env 3 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 1344 (.mul 3 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1345 (env : ℕ → ℝ) :
    Annotated.value graph env 1345 = Annotated.value graph env 1344 + Annotated.value graph env 277 := by
  simpa [Instr.value] using Annotated.value_at graph env 1345 (.add 1344 277)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1346 (env : ℕ → ℝ) :
    Annotated.value graph env 1346 = Annotated.value graph env 1344 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 1346 (.add 1344 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1347 (env : ℕ → ℝ) :
    Annotated.value graph env 1347 = Annotated.value graph env 1344 + Annotated.value graph env 280 := by
  simpa [Instr.value] using Annotated.value_at graph env 1347 (.add 1344 280)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1348 (env : ℕ → ℝ) :
    Annotated.value graph env 1348 = Annotated.value graph env 1347 * Annotated.value graph env 1345 := by
  simpa [Instr.value] using Annotated.value_at graph env 1348 (.mul 1347 1345)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1349 (env : ℕ → ℝ) :
    Annotated.value graph env 1349 = Annotated.value graph env 1348 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 1349 (.add 1348 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1350 (env : ℕ → ℝ) :
    Annotated.value graph env 1350 = Annotated.value graph env 1347 * Annotated.value graph env 1346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1350 (.mul 1347 1346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1351 (env : ℕ → ℝ) :
    Annotated.value graph env 1351 = Annotated.value graph env 1350 + Annotated.value graph env 7 := by
  simpa [Instr.value] using Annotated.value_at graph env 1351 (.add 1350 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1352 (env : ℕ → ℝ) :
    Annotated.value graph env 1352 = Annotated.value graph env 1347 * Annotated.value graph env 1349 := by
  simpa [Instr.value] using Annotated.value_at graph env 1352 (.mul 1347 1349)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1353 (env : ℕ → ℝ) :
    Annotated.value graph env 1353 = -Annotated.value graph env 1345 := by
  simpa [Instr.value] using Annotated.value_at graph env 1353 (.neg 1345)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1354 (env : ℕ → ℝ) :
    Annotated.value graph env 1354 = Annotated.value graph env 1352 + Annotated.value graph env 1353 := by
  simpa [Instr.value] using Annotated.value_at graph env 1354 (.add 1352 1353)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1355 (env : ℕ → ℝ) :
    Annotated.value graph env 1355 = Annotated.value graph env 1347 * Annotated.value graph env 1351 := by
  simpa [Instr.value] using Annotated.value_at graph env 1355 (.mul 1347 1351)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1356 (env : ℕ → ℝ) :
    Annotated.value graph env 1356 = -Annotated.value graph env 1346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1356 (.neg 1346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1357 (env : ℕ → ℝ) :
    Annotated.value graph env 1357 = Annotated.value graph env 1355 + Annotated.value graph env 1356 := by
  simpa [Instr.value] using Annotated.value_at graph env 1357 (.add 1355 1356)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1358 (env : ℕ → ℝ) :
    Annotated.value graph env 1358 = Annotated.value graph env 1347 * Annotated.value graph env 1354 := by
  simpa [Instr.value] using Annotated.value_at graph env 1358 (.mul 1347 1354)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1359 (env : ℕ → ℝ) :
    Annotated.value graph env 1359 = -Annotated.value graph env 1349 := by
  simpa [Instr.value] using Annotated.value_at graph env 1359 (.neg 1349)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1360 (env : ℕ → ℝ) :
    Annotated.value graph env 1360 = Annotated.value graph env 1358 + Annotated.value graph env 1359 := by
  simpa [Instr.value] using Annotated.value_at graph env 1360 (.add 1358 1359)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1361 (env : ℕ → ℝ) :
    Annotated.value graph env 1361 = Annotated.value graph env 1347 * Annotated.value graph env 1357 := by
  simpa [Instr.value] using Annotated.value_at graph env 1361 (.mul 1347 1357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1362 (env : ℕ → ℝ) :
    Annotated.value graph env 1362 = -Annotated.value graph env 1351 := by
  simpa [Instr.value] using Annotated.value_at graph env 1362 (.neg 1351)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1363 (env : ℕ → ℝ) :
    Annotated.value graph env 1363 = Annotated.value graph env 1361 + Annotated.value graph env 1362 := by
  simpa [Instr.value] using Annotated.value_at graph env 1363 (.add 1361 1362)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1364 (env : ℕ → ℝ) :
    Annotated.value graph env 1364 = Annotated.value graph env 1347 * Annotated.value graph env 1360 := by
  simpa [Instr.value] using Annotated.value_at graph env 1364 (.mul 1347 1360)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1365 (env : ℕ → ℝ) :
    Annotated.value graph env 1365 = -Annotated.value graph env 1354 := by
  simpa [Instr.value] using Annotated.value_at graph env 1365 (.neg 1354)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1366 (env : ℕ → ℝ) :
    Annotated.value graph env 1366 = Annotated.value graph env 1364 + Annotated.value graph env 1365 := by
  simpa [Instr.value] using Annotated.value_at graph env 1366 (.add 1364 1365)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1367 (env : ℕ → ℝ) :
    Annotated.value graph env 1367 = Annotated.value graph env 1347 * Annotated.value graph env 1363 := by
  simpa [Instr.value] using Annotated.value_at graph env 1367 (.mul 1347 1363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1368 (env : ℕ → ℝ) :
    Annotated.value graph env 1368 = -Annotated.value graph env 1357 := by
  simpa [Instr.value] using Annotated.value_at graph env 1368 (.neg 1357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1369 (env : ℕ → ℝ) :
    Annotated.value graph env 1369 = Annotated.value graph env 1367 + Annotated.value graph env 1368 := by
  simpa [Instr.value] using Annotated.value_at graph env 1369 (.add 1367 1368)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1370 (env : ℕ → ℝ) :
    Annotated.value graph env 1370 = Annotated.value graph env 1347 * Annotated.value graph env 1366 := by
  simpa [Instr.value] using Annotated.value_at graph env 1370 (.mul 1347 1366)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1371 (env : ℕ → ℝ) :
    Annotated.value graph env 1371 = -Annotated.value graph env 1360 := by
  simpa [Instr.value] using Annotated.value_at graph env 1371 (.neg 1360)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1372 (env : ℕ → ℝ) :
    Annotated.value graph env 1372 = Annotated.value graph env 1370 + Annotated.value graph env 1371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1372 (.add 1370 1371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1373 (env : ℕ → ℝ) :
    Annotated.value graph env 1373 = Annotated.value graph env 1347 * Annotated.value graph env 1369 := by
  simpa [Instr.value] using Annotated.value_at graph env 1373 (.mul 1347 1369)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1374 (env : ℕ → ℝ) :
    Annotated.value graph env 1374 = -Annotated.value graph env 1363 := by
  simpa [Instr.value] using Annotated.value_at graph env 1374 (.neg 1363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1375 (env : ℕ → ℝ) :
    Annotated.value graph env 1375 = Annotated.value graph env 1373 + Annotated.value graph env 1374 := by
  simpa [Instr.value] using Annotated.value_at graph env 1375 (.add 1373 1374)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1376 (env : ℕ → ℝ) :
    Annotated.value graph env 1376 = Annotated.value graph env 1347 * Annotated.value graph env 1372 := by
  simpa [Instr.value] using Annotated.value_at graph env 1376 (.mul 1347 1372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1377 (env : ℕ → ℝ) :
    Annotated.value graph env 1377 = -Annotated.value graph env 1366 := by
  simpa [Instr.value] using Annotated.value_at graph env 1377 (.neg 1366)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1378 (env : ℕ → ℝ) :
    Annotated.value graph env 1378 = Annotated.value graph env 1376 + Annotated.value graph env 1377 := by
  simpa [Instr.value] using Annotated.value_at graph env 1378 (.add 1376 1377)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1379 (env : ℕ → ℝ) :
    Annotated.value graph env 1379 = Annotated.value graph env 1347 * Annotated.value graph env 1375 := by
  simpa [Instr.value] using Annotated.value_at graph env 1379 (.mul 1347 1375)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1380 (env : ℕ → ℝ) :
    Annotated.value graph env 1380 = -Annotated.value graph env 1369 := by
  simpa [Instr.value] using Annotated.value_at graph env 1380 (.neg 1369)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1381 (env : ℕ → ℝ) :
    Annotated.value graph env 1381 = Annotated.value graph env 1379 + Annotated.value graph env 1380 := by
  simpa [Instr.value] using Annotated.value_at graph env 1381 (.add 1379 1380)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1382 (env : ℕ → ℝ) :
    Annotated.value graph env 1382 = Annotated.value graph env 1347 * Annotated.value graph env 1378 := by
  simpa [Instr.value] using Annotated.value_at graph env 1382 (.mul 1347 1378)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1383 (env : ℕ → ℝ) :
    Annotated.value graph env 1383 = -Annotated.value graph env 1372 := by
  simpa [Instr.value] using Annotated.value_at graph env 1383 (.neg 1372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1384 (env : ℕ → ℝ) :
    Annotated.value graph env 1384 = Annotated.value graph env 1382 + Annotated.value graph env 1383 := by
  simpa [Instr.value] using Annotated.value_at graph env 1384 (.add 1382 1383)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1385 (env : ℕ → ℝ) :
    Annotated.value graph env 1385 = Annotated.value graph env 1347 * Annotated.value graph env 1381 := by
  simpa [Instr.value] using Annotated.value_at graph env 1385 (.mul 1347 1381)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1386 (env : ℕ → ℝ) :
    Annotated.value graph env 1386 = -Annotated.value graph env 1375 := by
  simpa [Instr.value] using Annotated.value_at graph env 1386 (.neg 1375)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1387 (env : ℕ → ℝ) :
    Annotated.value graph env 1387 = Annotated.value graph env 1385 + Annotated.value graph env 1386 := by
  simpa [Instr.value] using Annotated.value_at graph env 1387 (.add 1385 1386)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1388 (env : ℕ → ℝ) :
    Annotated.value graph env 1388 = Real.sqrt (Annotated.value graph env 3) := by
  simpa [Instr.value] using Annotated.value_at graph env 1388 (.sqrt 3 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1389 (env : ℕ → ℝ) :
    Annotated.value graph env 1389 = -Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 1389 (.neg 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1390 (env : ℕ → ℝ) :
    Annotated.value graph env 1390 = Annotated.value graph env 4 + Annotated.value graph env 1389 := by
  simpa [Instr.value] using Annotated.value_at graph env 1390 (.add 4 1389)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1391 (env : ℕ → ℝ) :
    Annotated.value graph env 1391 = Real.sqrt (Annotated.value graph env 1390) := by
  simpa [Instr.value] using Annotated.value_at graph env 1391 (.sqrt 1390 8)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1392 (env : ℕ → ℝ) :
    Annotated.value graph env 1392 = Annotated.value graph env 1388 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1392 (.mul 1388 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1393 (env : ℕ → ℝ) :
    Annotated.value graph env 1393 = Annotated.value graph env 1388 * Annotated.value graph env 1345 := by
  simpa [Instr.value] using Annotated.value_at graph env 1393 (.mul 1388 1345)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1394 (env : ℕ → ℝ) :
    Annotated.value graph env 1394 = Annotated.value graph env 1388 * Annotated.value graph env 1349 := by
  simpa [Instr.value] using Annotated.value_at graph env 1394 (.mul 1388 1349)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1395 (env : ℕ → ℝ) :
    Annotated.value graph env 1395 = Annotated.value graph env 1388 * Annotated.value graph env 1354 := by
  simpa [Instr.value] using Annotated.value_at graph env 1395 (.mul 1388 1354)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1396 (env : ℕ → ℝ) :
    Annotated.value graph env 1396 = Annotated.value graph env 1388 * Annotated.value graph env 1360 := by
  simpa [Instr.value] using Annotated.value_at graph env 1396 (.mul 1388 1360)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1397 (env : ℕ → ℝ) :
    Annotated.value graph env 1397 = Annotated.value graph env 1388 * Annotated.value graph env 1366 := by
  simpa [Instr.value] using Annotated.value_at graph env 1397 (.mul 1388 1366)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1398 (env : ℕ → ℝ) :
    Annotated.value graph env 1398 = Annotated.value graph env 1388 * Annotated.value graph env 1372 := by
  simpa [Instr.value] using Annotated.value_at graph env 1398 (.mul 1388 1372)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1399 (env : ℕ → ℝ) :
    Annotated.value graph env 1399 = Annotated.value graph env 1388 * Annotated.value graph env 1378 := by
  simpa [Instr.value] using Annotated.value_at graph env 1399 (.mul 1388 1378)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1400 (env : ℕ → ℝ) :
    Annotated.value graph env 1400 = Annotated.value graph env 1388 * Annotated.value graph env 1384 := by
  simpa [Instr.value] using Annotated.value_at graph env 1400 (.mul 1388 1384)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1401 (env : ℕ → ℝ) :
    Annotated.value graph env 1401 = Annotated.value graph env 1391 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 1401 (.mul 1391 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1402 (env : ℕ → ℝ) :
    Annotated.value graph env 1402 = Annotated.value graph env 1391 * Annotated.value graph env 1346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1402 (.mul 1391 1346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1403 (env : ℕ → ℝ) :
    Annotated.value graph env 1403 = Annotated.value graph env 1391 * Annotated.value graph env 1351 := by
  simpa [Instr.value] using Annotated.value_at graph env 1403 (.mul 1391 1351)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1404 (env : ℕ → ℝ) :
    Annotated.value graph env 1404 = Annotated.value graph env 1391 * Annotated.value graph env 1357 := by
  simpa [Instr.value] using Annotated.value_at graph env 1404 (.mul 1391 1357)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1405 (env : ℕ → ℝ) :
    Annotated.value graph env 1405 = Annotated.value graph env 1391 * Annotated.value graph env 1363 := by
  simpa [Instr.value] using Annotated.value_at graph env 1405 (.mul 1391 1363)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1406 (env : ℕ → ℝ) :
    Annotated.value graph env 1406 = Annotated.value graph env 1391 * Annotated.value graph env 1369 := by
  simpa [Instr.value] using Annotated.value_at graph env 1406 (.mul 1391 1369)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1407 (env : ℕ → ℝ) :
    Annotated.value graph env 1407 = Annotated.value graph env 1391 * Annotated.value graph env 1375 := by
  simpa [Instr.value] using Annotated.value_at graph env 1407 (.mul 1391 1375)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1408 (env : ℕ → ℝ) :
    Annotated.value graph env 1408 = Annotated.value graph env 1391 * Annotated.value graph env 1381 := by
  simpa [Instr.value] using Annotated.value_at graph env 1408 (.mul 1391 1381)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1409 (env : ℕ → ℝ) :
    Annotated.value graph env 1409 = Annotated.value graph env 1391 * Annotated.value graph env 1387 := by
  simpa [Instr.value] using Annotated.value_at graph env 1409 (.mul 1391 1387)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1410 (env : ℕ → ℝ) :
    Annotated.value graph env 1410 = Annotated.value graph env 1392 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1410 (.mul 1392 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1411 (env : ℕ → ℝ) :
    Annotated.value graph env 1411 = Annotated.value graph env 4 * Annotated.value graph env 1410 := by
  simpa [Instr.value] using Annotated.value_at graph env 1411 (.mul 4 1410)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1412 (env : ℕ → ℝ) :
    Annotated.value graph env 1412 = Annotated.value graph env 1411 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1412 (.add 1411 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1413 (env : ℕ → ℝ) :
    Annotated.value graph env 1413 = Annotated.value graph env 5 * Annotated.value graph env 1410 := by
  simpa [Instr.value] using Annotated.value_at graph env 1413 (.mul 5 1410)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1414 (env : ℕ → ℝ) :
    Annotated.value graph env 1414 = Annotated.value graph env 348 + Annotated.value graph env 1413 := by
  simpa [Instr.value] using Annotated.value_at graph env 1414 (.add 348 1413)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1415 (env : ℕ → ℝ) :
    Annotated.value graph env 1415 = Annotated.value graph env 5 + Annotated.value graph env 1412 := by
  simpa [Instr.value] using Annotated.value_at graph env 1415 (.add 5 1412)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1416 (env : ℕ → ℝ) :
    Annotated.value graph env 1416 = Annotated.value graph env 5 + Annotated.value graph env 1414 := by
  simpa [Instr.value] using Annotated.value_at graph env 1416 (.add 5 1414)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1417 (env : ℕ → ℝ) :
    Annotated.value graph env 1417 = Annotated.value graph env 1401 * Annotated.value graph env 353 := by
  simpa [Instr.value] using Annotated.value_at graph env 1417 (.mul 1401 353)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1418 (env : ℕ → ℝ) :
    Annotated.value graph env 1418 = Annotated.value graph env 4 * Annotated.value graph env 1417 := by
  simpa [Instr.value] using Annotated.value_at graph env 1418 (.mul 4 1417)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1419 (env : ℕ → ℝ) :
    Annotated.value graph env 1419 = Annotated.value graph env 1418 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1419 (.add 1418 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1420 (env : ℕ → ℝ) :
    Annotated.value graph env 1420 = Annotated.value graph env 5 * Annotated.value graph env 1417 := by
  simpa [Instr.value] using Annotated.value_at graph env 1420 (.mul 5 1417)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1421 (env : ℕ → ℝ) :
    Annotated.value graph env 1421 = Annotated.value graph env 348 + Annotated.value graph env 1420 := by
  simpa [Instr.value] using Annotated.value_at graph env 1421 (.add 348 1420)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1422 (env : ℕ → ℝ) :
    Annotated.value graph env 1422 = Annotated.value graph env 5 + Annotated.value graph env 1419 := by
  simpa [Instr.value] using Annotated.value_at graph env 1422 (.add 5 1419)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1423 (env : ℕ → ℝ) :
    Annotated.value graph env 1423 = Annotated.value graph env 5 + Annotated.value graph env 1421 := by
  simpa [Instr.value] using Annotated.value_at graph env 1423 (.add 5 1421)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1424 (env : ℕ → ℝ) :
    Annotated.value graph env 1424 = Annotated.value graph env 1393 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1424 (.mul 1393 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1425 (env : ℕ → ℝ) :
    Annotated.value graph env 1425 = Annotated.value graph env 25 * Annotated.value graph env 1424 := by
  simpa [Instr.value] using Annotated.value_at graph env 1425 (.mul 25 1424)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1426 (env : ℕ → ℝ) :
    Annotated.value graph env 1426 = Annotated.value graph env 1425 + Annotated.value graph env 364 := by
  simpa [Instr.value] using Annotated.value_at graph env 1426 (.add 1425 364)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1427 (env : ℕ → ℝ) :
    Annotated.value graph env 1427 = Annotated.value graph env 28 * Annotated.value graph env 1424 := by
  simpa [Instr.value] using Annotated.value_at graph env 1427 (.mul 28 1424)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1428 (env : ℕ → ℝ) :
    Annotated.value graph env 1428 = Annotated.value graph env 366 + Annotated.value graph env 1427 := by
  simpa [Instr.value] using Annotated.value_at graph env 1428 (.add 366 1427)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1429 (env : ℕ → ℝ) :
    Annotated.value graph env 1429 = Annotated.value graph env 1415 + Annotated.value graph env 1426 := by
  simpa [Instr.value] using Annotated.value_at graph env 1429 (.add 1415 1426)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1430 (env : ℕ → ℝ) :
    Annotated.value graph env 1430 = Annotated.value graph env 1416 + Annotated.value graph env 1428 := by
  simpa [Instr.value] using Annotated.value_at graph env 1430 (.add 1416 1428)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1431 (env : ℕ → ℝ) :
    Annotated.value graph env 1431 = Annotated.value graph env 1402 * Annotated.value graph env 371 := by
  simpa [Instr.value] using Annotated.value_at graph env 1431 (.mul 1402 371)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1432 (env : ℕ → ℝ) :
    Annotated.value graph env 1432 = Annotated.value graph env 25 * Annotated.value graph env 1431 := by
  simpa [Instr.value] using Annotated.value_at graph env 1432 (.mul 25 1431)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1433 (env : ℕ → ℝ) :
    Annotated.value graph env 1433 = Annotated.value graph env 1432 + Annotated.value graph env 364 := by
  simpa [Instr.value] using Annotated.value_at graph env 1433 (.add 1432 364)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1434 (env : ℕ → ℝ) :
    Annotated.value graph env 1434 = Annotated.value graph env 28 * Annotated.value graph env 1431 := by
  simpa [Instr.value] using Annotated.value_at graph env 1434 (.mul 28 1431)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1435 (env : ℕ → ℝ) :
    Annotated.value graph env 1435 = Annotated.value graph env 366 + Annotated.value graph env 1434 := by
  simpa [Instr.value] using Annotated.value_at graph env 1435 (.add 366 1434)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1436 (env : ℕ → ℝ) :
    Annotated.value graph env 1436 = Annotated.value graph env 1422 + Annotated.value graph env 1433 := by
  simpa [Instr.value] using Annotated.value_at graph env 1436 (.add 1422 1433)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1437 (env : ℕ → ℝ) :
    Annotated.value graph env 1437 = Annotated.value graph env 1423 + Annotated.value graph env 1435 := by
  simpa [Instr.value] using Annotated.value_at graph env 1437 (.add 1423 1435)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1438 (env : ℕ → ℝ) :
    Annotated.value graph env 1438 = Annotated.value graph env 1394 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1438 (.mul 1394 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1439 (env : ℕ → ℝ) :
    Annotated.value graph env 1439 = Annotated.value graph env 39 * Annotated.value graph env 1438 := by
  simpa [Instr.value] using Annotated.value_at graph env 1439 (.mul 39 1438)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1440 (env : ℕ → ℝ) :
    Annotated.value graph env 1440 = Annotated.value graph env 1439 + Annotated.value graph env 382 := by
  simpa [Instr.value] using Annotated.value_at graph env 1440 (.add 1439 382)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1441 (env : ℕ → ℝ) :
    Annotated.value graph env 1441 = Annotated.value graph env 42 * Annotated.value graph env 1438 := by
  simpa [Instr.value] using Annotated.value_at graph env 1441 (.mul 42 1438)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1442 (env : ℕ → ℝ) :
    Annotated.value graph env 1442 = Annotated.value graph env 384 + Annotated.value graph env 1441 := by
  simpa [Instr.value] using Annotated.value_at graph env 1442 (.add 384 1441)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1443 (env : ℕ → ℝ) :
    Annotated.value graph env 1443 = Annotated.value graph env 1429 + Annotated.value graph env 1440 := by
  simpa [Instr.value] using Annotated.value_at graph env 1443 (.add 1429 1440)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1444 (env : ℕ → ℝ) :
    Annotated.value graph env 1444 = Annotated.value graph env 1430 + Annotated.value graph env 1442 := by
  simpa [Instr.value] using Annotated.value_at graph env 1444 (.add 1430 1442)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1445 (env : ℕ → ℝ) :
    Annotated.value graph env 1445 = Annotated.value graph env 1403 * Annotated.value graph env 389 := by
  simpa [Instr.value] using Annotated.value_at graph env 1445 (.mul 1403 389)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1446 (env : ℕ → ℝ) :
    Annotated.value graph env 1446 = Annotated.value graph env 39 * Annotated.value graph env 1445 := by
  simpa [Instr.value] using Annotated.value_at graph env 1446 (.mul 39 1445)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1447 (env : ℕ → ℝ) :
    Annotated.value graph env 1447 = Annotated.value graph env 1446 + Annotated.value graph env 382 := by
  simpa [Instr.value] using Annotated.value_at graph env 1447 (.add 1446 382)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1448 (env : ℕ → ℝ) :
    Annotated.value graph env 1448 = Annotated.value graph env 42 * Annotated.value graph env 1445 := by
  simpa [Instr.value] using Annotated.value_at graph env 1448 (.mul 42 1445)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1449 (env : ℕ → ℝ) :
    Annotated.value graph env 1449 = Annotated.value graph env 384 + Annotated.value graph env 1448 := by
  simpa [Instr.value] using Annotated.value_at graph env 1449 (.add 384 1448)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1450 (env : ℕ → ℝ) :
    Annotated.value graph env 1450 = Annotated.value graph env 1436 + Annotated.value graph env 1447 := by
  simpa [Instr.value] using Annotated.value_at graph env 1450 (.add 1436 1447)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1451 (env : ℕ → ℝ) :
    Annotated.value graph env 1451 = Annotated.value graph env 1437 + Annotated.value graph env 1449 := by
  simpa [Instr.value] using Annotated.value_at graph env 1451 (.add 1437 1449)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1452 (env : ℕ → ℝ) :
    Annotated.value graph env 1452 = Annotated.value graph env 1395 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1452 (.mul 1395 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1453 (env : ℕ → ℝ) :
    Annotated.value graph env 1453 = Annotated.value graph env 60 * Annotated.value graph env 1452 := by
  simpa [Instr.value] using Annotated.value_at graph env 1453 (.mul 60 1452)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1454 (env : ℕ → ℝ) :
    Annotated.value graph env 1454 = Annotated.value graph env 1453 + Annotated.value graph env 400 := by
  simpa [Instr.value] using Annotated.value_at graph env 1454 (.add 1453 400)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1455 (env : ℕ → ℝ) :
    Annotated.value graph env 1455 = Annotated.value graph env 63 * Annotated.value graph env 1452 := by
  simpa [Instr.value] using Annotated.value_at graph env 1455 (.mul 63 1452)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1456 (env : ℕ → ℝ) :
    Annotated.value graph env 1456 = Annotated.value graph env 402 + Annotated.value graph env 1455 := by
  simpa [Instr.value] using Annotated.value_at graph env 1456 (.add 402 1455)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1457 (env : ℕ → ℝ) :
    Annotated.value graph env 1457 = Annotated.value graph env 1443 + Annotated.value graph env 1454 := by
  simpa [Instr.value] using Annotated.value_at graph env 1457 (.add 1443 1454)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1458 (env : ℕ → ℝ) :
    Annotated.value graph env 1458 = Annotated.value graph env 1444 + Annotated.value graph env 1456 := by
  simpa [Instr.value] using Annotated.value_at graph env 1458 (.add 1444 1456)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1459 (env : ℕ → ℝ) :
    Annotated.value graph env 1459 = Annotated.value graph env 1404 * Annotated.value graph env 407 := by
  simpa [Instr.value] using Annotated.value_at graph env 1459 (.mul 1404 407)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1460 (env : ℕ → ℝ) :
    Annotated.value graph env 1460 = Annotated.value graph env 60 * Annotated.value graph env 1459 := by
  simpa [Instr.value] using Annotated.value_at graph env 1460 (.mul 60 1459)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1461 (env : ℕ → ℝ) :
    Annotated.value graph env 1461 = Annotated.value graph env 1460 + Annotated.value graph env 400 := by
  simpa [Instr.value] using Annotated.value_at graph env 1461 (.add 1460 400)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1462 (env : ℕ → ℝ) :
    Annotated.value graph env 1462 = Annotated.value graph env 63 * Annotated.value graph env 1459 := by
  simpa [Instr.value] using Annotated.value_at graph env 1462 (.mul 63 1459)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1463 (env : ℕ → ℝ) :
    Annotated.value graph env 1463 = Annotated.value graph env 402 + Annotated.value graph env 1462 := by
  simpa [Instr.value] using Annotated.value_at graph env 1463 (.add 402 1462)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1464 (env : ℕ → ℝ) :
    Annotated.value graph env 1464 = Annotated.value graph env 1450 + Annotated.value graph env 1461 := by
  simpa [Instr.value] using Annotated.value_at graph env 1464 (.add 1450 1461)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1465 (env : ℕ → ℝ) :
    Annotated.value graph env 1465 = Annotated.value graph env 1451 + Annotated.value graph env 1463 := by
  simpa [Instr.value] using Annotated.value_at graph env 1465 (.add 1451 1463)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1466 (env : ℕ → ℝ) :
    Annotated.value graph env 1466 = Annotated.value graph env 1396 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1466 (.mul 1396 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1467 (env : ℕ → ℝ) :
    Annotated.value graph env 1467 = Annotated.value graph env 88 * Annotated.value graph env 1466 := by
  simpa [Instr.value] using Annotated.value_at graph env 1467 (.mul 88 1466)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1468 (env : ℕ → ℝ) :
    Annotated.value graph env 1468 = Annotated.value graph env 1467 + Annotated.value graph env 418 := by
  simpa [Instr.value] using Annotated.value_at graph env 1468 (.add 1467 418)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1469 (env : ℕ → ℝ) :
    Annotated.value graph env 1469 = Annotated.value graph env 91 * Annotated.value graph env 1466 := by
  simpa [Instr.value] using Annotated.value_at graph env 1469 (.mul 91 1466)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1470 (env : ℕ → ℝ) :
    Annotated.value graph env 1470 = Annotated.value graph env 420 + Annotated.value graph env 1469 := by
  simpa [Instr.value] using Annotated.value_at graph env 1470 (.add 420 1469)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1471 (env : ℕ → ℝ) :
    Annotated.value graph env 1471 = Annotated.value graph env 1457 + Annotated.value graph env 1468 := by
  simpa [Instr.value] using Annotated.value_at graph env 1471 (.add 1457 1468)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1472 (env : ℕ → ℝ) :
    Annotated.value graph env 1472 = Annotated.value graph env 1458 + Annotated.value graph env 1470 := by
  simpa [Instr.value] using Annotated.value_at graph env 1472 (.add 1458 1470)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1473 (env : ℕ → ℝ) :
    Annotated.value graph env 1473 = Annotated.value graph env 1405 * Annotated.value graph env 425 := by
  simpa [Instr.value] using Annotated.value_at graph env 1473 (.mul 1405 425)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1474 (env : ℕ → ℝ) :
    Annotated.value graph env 1474 = Annotated.value graph env 88 * Annotated.value graph env 1473 := by
  simpa [Instr.value] using Annotated.value_at graph env 1474 (.mul 88 1473)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1475 (env : ℕ → ℝ) :
    Annotated.value graph env 1475 = Annotated.value graph env 1474 + Annotated.value graph env 418 := by
  simpa [Instr.value] using Annotated.value_at graph env 1475 (.add 1474 418)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1476 (env : ℕ → ℝ) :
    Annotated.value graph env 1476 = Annotated.value graph env 91 * Annotated.value graph env 1473 := by
  simpa [Instr.value] using Annotated.value_at graph env 1476 (.mul 91 1473)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1477 (env : ℕ → ℝ) :
    Annotated.value graph env 1477 = Annotated.value graph env 420 + Annotated.value graph env 1476 := by
  simpa [Instr.value] using Annotated.value_at graph env 1477 (.add 420 1476)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1478 (env : ℕ → ℝ) :
    Annotated.value graph env 1478 = Annotated.value graph env 1464 + Annotated.value graph env 1475 := by
  simpa [Instr.value] using Annotated.value_at graph env 1478 (.add 1464 1475)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1479 (env : ℕ → ℝ) :
    Annotated.value graph env 1479 = Annotated.value graph env 1465 + Annotated.value graph env 1477 := by
  simpa [Instr.value] using Annotated.value_at graph env 1479 (.add 1465 1477)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1480 (env : ℕ → ℝ) :
    Annotated.value graph env 1480 = Annotated.value graph env 1397 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1480 (.mul 1397 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1481 (env : ℕ → ℝ) :
    Annotated.value graph env 1481 = Annotated.value graph env 123 * Annotated.value graph env 1480 := by
  simpa [Instr.value] using Annotated.value_at graph env 1481 (.mul 123 1480)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1482 (env : ℕ → ℝ) :
    Annotated.value graph env 1482 = Annotated.value graph env 1481 + Annotated.value graph env 436 := by
  simpa [Instr.value] using Annotated.value_at graph env 1482 (.add 1481 436)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1483 (env : ℕ → ℝ) :
    Annotated.value graph env 1483 = Annotated.value graph env 126 * Annotated.value graph env 1480 := by
  simpa [Instr.value] using Annotated.value_at graph env 1483 (.mul 126 1480)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1484 (env : ℕ → ℝ) :
    Annotated.value graph env 1484 = Annotated.value graph env 438 + Annotated.value graph env 1483 := by
  simpa [Instr.value] using Annotated.value_at graph env 1484 (.add 438 1483)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1485 (env : ℕ → ℝ) :
    Annotated.value graph env 1485 = Annotated.value graph env 1471 + Annotated.value graph env 1482 := by
  simpa [Instr.value] using Annotated.value_at graph env 1485 (.add 1471 1482)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1486 (env : ℕ → ℝ) :
    Annotated.value graph env 1486 = Annotated.value graph env 1472 + Annotated.value graph env 1484 := by
  simpa [Instr.value] using Annotated.value_at graph env 1486 (.add 1472 1484)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1487 (env : ℕ → ℝ) :
    Annotated.value graph env 1487 = Annotated.value graph env 1406 * Annotated.value graph env 443 := by
  simpa [Instr.value] using Annotated.value_at graph env 1487 (.mul 1406 443)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1488 (env : ℕ → ℝ) :
    Annotated.value graph env 1488 = Annotated.value graph env 123 * Annotated.value graph env 1487 := by
  simpa [Instr.value] using Annotated.value_at graph env 1488 (.mul 123 1487)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1489 (env : ℕ → ℝ) :
    Annotated.value graph env 1489 = Annotated.value graph env 1488 + Annotated.value graph env 436 := by
  simpa [Instr.value] using Annotated.value_at graph env 1489 (.add 1488 436)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1490 (env : ℕ → ℝ) :
    Annotated.value graph env 1490 = Annotated.value graph env 126 * Annotated.value graph env 1487 := by
  simpa [Instr.value] using Annotated.value_at graph env 1490 (.mul 126 1487)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1491 (env : ℕ → ℝ) :
    Annotated.value graph env 1491 = Annotated.value graph env 438 + Annotated.value graph env 1490 := by
  simpa [Instr.value] using Annotated.value_at graph env 1491 (.add 438 1490)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1492 (env : ℕ → ℝ) :
    Annotated.value graph env 1492 = Annotated.value graph env 1478 + Annotated.value graph env 1489 := by
  simpa [Instr.value] using Annotated.value_at graph env 1492 (.add 1478 1489)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1493 (env : ℕ → ℝ) :
    Annotated.value graph env 1493 = Annotated.value graph env 1479 + Annotated.value graph env 1491 := by
  simpa [Instr.value] using Annotated.value_at graph env 1493 (.add 1479 1491)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1494 (env : ℕ → ℝ) :
    Annotated.value graph env 1494 = Annotated.value graph env 1398 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1494 (.mul 1398 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1495 (env : ℕ → ℝ) :
    Annotated.value graph env 1495 = Annotated.value graph env 165 * Annotated.value graph env 1494 := by
  simpa [Instr.value] using Annotated.value_at graph env 1495 (.mul 165 1494)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1496 (env : ℕ → ℝ) :
    Annotated.value graph env 1496 = Annotated.value graph env 1495 + Annotated.value graph env 454 := by
  simpa [Instr.value] using Annotated.value_at graph env 1496 (.add 1495 454)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1497 (env : ℕ → ℝ) :
    Annotated.value graph env 1497 = Annotated.value graph env 168 * Annotated.value graph env 1494 := by
  simpa [Instr.value] using Annotated.value_at graph env 1497 (.mul 168 1494)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1498 (env : ℕ → ℝ) :
    Annotated.value graph env 1498 = Annotated.value graph env 456 + Annotated.value graph env 1497 := by
  simpa [Instr.value] using Annotated.value_at graph env 1498 (.add 456 1497)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1499 (env : ℕ → ℝ) :
    Annotated.value graph env 1499 = Annotated.value graph env 1485 + Annotated.value graph env 1496 := by
  simpa [Instr.value] using Annotated.value_at graph env 1499 (.add 1485 1496)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1500 (env : ℕ → ℝ) :
    Annotated.value graph env 1500 = Annotated.value graph env 1486 + Annotated.value graph env 1498 := by
  simpa [Instr.value] using Annotated.value_at graph env 1500 (.add 1486 1498)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1501 (env : ℕ → ℝ) :
    Annotated.value graph env 1501 = Annotated.value graph env 1407 * Annotated.value graph env 461 := by
  simpa [Instr.value] using Annotated.value_at graph env 1501 (.mul 1407 461)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1502 (env : ℕ → ℝ) :
    Annotated.value graph env 1502 = Annotated.value graph env 165 * Annotated.value graph env 1501 := by
  simpa [Instr.value] using Annotated.value_at graph env 1502 (.mul 165 1501)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1503 (env : ℕ → ℝ) :
    Annotated.value graph env 1503 = Annotated.value graph env 1502 + Annotated.value graph env 454 := by
  simpa [Instr.value] using Annotated.value_at graph env 1503 (.add 1502 454)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1504 (env : ℕ → ℝ) :
    Annotated.value graph env 1504 = Annotated.value graph env 168 * Annotated.value graph env 1501 := by
  simpa [Instr.value] using Annotated.value_at graph env 1504 (.mul 168 1501)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1505 (env : ℕ → ℝ) :
    Annotated.value graph env 1505 = Annotated.value graph env 456 + Annotated.value graph env 1504 := by
  simpa [Instr.value] using Annotated.value_at graph env 1505 (.add 456 1504)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1506 (env : ℕ → ℝ) :
    Annotated.value graph env 1506 = Annotated.value graph env 1492 + Annotated.value graph env 1503 := by
  simpa [Instr.value] using Annotated.value_at graph env 1506 (.add 1492 1503)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1507 (env : ℕ → ℝ) :
    Annotated.value graph env 1507 = Annotated.value graph env 1493 + Annotated.value graph env 1505 := by
  simpa [Instr.value] using Annotated.value_at graph env 1507 (.add 1493 1505)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1508 (env : ℕ → ℝ) :
    Annotated.value graph env 1508 = Annotated.value graph env 1399 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1508 (.mul 1399 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1509 (env : ℕ → ℝ) :
    Annotated.value graph env 1509 = Annotated.value graph env 214 * Annotated.value graph env 1508 := by
  simpa [Instr.value] using Annotated.value_at graph env 1509 (.mul 214 1508)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1510 (env : ℕ → ℝ) :
    Annotated.value graph env 1510 = Annotated.value graph env 1509 + Annotated.value graph env 472 := by
  simpa [Instr.value] using Annotated.value_at graph env 1510 (.add 1509 472)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1511 (env : ℕ → ℝ) :
    Annotated.value graph env 1511 = Annotated.value graph env 217 * Annotated.value graph env 1508 := by
  simpa [Instr.value] using Annotated.value_at graph env 1511 (.mul 217 1508)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1512 (env : ℕ → ℝ) :
    Annotated.value graph env 1512 = Annotated.value graph env 474 + Annotated.value graph env 1511 := by
  simpa [Instr.value] using Annotated.value_at graph env 1512 (.add 474 1511)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1513 (env : ℕ → ℝ) :
    Annotated.value graph env 1513 = Annotated.value graph env 1499 + Annotated.value graph env 1510 := by
  simpa [Instr.value] using Annotated.value_at graph env 1513 (.add 1499 1510)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1514 (env : ℕ → ℝ) :
    Annotated.value graph env 1514 = Annotated.value graph env 1500 + Annotated.value graph env 1512 := by
  simpa [Instr.value] using Annotated.value_at graph env 1514 (.add 1500 1512)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1515 (env : ℕ → ℝ) :
    Annotated.value graph env 1515 = Annotated.value graph env 1408 * Annotated.value graph env 479 := by
  simpa [Instr.value] using Annotated.value_at graph env 1515 (.mul 1408 479)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1516 (env : ℕ → ℝ) :
    Annotated.value graph env 1516 = Annotated.value graph env 214 * Annotated.value graph env 1515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1516 (.mul 214 1515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1517 (env : ℕ → ℝ) :
    Annotated.value graph env 1517 = Annotated.value graph env 1516 + Annotated.value graph env 472 := by
  simpa [Instr.value] using Annotated.value_at graph env 1517 (.add 1516 472)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1518 (env : ℕ → ℝ) :
    Annotated.value graph env 1518 = Annotated.value graph env 217 * Annotated.value graph env 1515 := by
  simpa [Instr.value] using Annotated.value_at graph env 1518 (.mul 217 1515)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1519 (env : ℕ → ℝ) :
    Annotated.value graph env 1519 = Annotated.value graph env 474 + Annotated.value graph env 1518 := by
  simpa [Instr.value] using Annotated.value_at graph env 1519 (.add 474 1518)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1520 (env : ℕ → ℝ) :
    Annotated.value graph env 1520 = Annotated.value graph env 1506 + Annotated.value graph env 1517 := by
  simpa [Instr.value] using Annotated.value_at graph env 1520 (.add 1506 1517)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1521 (env : ℕ → ℝ) :
    Annotated.value graph env 1521 = Annotated.value graph env 1507 + Annotated.value graph env 1519 := by
  simpa [Instr.value] using Annotated.value_at graph env 1521 (.add 1507 1519)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1522 (env : ℕ → ℝ) :
    Annotated.value graph env 1522 = Annotated.value graph env 1400 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1522 (.mul 1400 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1523 (env : ℕ → ℝ) :
    Annotated.value graph env 1523 = Annotated.value graph env 270 * Annotated.value graph env 1522 := by
  simpa [Instr.value] using Annotated.value_at graph env 1523 (.mul 270 1522)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1524 (env : ℕ → ℝ) :
    Annotated.value graph env 1524 = Annotated.value graph env 1523 + Annotated.value graph env 490 := by
  simpa [Instr.value] using Annotated.value_at graph env 1524 (.add 1523 490)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1525 (env : ℕ → ℝ) :
    Annotated.value graph env 1525 = Annotated.value graph env 273 * Annotated.value graph env 1522 := by
  simpa [Instr.value] using Annotated.value_at graph env 1525 (.mul 273 1522)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1526 (env : ℕ → ℝ) :
    Annotated.value graph env 1526 = Annotated.value graph env 492 + Annotated.value graph env 1525 := by
  simpa [Instr.value] using Annotated.value_at graph env 1526 (.add 492 1525)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1527 (env : ℕ → ℝ) :
    Annotated.value graph env 1527 = Annotated.value graph env 1513 + Annotated.value graph env 1524 := by
  simpa [Instr.value] using Annotated.value_at graph env 1527 (.add 1513 1524)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1528 (env : ℕ → ℝ) :
    Annotated.value graph env 1528 = Annotated.value graph env 1514 + Annotated.value graph env 1526 := by
  simpa [Instr.value] using Annotated.value_at graph env 1528 (.add 1514 1526)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1529 (env : ℕ → ℝ) :
    Annotated.value graph env 1529 = Annotated.value graph env 1409 * Annotated.value graph env 497 := by
  simpa [Instr.value] using Annotated.value_at graph env 1529 (.mul 1409 497)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1530 (env : ℕ → ℝ) :
    Annotated.value graph env 1530 = Annotated.value graph env 270 * Annotated.value graph env 1529 := by
  simpa [Instr.value] using Annotated.value_at graph env 1530 (.mul 270 1529)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1531 (env : ℕ → ℝ) :
    Annotated.value graph env 1531 = Annotated.value graph env 1530 + Annotated.value graph env 490 := by
  simpa [Instr.value] using Annotated.value_at graph env 1531 (.add 1530 490)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1532 (env : ℕ → ℝ) :
    Annotated.value graph env 1532 = Annotated.value graph env 273 * Annotated.value graph env 1529 := by
  simpa [Instr.value] using Annotated.value_at graph env 1532 (.mul 273 1529)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1533 (env : ℕ → ℝ) :
    Annotated.value graph env 1533 = Annotated.value graph env 492 + Annotated.value graph env 1532 := by
  simpa [Instr.value] using Annotated.value_at graph env 1533 (.add 492 1532)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1534 (env : ℕ → ℝ) :
    Annotated.value graph env 1534 = Annotated.value graph env 1520 + Annotated.value graph env 1531 := by
  simpa [Instr.value] using Annotated.value_at graph env 1534 (.add 1520 1531)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1535 (env : ℕ → ℝ) :
    Annotated.value graph env 1535 = Annotated.value graph env 1521 + Annotated.value graph env 1533 := by
  simpa [Instr.value] using Annotated.value_at graph env 1535 (.add 1521 1533)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1536 (env : ℕ → ℝ) :
    Annotated.value graph env 1536 = env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 1536 (.input 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1537 (env : ℕ → ℝ) :
    Annotated.value graph env 1537 = Annotated.value graph env 1527 + Annotated.value graph env 1536 := by
  simpa [Instr.value] using Annotated.value_at graph env 1537 (.add 1527 1536)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1538 (env : ℕ → ℝ) :
    Annotated.value graph env 1538 = env 19 := by
  simpa [Instr.value] using Annotated.value_at graph env 1538 (.input 19)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1539 (env : ℕ → ℝ) :
    Annotated.value graph env 1539 = Annotated.value graph env 1528 + Annotated.value graph env 1538 := by
  simpa [Instr.value] using Annotated.value_at graph env 1539 (.add 1528 1538)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1540 (env : ℕ → ℝ) :
    Annotated.value graph env 1540 = env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 1540 (.input 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1541 (env : ℕ → ℝ) :
    Annotated.value graph env 1541 = Annotated.value graph env 1534 + Annotated.value graph env 1540 := by
  simpa [Instr.value] using Annotated.value_at graph env 1541 (.add 1534 1540)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1542 (env : ℕ → ℝ) :
    Annotated.value graph env 1542 = env 21 := by
  simpa [Instr.value] using Annotated.value_at graph env 1542 (.input 21)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1543 (env : ℕ → ℝ) :
    Annotated.value graph env 1543 = Annotated.value graph env 1535 + Annotated.value graph env 1542 := by
  simpa [Instr.value] using Annotated.value_at graph env 1543 (.add 1535 1542)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1544 (env : ℕ → ℝ) :
    Annotated.value graph env 1544 = Annotated.value graph env 1424 * Annotated.value graph env 568 := by
  simpa [Instr.value] using Annotated.value_at graph env 1544 (.mul 1424 568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1545 (env : ℕ → ℝ) :
    Annotated.value graph env 1545 = Annotated.value graph env 4 * Annotated.value graph env 1544 := by
  simpa [Instr.value] using Annotated.value_at graph env 1545 (.mul 4 1544)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1546 (env : ℕ → ℝ) :
    Annotated.value graph env 1546 = Annotated.value graph env 1545 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1546 (.add 1545 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1547 (env : ℕ → ℝ) :
    Annotated.value graph env 1547 = Annotated.value graph env 5 * Annotated.value graph env 1544 := by
  simpa [Instr.value] using Annotated.value_at graph env 1547 (.mul 5 1544)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1548 (env : ℕ → ℝ) :
    Annotated.value graph env 1548 = Annotated.value graph env 348 + Annotated.value graph env 1547 := by
  simpa [Instr.value] using Annotated.value_at graph env 1548 (.add 348 1547)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1549 (env : ℕ → ℝ) :
    Annotated.value graph env 1549 = Annotated.value graph env 5 + Annotated.value graph env 1546 := by
  simpa [Instr.value] using Annotated.value_at graph env 1549 (.add 5 1546)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1550 (env : ℕ → ℝ) :
    Annotated.value graph env 1550 = Annotated.value graph env 5 + Annotated.value graph env 1548 := by
  simpa [Instr.value] using Annotated.value_at graph env 1550 (.add 5 1548)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1551 (env : ℕ → ℝ) :
    Annotated.value graph env 1551 = Annotated.value graph env 1402 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1551 (.mul 1402 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1552 (env : ℕ → ℝ) :
    Annotated.value graph env 1552 = Annotated.value graph env 1551 * Annotated.value graph env 568 := by
  simpa [Instr.value] using Annotated.value_at graph env 1552 (.mul 1551 568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1553 (env : ℕ → ℝ) :
    Annotated.value graph env 1553 = Annotated.value graph env 4 * Annotated.value graph env 1552 := by
  simpa [Instr.value] using Annotated.value_at graph env 1553 (.mul 4 1552)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1554 (env : ℕ → ℝ) :
    Annotated.value graph env 1554 = Annotated.value graph env 1553 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1554 (.add 1553 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1555 (env : ℕ → ℝ) :
    Annotated.value graph env 1555 = Annotated.value graph env 5 * Annotated.value graph env 1552 := by
  simpa [Instr.value] using Annotated.value_at graph env 1555 (.mul 5 1552)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1556 (env : ℕ → ℝ) :
    Annotated.value graph env 1556 = Annotated.value graph env 348 + Annotated.value graph env 1555 := by
  simpa [Instr.value] using Annotated.value_at graph env 1556 (.add 348 1555)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1557 (env : ℕ → ℝ) :
    Annotated.value graph env 1557 = Annotated.value graph env 5 + Annotated.value graph env 1554 := by
  simpa [Instr.value] using Annotated.value_at graph env 1557 (.add 5 1554)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1558 (env : ℕ → ℝ) :
    Annotated.value graph env 1558 = Annotated.value graph env 5 + Annotated.value graph env 1556 := by
  simpa [Instr.value] using Annotated.value_at graph env 1558 (.add 5 1556)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1559 (env : ℕ → ℝ) :
    Annotated.value graph env 1559 = Annotated.value graph env 1431 * Annotated.value graph env 568 := by
  simpa [Instr.value] using Annotated.value_at graph env 1559 (.mul 1431 568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1560 (env : ℕ → ℝ) :
    Annotated.value graph env 1560 = Annotated.value graph env 4 * Annotated.value graph env 1559 := by
  simpa [Instr.value] using Annotated.value_at graph env 1560 (.mul 4 1559)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1561 (env : ℕ → ℝ) :
    Annotated.value graph env 1561 = Annotated.value graph env 1560 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1561 (.add 1560 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1562 (env : ℕ → ℝ) :
    Annotated.value graph env 1562 = Annotated.value graph env 5 * Annotated.value graph env 1559 := by
  simpa [Instr.value] using Annotated.value_at graph env 1562 (.mul 5 1559)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1563 (env : ℕ → ℝ) :
    Annotated.value graph env 1563 = Annotated.value graph env 348 + Annotated.value graph env 1562 := by
  simpa [Instr.value] using Annotated.value_at graph env 1563 (.add 348 1562)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1564 (env : ℕ → ℝ) :
    Annotated.value graph env 1564 = Annotated.value graph env 5 + Annotated.value graph env 1561 := by
  simpa [Instr.value] using Annotated.value_at graph env 1564 (.add 5 1561)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1565 (env : ℕ → ℝ) :
    Annotated.value graph env 1565 = Annotated.value graph env 5 + Annotated.value graph env 1563 := by
  simpa [Instr.value] using Annotated.value_at graph env 1565 (.add 5 1563)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1566 (env : ℕ → ℝ) :
    Annotated.value graph env 1566 = Annotated.value graph env 1393 * Annotated.value graph env 591 := by
  simpa [Instr.value] using Annotated.value_at graph env 1566 (.mul 1393 591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1567 (env : ℕ → ℝ) :
    Annotated.value graph env 1567 = Annotated.value graph env 1566 * Annotated.value graph env 568 := by
  simpa [Instr.value] using Annotated.value_at graph env 1567 (.mul 1566 568)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1568 (env : ℕ → ℝ) :
    Annotated.value graph env 1568 = Annotated.value graph env 4 * Annotated.value graph env 1567 := by
  simpa [Instr.value] using Annotated.value_at graph env 1568 (.mul 4 1567)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1569 (env : ℕ → ℝ) :
    Annotated.value graph env 1569 = Annotated.value graph env 1568 + Annotated.value graph env 346 := by
  simpa [Instr.value] using Annotated.value_at graph env 1569 (.add 1568 346)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1570 (env : ℕ → ℝ) :
    Annotated.value graph env 1570 = Annotated.value graph env 5 * Annotated.value graph env 1567 := by
  simpa [Instr.value] using Annotated.value_at graph env 1570 (.mul 5 1567)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1571 (env : ℕ → ℝ) :
    Annotated.value graph env 1571 = Annotated.value graph env 348 + Annotated.value graph env 1570 := by
  simpa [Instr.value] using Annotated.value_at graph env 1571 (.add 348 1570)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1572 (env : ℕ → ℝ) :
    Annotated.value graph env 1572 = Annotated.value graph env 5 + Annotated.value graph env 1569 := by
  simpa [Instr.value] using Annotated.value_at graph env 1572 (.add 5 1569)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1573 (env : ℕ → ℝ) :
    Annotated.value graph env 1573 = Annotated.value graph env 5 + Annotated.value graph env 1571 := by
  simpa [Instr.value] using Annotated.value_at graph env 1573 (.add 5 1571)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1574 (env : ℕ → ℝ) :
    Annotated.value graph env 1574 = Annotated.value graph env 1438 * Annotated.value graph env 603 := by
  simpa [Instr.value] using Annotated.value_at graph env 1574 (.mul 1438 603)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1575 (env : ℕ → ℝ) :
    Annotated.value graph env 1575 = Annotated.value graph env 32 * Annotated.value graph env 1574 := by
  simpa [Instr.value] using Annotated.value_at graph env 1575 (.mul 32 1574)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1576 (env : ℕ → ℝ) :
    Annotated.value graph env 1576 = Annotated.value graph env 1575 + Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 1576 (.add 1575 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1577 (env : ℕ → ℝ) :
    Annotated.value graph env 1577 = Annotated.value graph env 35 * Annotated.value graph env 1574 := by
  simpa [Instr.value] using Annotated.value_at graph env 1577 (.mul 35 1574)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1578 (env : ℕ → ℝ) :
    Annotated.value graph env 1578 = Annotated.value graph env 611 + Annotated.value graph env 1577 := by
  simpa [Instr.value] using Annotated.value_at graph env 1578 (.add 611 1577)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1579 (env : ℕ → ℝ) :
    Annotated.value graph env 1579 = Annotated.value graph env 1549 + Annotated.value graph env 1576 := by
  simpa [Instr.value] using Annotated.value_at graph env 1579 (.add 1549 1576)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1580 (env : ℕ → ℝ) :
    Annotated.value graph env 1580 = Annotated.value graph env 1550 + Annotated.value graph env 1578 := by
  simpa [Instr.value] using Annotated.value_at graph env 1580 (.add 1550 1578)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1581 (env : ℕ → ℝ) :
    Annotated.value graph env 1581 = Annotated.value graph env 1403 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1581 (.mul 1403 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1582 (env : ℕ → ℝ) :
    Annotated.value graph env 1582 = Annotated.value graph env 1581 * Annotated.value graph env 605 := by
  simpa [Instr.value] using Annotated.value_at graph env 1582 (.mul 1581 605)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1583 (env : ℕ → ℝ) :
    Annotated.value graph env 1583 = Annotated.value graph env 32 * Annotated.value graph env 1582 := by
  simpa [Instr.value] using Annotated.value_at graph env 1583 (.mul 32 1582)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1584 (env : ℕ → ℝ) :
    Annotated.value graph env 1584 = Annotated.value graph env 1583 + Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 1584 (.add 1583 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1585 (env : ℕ → ℝ) :
    Annotated.value graph env 1585 = Annotated.value graph env 35 * Annotated.value graph env 1582 := by
  simpa [Instr.value] using Annotated.value_at graph env 1585 (.mul 35 1582)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1586 (env : ℕ → ℝ) :
    Annotated.value graph env 1586 = Annotated.value graph env 611 + Annotated.value graph env 1585 := by
  simpa [Instr.value] using Annotated.value_at graph env 1586 (.add 611 1585)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1587 (env : ℕ → ℝ) :
    Annotated.value graph env 1587 = Annotated.value graph env 1557 + Annotated.value graph env 1584 := by
  simpa [Instr.value] using Annotated.value_at graph env 1587 (.add 1557 1584)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1588 (env : ℕ → ℝ) :
    Annotated.value graph env 1588 = Annotated.value graph env 1558 + Annotated.value graph env 1586 := by
  simpa [Instr.value] using Annotated.value_at graph env 1588 (.add 1558 1586)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1589 (env : ℕ → ℝ) :
    Annotated.value graph env 1589 = Annotated.value graph env 1445 * Annotated.value graph env 603 := by
  simpa [Instr.value] using Annotated.value_at graph env 1589 (.mul 1445 603)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1590 (env : ℕ → ℝ) :
    Annotated.value graph env 1590 = Annotated.value graph env 32 * Annotated.value graph env 1589 := by
  simpa [Instr.value] using Annotated.value_at graph env 1590 (.mul 32 1589)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1591 (env : ℕ → ℝ) :
    Annotated.value graph env 1591 = Annotated.value graph env 1590 + Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 1591 (.add 1590 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1592 (env : ℕ → ℝ) :
    Annotated.value graph env 1592 = Annotated.value graph env 35 * Annotated.value graph env 1589 := by
  simpa [Instr.value] using Annotated.value_at graph env 1592 (.mul 35 1589)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1593 (env : ℕ → ℝ) :
    Annotated.value graph env 1593 = Annotated.value graph env 611 + Annotated.value graph env 1592 := by
  simpa [Instr.value] using Annotated.value_at graph env 1593 (.add 611 1592)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1594 (env : ℕ → ℝ) :
    Annotated.value graph env 1594 = Annotated.value graph env 1564 + Annotated.value graph env 1591 := by
  simpa [Instr.value] using Annotated.value_at graph env 1594 (.add 1564 1591)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1595 (env : ℕ → ℝ) :
    Annotated.value graph env 1595 = Annotated.value graph env 1565 + Annotated.value graph env 1593 := by
  simpa [Instr.value] using Annotated.value_at graph env 1595 (.add 1565 1593)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1596 (env : ℕ → ℝ) :
    Annotated.value graph env 1596 = Annotated.value graph env 1394 * Annotated.value graph env 631 := by
  simpa [Instr.value] using Annotated.value_at graph env 1596 (.mul 1394 631)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1597 (env : ℕ → ℝ) :
    Annotated.value graph env 1597 = Annotated.value graph env 1596 * Annotated.value graph env 605 := by
  simpa [Instr.value] using Annotated.value_at graph env 1597 (.mul 1596 605)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1598 (env : ℕ → ℝ) :
    Annotated.value graph env 1598 = Annotated.value graph env 32 * Annotated.value graph env 1597 := by
  simpa [Instr.value] using Annotated.value_at graph env 1598 (.mul 32 1597)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1599 (env : ℕ → ℝ) :
    Annotated.value graph env 1599 = Annotated.value graph env 1598 + Annotated.value graph env 609 := by
  simpa [Instr.value] using Annotated.value_at graph env 1599 (.add 1598 609)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1600 (env : ℕ → ℝ) :
    Annotated.value graph env 1600 = Annotated.value graph env 35 * Annotated.value graph env 1597 := by
  simpa [Instr.value] using Annotated.value_at graph env 1600 (.mul 35 1597)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1601 (env : ℕ → ℝ) :
    Annotated.value graph env 1601 = Annotated.value graph env 611 + Annotated.value graph env 1600 := by
  simpa [Instr.value] using Annotated.value_at graph env 1601 (.add 611 1600)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1602 (env : ℕ → ℝ) :
    Annotated.value graph env 1602 = Annotated.value graph env 1572 + Annotated.value graph env 1599 := by
  simpa [Instr.value] using Annotated.value_at graph env 1602 (.add 1572 1599)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1603 (env : ℕ → ℝ) :
    Annotated.value graph env 1603 = Annotated.value graph env 1573 + Annotated.value graph env 1601 := by
  simpa [Instr.value] using Annotated.value_at graph env 1603 (.add 1573 1601)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1604 (env : ℕ → ℝ) :
    Annotated.value graph env 1604 = Annotated.value graph env 1394 * Annotated.value graph env 640 := by
  simpa [Instr.value] using Annotated.value_at graph env 1604 (.mul 1394 640)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1605 (env : ℕ → ℝ) :
    Annotated.value graph env 1605 = Annotated.value graph env 25 * Annotated.value graph env 1604 := by
  simpa [Instr.value] using Annotated.value_at graph env 1605 (.mul 25 1604)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1606 (env : ℕ → ℝ) :
    Annotated.value graph env 1606 = Annotated.value graph env 1605 + Annotated.value graph env 364 := by
  simpa [Instr.value] using Annotated.value_at graph env 1606 (.add 1605 364)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1607 (env : ℕ → ℝ) :
    Annotated.value graph env 1607 = Annotated.value graph env 28 * Annotated.value graph env 1604 := by
  simpa [Instr.value] using Annotated.value_at graph env 1607 (.mul 28 1604)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1608 (env : ℕ → ℝ) :
    Annotated.value graph env 1608 = Annotated.value graph env 366 + Annotated.value graph env 1607 := by
  simpa [Instr.value] using Annotated.value_at graph env 1608 (.add 366 1607)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1609 (env : ℕ → ℝ) :
    Annotated.value graph env 1609 = Annotated.value graph env 5 + Annotated.value graph env 1606 := by
  simpa [Instr.value] using Annotated.value_at graph env 1609 (.add 5 1606)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1610 (env : ℕ → ℝ) :
    Annotated.value graph env 1610 = Annotated.value graph env 5 + Annotated.value graph env 1608 := by
  simpa [Instr.value] using Annotated.value_at graph env 1610 (.add 5 1608)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1611 (env : ℕ → ℝ) :
    Annotated.value graph env 1611 = Annotated.value graph env 1452 * Annotated.value graph env 653 := by
  simpa [Instr.value] using Annotated.value_at graph env 1611 (.mul 1452 653)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1612 (env : ℕ → ℝ) :
    Annotated.value graph env 1612 = Annotated.value graph env 53 * Annotated.value graph env 1611 := by
  simpa [Instr.value] using Annotated.value_at graph env 1612 (.mul 53 1611)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1613 (env : ℕ → ℝ) :
    Annotated.value graph env 1613 = Annotated.value graph env 1612 + Annotated.value graph env 661 := by
  simpa [Instr.value] using Annotated.value_at graph env 1613 (.add 1612 661)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1614 (env : ℕ → ℝ) :
    Annotated.value graph env 1614 = Annotated.value graph env 56 * Annotated.value graph env 1611 := by
  simpa [Instr.value] using Annotated.value_at graph env 1614 (.mul 56 1611)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1615 (env : ℕ → ℝ) :
    Annotated.value graph env 1615 = Annotated.value graph env 663 + Annotated.value graph env 1614 := by
  simpa [Instr.value] using Annotated.value_at graph env 1615 (.add 663 1614)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1616 (env : ℕ → ℝ) :
    Annotated.value graph env 1616 = Annotated.value graph env 1579 + Annotated.value graph env 1613 := by
  simpa [Instr.value] using Annotated.value_at graph env 1616 (.add 1579 1613)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1617 (env : ℕ → ℝ) :
    Annotated.value graph env 1617 = Annotated.value graph env 1580 + Annotated.value graph env 1615 := by
  simpa [Instr.value] using Annotated.value_at graph env 1617 (.add 1580 1615)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1618 (env : ℕ → ℝ) :
    Annotated.value graph env 1618 = Annotated.value graph env 1404 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1618 (.mul 1404 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1619 (env : ℕ → ℝ) :
    Annotated.value graph env 1619 = Annotated.value graph env 1618 * Annotated.value graph env 657 := by
  simpa [Instr.value] using Annotated.value_at graph env 1619 (.mul 1618 657)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1620 (env : ℕ → ℝ) :
    Annotated.value graph env 1620 = Annotated.value graph env 53 * Annotated.value graph env 1619 := by
  simpa [Instr.value] using Annotated.value_at graph env 1620 (.mul 53 1619)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1621 (env : ℕ → ℝ) :
    Annotated.value graph env 1621 = Annotated.value graph env 1620 + Annotated.value graph env 661 := by
  simpa [Instr.value] using Annotated.value_at graph env 1621 (.add 1620 661)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1622 (env : ℕ → ℝ) :
    Annotated.value graph env 1622 = Annotated.value graph env 56 * Annotated.value graph env 1619 := by
  simpa [Instr.value] using Annotated.value_at graph env 1622 (.mul 56 1619)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1623 (env : ℕ → ℝ) :
    Annotated.value graph env 1623 = Annotated.value graph env 663 + Annotated.value graph env 1622 := by
  simpa [Instr.value] using Annotated.value_at graph env 1623 (.add 663 1622)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1624 (env : ℕ → ℝ) :
    Annotated.value graph env 1624 = Annotated.value graph env 1587 + Annotated.value graph env 1621 := by
  simpa [Instr.value] using Annotated.value_at graph env 1624 (.add 1587 1621)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1625 (env : ℕ → ℝ) :
    Annotated.value graph env 1625 = Annotated.value graph env 1588 + Annotated.value graph env 1623 := by
  simpa [Instr.value] using Annotated.value_at graph env 1625 (.add 1588 1623)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1626 (env : ℕ → ℝ) :
    Annotated.value graph env 1626 = Annotated.value graph env 1459 * Annotated.value graph env 653 := by
  simpa [Instr.value] using Annotated.value_at graph env 1626 (.mul 1459 653)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1627 (env : ℕ → ℝ) :
    Annotated.value graph env 1627 = Annotated.value graph env 53 * Annotated.value graph env 1626 := by
  simpa [Instr.value] using Annotated.value_at graph env 1627 (.mul 53 1626)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1628 (env : ℕ → ℝ) :
    Annotated.value graph env 1628 = Annotated.value graph env 1627 + Annotated.value graph env 661 := by
  simpa [Instr.value] using Annotated.value_at graph env 1628 (.add 1627 661)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1629 (env : ℕ → ℝ) :
    Annotated.value graph env 1629 = Annotated.value graph env 56 * Annotated.value graph env 1626 := by
  simpa [Instr.value] using Annotated.value_at graph env 1629 (.mul 56 1626)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1630 (env : ℕ → ℝ) :
    Annotated.value graph env 1630 = Annotated.value graph env 663 + Annotated.value graph env 1629 := by
  simpa [Instr.value] using Annotated.value_at graph env 1630 (.add 663 1629)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1631 (env : ℕ → ℝ) :
    Annotated.value graph env 1631 = Annotated.value graph env 1594 + Annotated.value graph env 1628 := by
  simpa [Instr.value] using Annotated.value_at graph env 1631 (.add 1594 1628)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1632 (env : ℕ → ℝ) :
    Annotated.value graph env 1632 = Annotated.value graph env 1595 + Annotated.value graph env 1630 := by
  simpa [Instr.value] using Annotated.value_at graph env 1632 (.add 1595 1630)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1633 (env : ℕ → ℝ) :
    Annotated.value graph env 1633 = Annotated.value graph env 1395 * Annotated.value graph env 683 := by
  simpa [Instr.value] using Annotated.value_at graph env 1633 (.mul 1395 683)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1634 (env : ℕ → ℝ) :
    Annotated.value graph env 1634 = Annotated.value graph env 1633 * Annotated.value graph env 657 := by
  simpa [Instr.value] using Annotated.value_at graph env 1634 (.mul 1633 657)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1635 (env : ℕ → ℝ) :
    Annotated.value graph env 1635 = Annotated.value graph env 53 * Annotated.value graph env 1634 := by
  simpa [Instr.value] using Annotated.value_at graph env 1635 (.mul 53 1634)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1636 (env : ℕ → ℝ) :
    Annotated.value graph env 1636 = Annotated.value graph env 1635 + Annotated.value graph env 661 := by
  simpa [Instr.value] using Annotated.value_at graph env 1636 (.add 1635 661)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1637 (env : ℕ → ℝ) :
    Annotated.value graph env 1637 = Annotated.value graph env 56 * Annotated.value graph env 1634 := by
  simpa [Instr.value] using Annotated.value_at graph env 1637 (.mul 56 1634)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1638 (env : ℕ → ℝ) :
    Annotated.value graph env 1638 = Annotated.value graph env 663 + Annotated.value graph env 1637 := by
  simpa [Instr.value] using Annotated.value_at graph env 1638 (.add 663 1637)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1639 (env : ℕ → ℝ) :
    Annotated.value graph env 1639 = Annotated.value graph env 1602 + Annotated.value graph env 1636 := by
  simpa [Instr.value] using Annotated.value_at graph env 1639 (.add 1602 1636)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1640 (env : ℕ → ℝ) :
    Annotated.value graph env 1640 = Annotated.value graph env 1603 + Annotated.value graph env 1638 := by
  simpa [Instr.value] using Annotated.value_at graph env 1640 (.add 1603 1638)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1641 (env : ℕ → ℝ) :
    Annotated.value graph env 1641 = Annotated.value graph env 1395 * Annotated.value graph env 696 := by
  simpa [Instr.value] using Annotated.value_at graph env 1641 (.mul 1395 696)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1642 (env : ℕ → ℝ) :
    Annotated.value graph env 1642 = Annotated.value graph env 46 * Annotated.value graph env 1641 := by
  simpa [Instr.value] using Annotated.value_at graph env 1642 (.mul 46 1641)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1643 (env : ℕ → ℝ) :
    Annotated.value graph env 1643 = Annotated.value graph env 1642 + Annotated.value graph env 700 := by
  simpa [Instr.value] using Annotated.value_at graph env 1643 (.add 1642 700)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1644 (env : ℕ → ℝ) :
    Annotated.value graph env 1644 = Annotated.value graph env 49 * Annotated.value graph env 1641 := by
  simpa [Instr.value] using Annotated.value_at graph env 1644 (.mul 49 1641)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1645 (env : ℕ → ℝ) :
    Annotated.value graph env 1645 = Annotated.value graph env 702 + Annotated.value graph env 1644 := by
  simpa [Instr.value] using Annotated.value_at graph env 1645 (.add 702 1644)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1646 (env : ℕ → ℝ) :
    Annotated.value graph env 1646 = Annotated.value graph env 1609 + Annotated.value graph env 1643 := by
  simpa [Instr.value] using Annotated.value_at graph env 1646 (.add 1609 1643)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1647 (env : ℕ → ℝ) :
    Annotated.value graph env 1647 = Annotated.value graph env 1610 + Annotated.value graph env 1645 := by
  simpa [Instr.value] using Annotated.value_at graph env 1647 (.add 1610 1645)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1648 (env : ℕ → ℝ) :
    Annotated.value graph env 1648 = Annotated.value graph env 1466 * Annotated.value graph env 713 := by
  simpa [Instr.value] using Annotated.value_at graph env 1648 (.mul 1466 713)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1649 (env : ℕ → ℝ) :
    Annotated.value graph env 1649 = Annotated.value graph env 81 * Annotated.value graph env 1648 := by
  simpa [Instr.value] using Annotated.value_at graph env 1649 (.mul 81 1648)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1650 (env : ℕ → ℝ) :
    Annotated.value graph env 1650 = Annotated.value graph env 1649 + Annotated.value graph env 723 := by
  simpa [Instr.value] using Annotated.value_at graph env 1650 (.add 1649 723)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1651 (env : ℕ → ℝ) :
    Annotated.value graph env 1651 = Annotated.value graph env 84 * Annotated.value graph env 1648 := by
  simpa [Instr.value] using Annotated.value_at graph env 1651 (.mul 84 1648)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1652 (env : ℕ → ℝ) :
    Annotated.value graph env 1652 = Annotated.value graph env 725 + Annotated.value graph env 1651 := by
  simpa [Instr.value] using Annotated.value_at graph env 1652 (.add 725 1651)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1653 (env : ℕ → ℝ) :
    Annotated.value graph env 1653 = Annotated.value graph env 1616 + Annotated.value graph env 1650 := by
  simpa [Instr.value] using Annotated.value_at graph env 1653 (.add 1616 1650)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1654 (env : ℕ → ℝ) :
    Annotated.value graph env 1654 = Annotated.value graph env 1617 + Annotated.value graph env 1652 := by
  simpa [Instr.value] using Annotated.value_at graph env 1654 (.add 1617 1652)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1655 (env : ℕ → ℝ) :
    Annotated.value graph env 1655 = Annotated.value graph env 1405 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1655 (.mul 1405 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1656 (env : ℕ → ℝ) :
    Annotated.value graph env 1656 = Annotated.value graph env 1655 * Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 1656 (.mul 1655 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1657 (env : ℕ → ℝ) :
    Annotated.value graph env 1657 = Annotated.value graph env 81 * Annotated.value graph env 1656 := by
  simpa [Instr.value] using Annotated.value_at graph env 1657 (.mul 81 1656)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1658 (env : ℕ → ℝ) :
    Annotated.value graph env 1658 = Annotated.value graph env 1657 + Annotated.value graph env 723 := by
  simpa [Instr.value] using Annotated.value_at graph env 1658 (.add 1657 723)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1659 (env : ℕ → ℝ) :
    Annotated.value graph env 1659 = Annotated.value graph env 84 * Annotated.value graph env 1656 := by
  simpa [Instr.value] using Annotated.value_at graph env 1659 (.mul 84 1656)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1660 (env : ℕ → ℝ) :
    Annotated.value graph env 1660 = Annotated.value graph env 725 + Annotated.value graph env 1659 := by
  simpa [Instr.value] using Annotated.value_at graph env 1660 (.add 725 1659)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1661 (env : ℕ → ℝ) :
    Annotated.value graph env 1661 = Annotated.value graph env 1624 + Annotated.value graph env 1658 := by
  simpa [Instr.value] using Annotated.value_at graph env 1661 (.add 1624 1658)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1662 (env : ℕ → ℝ) :
    Annotated.value graph env 1662 = Annotated.value graph env 1625 + Annotated.value graph env 1660 := by
  simpa [Instr.value] using Annotated.value_at graph env 1662 (.add 1625 1660)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1663 (env : ℕ → ℝ) :
    Annotated.value graph env 1663 = Annotated.value graph env 1473 * Annotated.value graph env 713 := by
  simpa [Instr.value] using Annotated.value_at graph env 1663 (.mul 1473 713)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1664 (env : ℕ → ℝ) :
    Annotated.value graph env 1664 = Annotated.value graph env 81 * Annotated.value graph env 1663 := by
  simpa [Instr.value] using Annotated.value_at graph env 1664 (.mul 81 1663)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1665 (env : ℕ → ℝ) :
    Annotated.value graph env 1665 = Annotated.value graph env 1664 + Annotated.value graph env 723 := by
  simpa [Instr.value] using Annotated.value_at graph env 1665 (.add 1664 723)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1666 (env : ℕ → ℝ) :
    Annotated.value graph env 1666 = Annotated.value graph env 84 * Annotated.value graph env 1663 := by
  simpa [Instr.value] using Annotated.value_at graph env 1666 (.mul 84 1663)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1667 (env : ℕ → ℝ) :
    Annotated.value graph env 1667 = Annotated.value graph env 725 + Annotated.value graph env 1666 := by
  simpa [Instr.value] using Annotated.value_at graph env 1667 (.add 725 1666)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1668 (env : ℕ → ℝ) :
    Annotated.value graph env 1668 = Annotated.value graph env 1631 + Annotated.value graph env 1665 := by
  simpa [Instr.value] using Annotated.value_at graph env 1668 (.add 1631 1665)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1669 (env : ℕ → ℝ) :
    Annotated.value graph env 1669 = Annotated.value graph env 1632 + Annotated.value graph env 1667 := by
  simpa [Instr.value] using Annotated.value_at graph env 1669 (.add 1632 1667)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1670 (env : ℕ → ℝ) :
    Annotated.value graph env 1670 = Annotated.value graph env 1396 * Annotated.value graph env 745 := by
  simpa [Instr.value] using Annotated.value_at graph env 1670 (.mul 1396 745)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1671 (env : ℕ → ℝ) :
    Annotated.value graph env 1671 = Annotated.value graph env 1670 * Annotated.value graph env 719 := by
  simpa [Instr.value] using Annotated.value_at graph env 1671 (.mul 1670 719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1672 (env : ℕ → ℝ) :
    Annotated.value graph env 1672 = Annotated.value graph env 81 * Annotated.value graph env 1671 := by
  simpa [Instr.value] using Annotated.value_at graph env 1672 (.mul 81 1671)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1673 (env : ℕ → ℝ) :
    Annotated.value graph env 1673 = Annotated.value graph env 1672 + Annotated.value graph env 723 := by
  simpa [Instr.value] using Annotated.value_at graph env 1673 (.add 1672 723)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1674 (env : ℕ → ℝ) :
    Annotated.value graph env 1674 = Annotated.value graph env 84 * Annotated.value graph env 1671 := by
  simpa [Instr.value] using Annotated.value_at graph env 1674 (.mul 84 1671)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1675 (env : ℕ → ℝ) :
    Annotated.value graph env 1675 = Annotated.value graph env 725 + Annotated.value graph env 1674 := by
  simpa [Instr.value] using Annotated.value_at graph env 1675 (.add 725 1674)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1676 (env : ℕ → ℝ) :
    Annotated.value graph env 1676 = Annotated.value graph env 1639 + Annotated.value graph env 1673 := by
  simpa [Instr.value] using Annotated.value_at graph env 1676 (.add 1639 1673)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1677 (env : ℕ → ℝ) :
    Annotated.value graph env 1677 = Annotated.value graph env 1640 + Annotated.value graph env 1675 := by
  simpa [Instr.value] using Annotated.value_at graph env 1677 (.add 1640 1675)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1678 (env : ℕ → ℝ) :
    Annotated.value graph env 1678 = Annotated.value graph env 1396 * Annotated.value graph env 764 := by
  simpa [Instr.value] using Annotated.value_at graph env 1678 (.mul 1396 764)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1679 (env : ℕ → ℝ) :
    Annotated.value graph env 1679 = Annotated.value graph env 74 * Annotated.value graph env 1678 := by
  simpa [Instr.value] using Annotated.value_at graph env 1679 (.mul 74 1678)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1680 (env : ℕ → ℝ) :
    Annotated.value graph env 1680 = Annotated.value graph env 1679 + Annotated.value graph env 768 := by
  simpa [Instr.value] using Annotated.value_at graph env 1680 (.add 1679 768)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1681 (env : ℕ → ℝ) :
    Annotated.value graph env 1681 = Annotated.value graph env 77 * Annotated.value graph env 1678 := by
  simpa [Instr.value] using Annotated.value_at graph env 1681 (.mul 77 1678)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1682 (env : ℕ → ℝ) :
    Annotated.value graph env 1682 = Annotated.value graph env 770 + Annotated.value graph env 1681 := by
  simpa [Instr.value] using Annotated.value_at graph env 1682 (.add 770 1681)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1683 (env : ℕ → ℝ) :
    Annotated.value graph env 1683 = Annotated.value graph env 1646 + Annotated.value graph env 1680 := by
  simpa [Instr.value] using Annotated.value_at graph env 1683 (.add 1646 1680)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1684 (env : ℕ → ℝ) :
    Annotated.value graph env 1684 = Annotated.value graph env 1647 + Annotated.value graph env 1682 := by
  simpa [Instr.value] using Annotated.value_at graph env 1684 (.add 1647 1682)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1685 (env : ℕ → ℝ) :
    Annotated.value graph env 1685 = Annotated.value graph env 1480 * Annotated.value graph env 785 := by
  simpa [Instr.value] using Annotated.value_at graph env 1685 (.mul 1480 785)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1686 (env : ℕ → ℝ) :
    Annotated.value graph env 1686 = Annotated.value graph env 116 * Annotated.value graph env 1685 := by
  simpa [Instr.value] using Annotated.value_at graph env 1686 (.mul 116 1685)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1687 (env : ℕ → ℝ) :
    Annotated.value graph env 1687 = Annotated.value graph env 1686 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 1687 (.add 1686 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1688 (env : ℕ → ℝ) :
    Annotated.value graph env 1688 = Annotated.value graph env 119 * Annotated.value graph env 1685 := by
  simpa [Instr.value] using Annotated.value_at graph env 1688 (.mul 119 1685)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1689 (env : ℕ → ℝ) :
    Annotated.value graph env 1689 = Annotated.value graph env 799 + Annotated.value graph env 1688 := by
  simpa [Instr.value] using Annotated.value_at graph env 1689 (.add 799 1688)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1690 (env : ℕ → ℝ) :
    Annotated.value graph env 1690 = Annotated.value graph env 1653 + Annotated.value graph env 1687 := by
  simpa [Instr.value] using Annotated.value_at graph env 1690 (.add 1653 1687)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1691 (env : ℕ → ℝ) :
    Annotated.value graph env 1691 = Annotated.value graph env 1654 + Annotated.value graph env 1689 := by
  simpa [Instr.value] using Annotated.value_at graph env 1691 (.add 1654 1689)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1692 (env : ℕ → ℝ) :
    Annotated.value graph env 1692 = Annotated.value graph env 1406 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1692 (.mul 1406 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1693 (env : ℕ → ℝ) :
    Annotated.value graph env 1693 = Annotated.value graph env 1692 * Annotated.value graph env 793 := by
  simpa [Instr.value] using Annotated.value_at graph env 1693 (.mul 1692 793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1694 (env : ℕ → ℝ) :
    Annotated.value graph env 1694 = Annotated.value graph env 116 * Annotated.value graph env 1693 := by
  simpa [Instr.value] using Annotated.value_at graph env 1694 (.mul 116 1693)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1695 (env : ℕ → ℝ) :
    Annotated.value graph env 1695 = Annotated.value graph env 1694 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 1695 (.add 1694 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1696 (env : ℕ → ℝ) :
    Annotated.value graph env 1696 = Annotated.value graph env 119 * Annotated.value graph env 1693 := by
  simpa [Instr.value] using Annotated.value_at graph env 1696 (.mul 119 1693)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1697 (env : ℕ → ℝ) :
    Annotated.value graph env 1697 = Annotated.value graph env 799 + Annotated.value graph env 1696 := by
  simpa [Instr.value] using Annotated.value_at graph env 1697 (.add 799 1696)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1698 (env : ℕ → ℝ) :
    Annotated.value graph env 1698 = Annotated.value graph env 1661 + Annotated.value graph env 1695 := by
  simpa [Instr.value] using Annotated.value_at graph env 1698 (.add 1661 1695)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1699 (env : ℕ → ℝ) :
    Annotated.value graph env 1699 = Annotated.value graph env 1662 + Annotated.value graph env 1697 := by
  simpa [Instr.value] using Annotated.value_at graph env 1699 (.add 1662 1697)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1700 (env : ℕ → ℝ) :
    Annotated.value graph env 1700 = Annotated.value graph env 1487 * Annotated.value graph env 785 := by
  simpa [Instr.value] using Annotated.value_at graph env 1700 (.mul 1487 785)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1701 (env : ℕ → ℝ) :
    Annotated.value graph env 1701 = Annotated.value graph env 116 * Annotated.value graph env 1700 := by
  simpa [Instr.value] using Annotated.value_at graph env 1701 (.mul 116 1700)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1702 (env : ℕ → ℝ) :
    Annotated.value graph env 1702 = Annotated.value graph env 1701 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 1702 (.add 1701 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1703 (env : ℕ → ℝ) :
    Annotated.value graph env 1703 = Annotated.value graph env 119 * Annotated.value graph env 1700 := by
  simpa [Instr.value] using Annotated.value_at graph env 1703 (.mul 119 1700)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1704 (env : ℕ → ℝ) :
    Annotated.value graph env 1704 = Annotated.value graph env 799 + Annotated.value graph env 1703 := by
  simpa [Instr.value] using Annotated.value_at graph env 1704 (.add 799 1703)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1705 (env : ℕ → ℝ) :
    Annotated.value graph env 1705 = Annotated.value graph env 1668 + Annotated.value graph env 1702 := by
  simpa [Instr.value] using Annotated.value_at graph env 1705 (.add 1668 1702)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1706 (env : ℕ → ℝ) :
    Annotated.value graph env 1706 = Annotated.value graph env 1669 + Annotated.value graph env 1704 := by
  simpa [Instr.value] using Annotated.value_at graph env 1706 (.add 1669 1704)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1707 (env : ℕ → ℝ) :
    Annotated.value graph env 1707 = Annotated.value graph env 1397 * Annotated.value graph env 819 := by
  simpa [Instr.value] using Annotated.value_at graph env 1707 (.mul 1397 819)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1708 (env : ℕ → ℝ) :
    Annotated.value graph env 1708 = Annotated.value graph env 1707 * Annotated.value graph env 793 := by
  simpa [Instr.value] using Annotated.value_at graph env 1708 (.mul 1707 793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1709 (env : ℕ → ℝ) :
    Annotated.value graph env 1709 = Annotated.value graph env 116 * Annotated.value graph env 1708 := by
  simpa [Instr.value] using Annotated.value_at graph env 1709 (.mul 116 1708)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1710 (env : ℕ → ℝ) :
    Annotated.value graph env 1710 = Annotated.value graph env 1709 + Annotated.value graph env 797 := by
  simpa [Instr.value] using Annotated.value_at graph env 1710 (.add 1709 797)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1711 (env : ℕ → ℝ) :
    Annotated.value graph env 1711 = Annotated.value graph env 119 * Annotated.value graph env 1708 := by
  simpa [Instr.value] using Annotated.value_at graph env 1711 (.mul 119 1708)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1712 (env : ℕ → ℝ) :
    Annotated.value graph env 1712 = Annotated.value graph env 799 + Annotated.value graph env 1711 := by
  simpa [Instr.value] using Annotated.value_at graph env 1712 (.add 799 1711)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1713 (env : ℕ → ℝ) :
    Annotated.value graph env 1713 = Annotated.value graph env 1676 + Annotated.value graph env 1710 := by
  simpa [Instr.value] using Annotated.value_at graph env 1713 (.add 1676 1710)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1714 (env : ℕ → ℝ) :
    Annotated.value graph env 1714 = Annotated.value graph env 1677 + Annotated.value graph env 1712 := by
  simpa [Instr.value] using Annotated.value_at graph env 1714 (.add 1677 1712)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1715 (env : ℕ → ℝ) :
    Annotated.value graph env 1715 = Annotated.value graph env 1397 * Annotated.value graph env 843 := by
  simpa [Instr.value] using Annotated.value_at graph env 1715 (.mul 1397 843)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1716 (env : ℕ → ℝ) :
    Annotated.value graph env 1716 = Annotated.value graph env 109 * Annotated.value graph env 1715 := by
  simpa [Instr.value] using Annotated.value_at graph env 1716 (.mul 109 1715)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1717 (env : ℕ → ℝ) :
    Annotated.value graph env 1717 = Annotated.value graph env 1716 + Annotated.value graph env 847 := by
  simpa [Instr.value] using Annotated.value_at graph env 1717 (.add 1716 847)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1718 (env : ℕ → ℝ) :
    Annotated.value graph env 1718 = Annotated.value graph env 112 * Annotated.value graph env 1715 := by
  simpa [Instr.value] using Annotated.value_at graph env 1718 (.mul 112 1715)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1719 (env : ℕ → ℝ) :
    Annotated.value graph env 1719 = Annotated.value graph env 849 + Annotated.value graph env 1718 := by
  simpa [Instr.value] using Annotated.value_at graph env 1719 (.add 849 1718)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1720 (env : ℕ → ℝ) :
    Annotated.value graph env 1720 = Annotated.value graph env 1683 + Annotated.value graph env 1717 := by
  simpa [Instr.value] using Annotated.value_at graph env 1720 (.add 1683 1717)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1721 (env : ℕ → ℝ) :
    Annotated.value graph env 1721 = Annotated.value graph env 1684 + Annotated.value graph env 1719 := by
  simpa [Instr.value] using Annotated.value_at graph env 1721 (.add 1684 1719)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1722 (env : ℕ → ℝ) :
    Annotated.value graph env 1722 = Annotated.value graph env 1494 * Annotated.value graph env 865 := by
  simpa [Instr.value] using Annotated.value_at graph env 1722 (.mul 1494 865)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1723 (env : ℕ → ℝ) :
    Annotated.value graph env 1723 = Annotated.value graph env 158 * Annotated.value graph env 1722 := by
  simpa [Instr.value] using Annotated.value_at graph env 1723 (.mul 158 1722)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1724 (env : ℕ → ℝ) :
    Annotated.value graph env 1724 = Annotated.value graph env 1723 + Annotated.value graph env 879 := by
  simpa [Instr.value] using Annotated.value_at graph env 1724 (.add 1723 879)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1725 (env : ℕ → ℝ) :
    Annotated.value graph env 1725 = Annotated.value graph env 161 * Annotated.value graph env 1722 := by
  simpa [Instr.value] using Annotated.value_at graph env 1725 (.mul 161 1722)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1726 (env : ℕ → ℝ) :
    Annotated.value graph env 1726 = Annotated.value graph env 881 + Annotated.value graph env 1725 := by
  simpa [Instr.value] using Annotated.value_at graph env 1726 (.add 881 1725)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1727 (env : ℕ → ℝ) :
    Annotated.value graph env 1727 = Annotated.value graph env 1690 + Annotated.value graph env 1724 := by
  simpa [Instr.value] using Annotated.value_at graph env 1727 (.add 1690 1724)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1728 (env : ℕ → ℝ) :
    Annotated.value graph env 1728 = Annotated.value graph env 1691 + Annotated.value graph env 1726 := by
  simpa [Instr.value] using Annotated.value_at graph env 1728 (.add 1691 1726)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1729 (env : ℕ → ℝ) :
    Annotated.value graph env 1729 = Annotated.value graph env 1407 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1729 (.mul 1407 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1730 (env : ℕ → ℝ) :
    Annotated.value graph env 1730 = Annotated.value graph env 1729 * Annotated.value graph env 875 := by
  simpa [Instr.value] using Annotated.value_at graph env 1730 (.mul 1729 875)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1731 (env : ℕ → ℝ) :
    Annotated.value graph env 1731 = Annotated.value graph env 158 * Annotated.value graph env 1730 := by
  simpa [Instr.value] using Annotated.value_at graph env 1731 (.mul 158 1730)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1732 (env : ℕ → ℝ) :
    Annotated.value graph env 1732 = Annotated.value graph env 1731 + Annotated.value graph env 879 := by
  simpa [Instr.value] using Annotated.value_at graph env 1732 (.add 1731 879)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1733 (env : ℕ → ℝ) :
    Annotated.value graph env 1733 = Annotated.value graph env 161 * Annotated.value graph env 1730 := by
  simpa [Instr.value] using Annotated.value_at graph env 1733 (.mul 161 1730)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1734 (env : ℕ → ℝ) :
    Annotated.value graph env 1734 = Annotated.value graph env 881 + Annotated.value graph env 1733 := by
  simpa [Instr.value] using Annotated.value_at graph env 1734 (.add 881 1733)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1735 (env : ℕ → ℝ) :
    Annotated.value graph env 1735 = Annotated.value graph env 1698 + Annotated.value graph env 1732 := by
  simpa [Instr.value] using Annotated.value_at graph env 1735 (.add 1698 1732)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1736 (env : ℕ → ℝ) :
    Annotated.value graph env 1736 = Annotated.value graph env 1699 + Annotated.value graph env 1734 := by
  simpa [Instr.value] using Annotated.value_at graph env 1736 (.add 1699 1734)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1737 (env : ℕ → ℝ) :
    Annotated.value graph env 1737 = Annotated.value graph env 1501 * Annotated.value graph env 865 := by
  simpa [Instr.value] using Annotated.value_at graph env 1737 (.mul 1501 865)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1738 (env : ℕ → ℝ) :
    Annotated.value graph env 1738 = Annotated.value graph env 158 * Annotated.value graph env 1737 := by
  simpa [Instr.value] using Annotated.value_at graph env 1738 (.mul 158 1737)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1739 (env : ℕ → ℝ) :
    Annotated.value graph env 1739 = Annotated.value graph env 1738 + Annotated.value graph env 879 := by
  simpa [Instr.value] using Annotated.value_at graph env 1739 (.add 1738 879)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1740 (env : ℕ → ℝ) :
    Annotated.value graph env 1740 = Annotated.value graph env 161 * Annotated.value graph env 1737 := by
  simpa [Instr.value] using Annotated.value_at graph env 1740 (.mul 161 1737)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1741 (env : ℕ → ℝ) :
    Annotated.value graph env 1741 = Annotated.value graph env 881 + Annotated.value graph env 1740 := by
  simpa [Instr.value] using Annotated.value_at graph env 1741 (.add 881 1740)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1742 (env : ℕ → ℝ) :
    Annotated.value graph env 1742 = Annotated.value graph env 1705 + Annotated.value graph env 1739 := by
  simpa [Instr.value] using Annotated.value_at graph env 1742 (.add 1705 1739)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1743 (env : ℕ → ℝ) :
    Annotated.value graph env 1743 = Annotated.value graph env 1706 + Annotated.value graph env 1741 := by
  simpa [Instr.value] using Annotated.value_at graph env 1743 (.add 1706 1741)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1744 (env : ℕ → ℝ) :
    Annotated.value graph env 1744 = Annotated.value graph env 1398 * Annotated.value graph env 901 := by
  simpa [Instr.value] using Annotated.value_at graph env 1744 (.mul 1398 901)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1745 (env : ℕ → ℝ) :
    Annotated.value graph env 1745 = Annotated.value graph env 1744 * Annotated.value graph env 875 := by
  simpa [Instr.value] using Annotated.value_at graph env 1745 (.mul 1744 875)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1746 (env : ℕ → ℝ) :
    Annotated.value graph env 1746 = Annotated.value graph env 158 * Annotated.value graph env 1745 := by
  simpa [Instr.value] using Annotated.value_at graph env 1746 (.mul 158 1745)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1747 (env : ℕ → ℝ) :
    Annotated.value graph env 1747 = Annotated.value graph env 1746 + Annotated.value graph env 879 := by
  simpa [Instr.value] using Annotated.value_at graph env 1747 (.add 1746 879)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1748 (env : ℕ → ℝ) :
    Annotated.value graph env 1748 = Annotated.value graph env 161 * Annotated.value graph env 1745 := by
  simpa [Instr.value] using Annotated.value_at graph env 1748 (.mul 161 1745)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1749 (env : ℕ → ℝ) :
    Annotated.value graph env 1749 = Annotated.value graph env 881 + Annotated.value graph env 1748 := by
  simpa [Instr.value] using Annotated.value_at graph env 1749 (.add 881 1748)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1750 (env : ℕ → ℝ) :
    Annotated.value graph env 1750 = Annotated.value graph env 1713 + Annotated.value graph env 1747 := by
  simpa [Instr.value] using Annotated.value_at graph env 1750 (.add 1713 1747)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1751 (env : ℕ → ℝ) :
    Annotated.value graph env 1751 = Annotated.value graph env 1714 + Annotated.value graph env 1749 := by
  simpa [Instr.value] using Annotated.value_at graph env 1751 (.add 1714 1749)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1752 (env : ℕ → ℝ) :
    Annotated.value graph env 1752 = Annotated.value graph env 1398 * Annotated.value graph env 932 := by
  simpa [Instr.value] using Annotated.value_at graph env 1752 (.mul 1398 932)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1753 (env : ℕ → ℝ) :
    Annotated.value graph env 1753 = Annotated.value graph env 151 * Annotated.value graph env 1752 := by
  simpa [Instr.value] using Annotated.value_at graph env 1753 (.mul 151 1752)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1754 (env : ℕ → ℝ) :
    Annotated.value graph env 1754 = Annotated.value graph env 1753 + Annotated.value graph env 936 := by
  simpa [Instr.value] using Annotated.value_at graph env 1754 (.add 1753 936)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1755 (env : ℕ → ℝ) :
    Annotated.value graph env 1755 = Annotated.value graph env 154 * Annotated.value graph env 1752 := by
  simpa [Instr.value] using Annotated.value_at graph env 1755 (.mul 154 1752)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1756 (env : ℕ → ℝ) :
    Annotated.value graph env 1756 = Annotated.value graph env 938 + Annotated.value graph env 1755 := by
  simpa [Instr.value] using Annotated.value_at graph env 1756 (.add 938 1755)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1757 (env : ℕ → ℝ) :
    Annotated.value graph env 1757 = Annotated.value graph env 1720 + Annotated.value graph env 1754 := by
  simpa [Instr.value] using Annotated.value_at graph env 1757 (.add 1720 1754)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1758 (env : ℕ → ℝ) :
    Annotated.value graph env 1758 = Annotated.value graph env 1721 + Annotated.value graph env 1756 := by
  simpa [Instr.value] using Annotated.value_at graph env 1758 (.add 1721 1756)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1759 (env : ℕ → ℝ) :
    Annotated.value graph env 1759 = Annotated.value graph env 1508 * Annotated.value graph env 957 := by
  simpa [Instr.value] using Annotated.value_at graph env 1759 (.mul 1508 957)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1760 (env : ℕ → ℝ) :
    Annotated.value graph env 1760 = Annotated.value graph env 207 * Annotated.value graph env 1759 := by
  simpa [Instr.value] using Annotated.value_at graph env 1760 (.mul 207 1759)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1761 (env : ℕ → ℝ) :
    Annotated.value graph env 1761 = Annotated.value graph env 1760 + Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 1761 (.add 1760 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1762 (env : ℕ → ℝ) :
    Annotated.value graph env 1762 = Annotated.value graph env 210 * Annotated.value graph env 1759 := by
  simpa [Instr.value] using Annotated.value_at graph env 1762 (.mul 210 1759)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1763 (env : ℕ → ℝ) :
    Annotated.value graph env 1763 = Annotated.value graph env 975 + Annotated.value graph env 1762 := by
  simpa [Instr.value] using Annotated.value_at graph env 1763 (.add 975 1762)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1764 (env : ℕ → ℝ) :
    Annotated.value graph env 1764 = Annotated.value graph env 1727 + Annotated.value graph env 1761 := by
  simpa [Instr.value] using Annotated.value_at graph env 1764 (.add 1727 1761)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1765 (env : ℕ → ℝ) :
    Annotated.value graph env 1765 = Annotated.value graph env 1728 + Annotated.value graph env 1763 := by
  simpa [Instr.value] using Annotated.value_at graph env 1765 (.add 1728 1763)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1766 (env : ℕ → ℝ) :
    Annotated.value graph env 1766 = Annotated.value graph env 1408 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1766 (.mul 1408 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1767 (env : ℕ → ℝ) :
    Annotated.value graph env 1767 = Annotated.value graph env 1766 * Annotated.value graph env 969 := by
  simpa [Instr.value] using Annotated.value_at graph env 1767 (.mul 1766 969)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1768 (env : ℕ → ℝ) :
    Annotated.value graph env 1768 = Annotated.value graph env 207 * Annotated.value graph env 1767 := by
  simpa [Instr.value] using Annotated.value_at graph env 1768 (.mul 207 1767)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1769 (env : ℕ → ℝ) :
    Annotated.value graph env 1769 = Annotated.value graph env 1768 + Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 1769 (.add 1768 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1770 (env : ℕ → ℝ) :
    Annotated.value graph env 1770 = Annotated.value graph env 210 * Annotated.value graph env 1767 := by
  simpa [Instr.value] using Annotated.value_at graph env 1770 (.mul 210 1767)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1771 (env : ℕ → ℝ) :
    Annotated.value graph env 1771 = Annotated.value graph env 975 + Annotated.value graph env 1770 := by
  simpa [Instr.value] using Annotated.value_at graph env 1771 (.add 975 1770)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1772 (env : ℕ → ℝ) :
    Annotated.value graph env 1772 = Annotated.value graph env 1735 + Annotated.value graph env 1769 := by
  simpa [Instr.value] using Annotated.value_at graph env 1772 (.add 1735 1769)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1773 (env : ℕ → ℝ) :
    Annotated.value graph env 1773 = Annotated.value graph env 1736 + Annotated.value graph env 1771 := by
  simpa [Instr.value] using Annotated.value_at graph env 1773 (.add 1736 1771)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1774 (env : ℕ → ℝ) :
    Annotated.value graph env 1774 = Annotated.value graph env 1515 * Annotated.value graph env 957 := by
  simpa [Instr.value] using Annotated.value_at graph env 1774 (.mul 1515 957)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1775 (env : ℕ → ℝ) :
    Annotated.value graph env 1775 = Annotated.value graph env 207 * Annotated.value graph env 1774 := by
  simpa [Instr.value] using Annotated.value_at graph env 1775 (.mul 207 1774)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1776 (env : ℕ → ℝ) :
    Annotated.value graph env 1776 = Annotated.value graph env 1775 + Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 1776 (.add 1775 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1777 (env : ℕ → ℝ) :
    Annotated.value graph env 1777 = Annotated.value graph env 210 * Annotated.value graph env 1774 := by
  simpa [Instr.value] using Annotated.value_at graph env 1777 (.mul 210 1774)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1778 (env : ℕ → ℝ) :
    Annotated.value graph env 1778 = Annotated.value graph env 975 + Annotated.value graph env 1777 := by
  simpa [Instr.value] using Annotated.value_at graph env 1778 (.add 975 1777)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1779 (env : ℕ → ℝ) :
    Annotated.value graph env 1779 = Annotated.value graph env 1742 + Annotated.value graph env 1776 := by
  simpa [Instr.value] using Annotated.value_at graph env 1779 (.add 1742 1776)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1780 (env : ℕ → ℝ) :
    Annotated.value graph env 1780 = Annotated.value graph env 1743 + Annotated.value graph env 1778 := by
  simpa [Instr.value] using Annotated.value_at graph env 1780 (.add 1743 1778)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1781 (env : ℕ → ℝ) :
    Annotated.value graph env 1781 = Annotated.value graph env 1399 * Annotated.value graph env 911 := by
  simpa [Instr.value] using Annotated.value_at graph env 1781 (.mul 1399 911)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1782 (env : ℕ → ℝ) :
    Annotated.value graph env 1782 = Annotated.value graph env 1781 * Annotated.value graph env 969 := by
  simpa [Instr.value] using Annotated.value_at graph env 1782 (.mul 1781 969)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1783 (env : ℕ → ℝ) :
    Annotated.value graph env 1783 = Annotated.value graph env 207 * Annotated.value graph env 1782 := by
  simpa [Instr.value] using Annotated.value_at graph env 1783 (.mul 207 1782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1784 (env : ℕ → ℝ) :
    Annotated.value graph env 1784 = Annotated.value graph env 1783 + Annotated.value graph env 973 := by
  simpa [Instr.value] using Annotated.value_at graph env 1784 (.add 1783 973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1785 (env : ℕ → ℝ) :
    Annotated.value graph env 1785 = Annotated.value graph env 210 * Annotated.value graph env 1782 := by
  simpa [Instr.value] using Annotated.value_at graph env 1785 (.mul 210 1782)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1786 (env : ℕ → ℝ) :
    Annotated.value graph env 1786 = Annotated.value graph env 975 + Annotated.value graph env 1785 := by
  simpa [Instr.value] using Annotated.value_at graph env 1786 (.add 975 1785)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1787 (env : ℕ → ℝ) :
    Annotated.value graph env 1787 = Annotated.value graph env 1750 + Annotated.value graph env 1784 := by
  simpa [Instr.value] using Annotated.value_at graph env 1787 (.add 1750 1784)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1788 (env : ℕ → ℝ) :
    Annotated.value graph env 1788 = Annotated.value graph env 1751 + Annotated.value graph env 1786 := by
  simpa [Instr.value] using Annotated.value_at graph env 1788 (.add 1751 1786)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1789 (env : ℕ → ℝ) :
    Annotated.value graph env 1789 = Annotated.value graph env 1399 * Annotated.value graph env 1033 := by
  simpa [Instr.value] using Annotated.value_at graph env 1789 (.mul 1399 1033)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1790 (env : ℕ → ℝ) :
    Annotated.value graph env 1790 = Annotated.value graph env 200 * Annotated.value graph env 1789 := by
  simpa [Instr.value] using Annotated.value_at graph env 1790 (.mul 200 1789)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1791 (env : ℕ → ℝ) :
    Annotated.value graph env 1791 = Annotated.value graph env 1790 + Annotated.value graph env 1037 := by
  simpa [Instr.value] using Annotated.value_at graph env 1791 (.add 1790 1037)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1792 (env : ℕ → ℝ) :
    Annotated.value graph env 1792 = Annotated.value graph env 203 * Annotated.value graph env 1789 := by
  simpa [Instr.value] using Annotated.value_at graph env 1792 (.mul 203 1789)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1793 (env : ℕ → ℝ) :
    Annotated.value graph env 1793 = Annotated.value graph env 1039 + Annotated.value graph env 1792 := by
  simpa [Instr.value] using Annotated.value_at graph env 1793 (.add 1039 1792)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1794 (env : ℕ → ℝ) :
    Annotated.value graph env 1794 = Annotated.value graph env 1757 + Annotated.value graph env 1791 := by
  simpa [Instr.value] using Annotated.value_at graph env 1794 (.add 1757 1791)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1795 (env : ℕ → ℝ) :
    Annotated.value graph env 1795 = Annotated.value graph env 1758 + Annotated.value graph env 1793 := by
  simpa [Instr.value] using Annotated.value_at graph env 1795 (.add 1758 1793)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1796 (env : ℕ → ℝ) :
    Annotated.value graph env 1796 = Annotated.value graph env 1522 * Annotated.value graph env 1059 := by
  simpa [Instr.value] using Annotated.value_at graph env 1796 (.mul 1522 1059)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1797 (env : ℕ → ℝ) :
    Annotated.value graph env 1797 = Annotated.value graph env 263 * Annotated.value graph env 1796 := by
  simpa [Instr.value] using Annotated.value_at graph env 1797 (.mul 263 1796)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1798 (env : ℕ → ℝ) :
    Annotated.value graph env 1798 = Annotated.value graph env 1797 + Annotated.value graph env 1077 := by
  simpa [Instr.value] using Annotated.value_at graph env 1798 (.add 1797 1077)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1799 (env : ℕ → ℝ) :
    Annotated.value graph env 1799 = Annotated.value graph env 266 * Annotated.value graph env 1796 := by
  simpa [Instr.value] using Annotated.value_at graph env 1799 (.mul 266 1796)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1800 (env : ℕ → ℝ) :
    Annotated.value graph env 1800 = Annotated.value graph env 1079 + Annotated.value graph env 1799 := by
  simpa [Instr.value] using Annotated.value_at graph env 1800 (.add 1079 1799)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1801 (env : ℕ → ℝ) :
    Annotated.value graph env 1801 = Annotated.value graph env 1764 + Annotated.value graph env 1798 := by
  simpa [Instr.value] using Annotated.value_at graph env 1801 (.add 1764 1798)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1802 (env : ℕ → ℝ) :
    Annotated.value graph env 1802 = Annotated.value graph env 1765 + Annotated.value graph env 1800 := by
  simpa [Instr.value] using Annotated.value_at graph env 1802 (.add 1765 1800)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1803 (env : ℕ → ℝ) :
    Annotated.value graph env 1803 = Annotated.value graph env 1409 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1803 (.mul 1409 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1804 (env : ℕ → ℝ) :
    Annotated.value graph env 1804 = Annotated.value graph env 1803 * Annotated.value graph env 1073 := by
  simpa [Instr.value] using Annotated.value_at graph env 1804 (.mul 1803 1073)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1805 (env : ℕ → ℝ) :
    Annotated.value graph env 1805 = Annotated.value graph env 263 * Annotated.value graph env 1804 := by
  simpa [Instr.value] using Annotated.value_at graph env 1805 (.mul 263 1804)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1806 (env : ℕ → ℝ) :
    Annotated.value graph env 1806 = Annotated.value graph env 1805 + Annotated.value graph env 1077 := by
  simpa [Instr.value] using Annotated.value_at graph env 1806 (.add 1805 1077)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1807 (env : ℕ → ℝ) :
    Annotated.value graph env 1807 = Annotated.value graph env 266 * Annotated.value graph env 1804 := by
  simpa [Instr.value] using Annotated.value_at graph env 1807 (.mul 266 1804)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1808 (env : ℕ → ℝ) :
    Annotated.value graph env 1808 = Annotated.value graph env 1079 + Annotated.value graph env 1807 := by
  simpa [Instr.value] using Annotated.value_at graph env 1808 (.add 1079 1807)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1809 (env : ℕ → ℝ) :
    Annotated.value graph env 1809 = Annotated.value graph env 1772 + Annotated.value graph env 1806 := by
  simpa [Instr.value] using Annotated.value_at graph env 1809 (.add 1772 1806)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1810 (env : ℕ → ℝ) :
    Annotated.value graph env 1810 = Annotated.value graph env 1773 + Annotated.value graph env 1808 := by
  simpa [Instr.value] using Annotated.value_at graph env 1810 (.add 1773 1808)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1811 (env : ℕ → ℝ) :
    Annotated.value graph env 1811 = Annotated.value graph env 1529 * Annotated.value graph env 1059 := by
  simpa [Instr.value] using Annotated.value_at graph env 1811 (.mul 1529 1059)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1812 (env : ℕ → ℝ) :
    Annotated.value graph env 1812 = Annotated.value graph env 263 * Annotated.value graph env 1811 := by
  simpa [Instr.value] using Annotated.value_at graph env 1812 (.mul 263 1811)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1813 (env : ℕ → ℝ) :
    Annotated.value graph env 1813 = Annotated.value graph env 1812 + Annotated.value graph env 1077 := by
  simpa [Instr.value] using Annotated.value_at graph env 1813 (.add 1812 1077)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1814 (env : ℕ → ℝ) :
    Annotated.value graph env 1814 = Annotated.value graph env 266 * Annotated.value graph env 1811 := by
  simpa [Instr.value] using Annotated.value_at graph env 1814 (.mul 266 1811)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1815 (env : ℕ → ℝ) :
    Annotated.value graph env 1815 = Annotated.value graph env 1079 + Annotated.value graph env 1814 := by
  simpa [Instr.value] using Annotated.value_at graph env 1815 (.add 1079 1814)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1816 (env : ℕ → ℝ) :
    Annotated.value graph env 1816 = Annotated.value graph env 1779 + Annotated.value graph env 1813 := by
  simpa [Instr.value] using Annotated.value_at graph env 1816 (.add 1779 1813)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1817 (env : ℕ → ℝ) :
    Annotated.value graph env 1817 = Annotated.value graph env 1780 + Annotated.value graph env 1815 := by
  simpa [Instr.value] using Annotated.value_at graph env 1817 (.add 1780 1815)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1818 (env : ℕ → ℝ) :
    Annotated.value graph env 1818 = Annotated.value graph env 1400 * Annotated.value graph env 1099 := by
  simpa [Instr.value] using Annotated.value_at graph env 1818 (.mul 1400 1099)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1819 (env : ℕ → ℝ) :
    Annotated.value graph env 1819 = Annotated.value graph env 1818 * Annotated.value graph env 1073 := by
  simpa [Instr.value] using Annotated.value_at graph env 1819 (.mul 1818 1073)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1820 (env : ℕ → ℝ) :
    Annotated.value graph env 1820 = Annotated.value graph env 263 * Annotated.value graph env 1819 := by
  simpa [Instr.value] using Annotated.value_at graph env 1820 (.mul 263 1819)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1821 (env : ℕ → ℝ) :
    Annotated.value graph env 1821 = Annotated.value graph env 1820 + Annotated.value graph env 1077 := by
  simpa [Instr.value] using Annotated.value_at graph env 1821 (.add 1820 1077)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1822 (env : ℕ → ℝ) :
    Annotated.value graph env 1822 = Annotated.value graph env 266 * Annotated.value graph env 1819 := by
  simpa [Instr.value] using Annotated.value_at graph env 1822 (.mul 266 1819)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1823 (env : ℕ → ℝ) :
    Annotated.value graph env 1823 = Annotated.value graph env 1079 + Annotated.value graph env 1822 := by
  simpa [Instr.value] using Annotated.value_at graph env 1823 (.add 1079 1822)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1824 (env : ℕ → ℝ) :
    Annotated.value graph env 1824 = Annotated.value graph env 1787 + Annotated.value graph env 1821 := by
  simpa [Instr.value] using Annotated.value_at graph env 1824 (.add 1787 1821)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1825 (env : ℕ → ℝ) :
    Annotated.value graph env 1825 = Annotated.value graph env 1788 + Annotated.value graph env 1823 := by
  simpa [Instr.value] using Annotated.value_at graph env 1825 (.add 1788 1823)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1826 (env : ℕ → ℝ) :
    Annotated.value graph env 1826 = Annotated.value graph env 1400 * Annotated.value graph env 1147 := by
  simpa [Instr.value] using Annotated.value_at graph env 1826 (.mul 1400 1147)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1827 (env : ℕ → ℝ) :
    Annotated.value graph env 1827 = Annotated.value graph env 256 * Annotated.value graph env 1826 := by
  simpa [Instr.value] using Annotated.value_at graph env 1827 (.mul 256 1826)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1828 (env : ℕ → ℝ) :
    Annotated.value graph env 1828 = Annotated.value graph env 1827 + Annotated.value graph env 1151 := by
  simpa [Instr.value] using Annotated.value_at graph env 1828 (.add 1827 1151)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1829 (env : ℕ → ℝ) :
    Annotated.value graph env 1829 = Annotated.value graph env 259 * Annotated.value graph env 1826 := by
  simpa [Instr.value] using Annotated.value_at graph env 1829 (.mul 259 1826)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1830 (env : ℕ → ℝ) :
    Annotated.value graph env 1830 = Annotated.value graph env 1153 + Annotated.value graph env 1829 := by
  simpa [Instr.value] using Annotated.value_at graph env 1830 (.add 1153 1829)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1831 (env : ℕ → ℝ) :
    Annotated.value graph env 1831 = Annotated.value graph env 1794 + Annotated.value graph env 1828 := by
  simpa [Instr.value] using Annotated.value_at graph env 1831 (.add 1794 1828)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1832 (env : ℕ → ℝ) :
    Annotated.value graph env 1832 = Annotated.value graph env 1795 + Annotated.value graph env 1830 := by
  simpa [Instr.value] using Annotated.value_at graph env 1832 (.add 1795 1830)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1833 (env : ℕ → ℝ) :
    Annotated.value graph env 1833 = env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 1833 (.input 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1834 (env : ℕ → ℝ) :
    Annotated.value graph env 1834 = Annotated.value graph env 1801 + Annotated.value graph env 1833 := by
  simpa [Instr.value] using Annotated.value_at graph env 1834 (.add 1801 1833)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1835 (env : ℕ → ℝ) :
    Annotated.value graph env 1835 = env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 1835 (.input 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1836 (env : ℕ → ℝ) :
    Annotated.value graph env 1836 = Annotated.value graph env 1802 + Annotated.value graph env 1835 := by
  simpa [Instr.value] using Annotated.value_at graph env 1836 (.add 1802 1835)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1837 (env : ℕ → ℝ) :
    Annotated.value graph env 1837 = env 24 := by
  simpa [Instr.value] using Annotated.value_at graph env 1837 (.input 24)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1838 (env : ℕ → ℝ) :
    Annotated.value graph env 1838 = Annotated.value graph env 1809 + Annotated.value graph env 1837 := by
  simpa [Instr.value] using Annotated.value_at graph env 1838 (.add 1809 1837)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1839 (env : ℕ → ℝ) :
    Annotated.value graph env 1839 = env 25 := by
  simpa [Instr.value] using Annotated.value_at graph env 1839 (.input 25)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1840 (env : ℕ → ℝ) :
    Annotated.value graph env 1840 = Annotated.value graph env 1810 + Annotated.value graph env 1839 := by
  simpa [Instr.value] using Annotated.value_at graph env 1840 (.add 1810 1839)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1841 (env : ℕ → ℝ) :
    Annotated.value graph env 1841 = env 26 := by
  simpa [Instr.value] using Annotated.value_at graph env 1841 (.input 26)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1842 (env : ℕ → ℝ) :
    Annotated.value graph env 1842 = Annotated.value graph env 1816 + Annotated.value graph env 1841 := by
  simpa [Instr.value] using Annotated.value_at graph env 1842 (.add 1816 1841)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1843 (env : ℕ → ℝ) :
    Annotated.value graph env 1843 = env 27 := by
  simpa [Instr.value] using Annotated.value_at graph env 1843 (.input 27)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1844 (env : ℕ → ℝ) :
    Annotated.value graph env 1844 = Annotated.value graph env 1817 + Annotated.value graph env 1843 := by
  simpa [Instr.value] using Annotated.value_at graph env 1844 (.add 1817 1843)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1845 (env : ℕ → ℝ) :
    Annotated.value graph env 1845 = env 28 := by
  simpa [Instr.value] using Annotated.value_at graph env 1845 (.input 28)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1846 (env : ℕ → ℝ) :
    Annotated.value graph env 1846 = Annotated.value graph env 1824 + Annotated.value graph env 1845 := by
  simpa [Instr.value] using Annotated.value_at graph env 1846 (.add 1824 1845)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1847 (env : ℕ → ℝ) :
    Annotated.value graph env 1847 = env 29 := by
  simpa [Instr.value] using Annotated.value_at graph env 1847 (.input 29)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1848 (env : ℕ → ℝ) :
    Annotated.value graph env 1848 = Annotated.value graph env 1825 + Annotated.value graph env 1847 := by
  simpa [Instr.value] using Annotated.value_at graph env 1848 (.add 1825 1847)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1849 (env : ℕ → ℝ) :
    Annotated.value graph env 1849 = env 30 := by
  simpa [Instr.value] using Annotated.value_at graph env 1849 (.input 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1850 (env : ℕ → ℝ) :
    Annotated.value graph env 1850 = Annotated.value graph env 1831 + Annotated.value graph env 1849 := by
  simpa [Instr.value] using Annotated.value_at graph env 1850 (.add 1831 1849)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1851 (env : ℕ → ℝ) :
    Annotated.value graph env 1851 = env 31 := by
  simpa [Instr.value] using Annotated.value_at graph env 1851 (.input 31)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1852 (env : ℕ → ℝ) :
    Annotated.value graph env 1852 = Annotated.value graph env 1832 + Annotated.value graph env 1851 := by
  simpa [Instr.value] using Annotated.value_at graph env 1852 (.add 1832 1851)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1853 (env : ℕ → ℝ) :
    Annotated.value graph env 1853 = -Annotated.value graph env 1539 := by
  simpa [Instr.value] using Annotated.value_at graph env 1853 (.neg 1539)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1854 (env : ℕ → ℝ) :
    Annotated.value graph env 1854 = Annotated.value graph env 1537 * Annotated.value graph env 1850 := by
  simpa [Instr.value] using Annotated.value_at graph env 1854 (.mul 1537 1850)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1855 (env : ℕ → ℝ) :
    Annotated.value graph env 1855 = Annotated.value graph env 1853 * Annotated.value graph env 1852 := by
  simpa [Instr.value] using Annotated.value_at graph env 1855 (.mul 1853 1852)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1856 (env : ℕ → ℝ) :
    Annotated.value graph env 1856 = -Annotated.value graph env 1855 := by
  simpa [Instr.value] using Annotated.value_at graph env 1856 (.neg 1855)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1857 (env : ℕ → ℝ) :
    Annotated.value graph env 1857 = Annotated.value graph env 1854 + Annotated.value graph env 1856 := by
  simpa [Instr.value] using Annotated.value_at graph env 1857 (.add 1854 1856)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1858 (env : ℕ → ℝ) :
    Annotated.value graph env 1858 = Annotated.value graph env 1537 * Annotated.value graph env 1852 := by
  simpa [Instr.value] using Annotated.value_at graph env 1858 (.mul 1537 1852)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1859 (env : ℕ → ℝ) :
    Annotated.value graph env 1859 = Annotated.value graph env 1853 * Annotated.value graph env 1850 := by
  simpa [Instr.value] using Annotated.value_at graph env 1859 (.mul 1853 1850)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1860 (env : ℕ → ℝ) :
    Annotated.value graph env 1860 = Annotated.value graph env 1858 + Annotated.value graph env 1859 := by
  simpa [Instr.value] using Annotated.value_at graph env 1860 (.add 1858 1859)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1861 (env : ℕ → ℝ) :
    Annotated.value graph env 1861 = Annotated.value graph env 1857 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 1861 (.mul 1857 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1862 (env : ℕ → ℝ) :
    Annotated.value graph env 1862 = Annotated.value graph env 1860 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1862 (.mul 1860 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1863 (env : ℕ → ℝ) :
    Annotated.value graph env 1863 = -Annotated.value graph env 1862 := by
  simpa [Instr.value] using Annotated.value_at graph env 1863 (.neg 1862)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1864 (env : ℕ → ℝ) :
    Annotated.value graph env 1864 = Annotated.value graph env 1861 + Annotated.value graph env 1863 := by
  simpa [Instr.value] using Annotated.value_at graph env 1864 (.add 1861 1863)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1865 (env : ℕ → ℝ) :
    Annotated.value graph env 1865 = Annotated.value graph env 1857 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1865 (.mul 1857 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1866 (env : ℕ → ℝ) :
    Annotated.value graph env 1866 = Annotated.value graph env 1860 * Annotated.value graph env 274 := by
  simpa [Instr.value] using Annotated.value_at graph env 1866 (.mul 1860 274)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1867 (env : ℕ → ℝ) :
    Annotated.value graph env 1867 = Annotated.value graph env 1865 + Annotated.value graph env 1866 := by
  simpa [Instr.value] using Annotated.value_at graph env 1867 (.add 1865 1866)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1868 (env : ℕ → ℝ) :
    Annotated.value graph env 1868 = Annotated.value graph env 1834 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1868 (.pow 1834 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1869 (env : ℕ → ℝ) :
    Annotated.value graph env 1869 = Annotated.value graph env 1836 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1869 (.pow 1836 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1870 (env : ℕ → ℝ) :
    Annotated.value graph env 1870 = Annotated.value graph env 1868 + Annotated.value graph env 1869 := by
  simpa [Instr.value] using Annotated.value_at graph env 1870 (.add 1868 1869)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1871 (env : ℕ → ℝ) :
    Annotated.value graph env 1871 = Annotated.value graph env 1870 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1871 (.mul 1870 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1872 (env : ℕ → ℝ) :
    Annotated.value graph env 1872 = Annotated.value graph env 1838 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1872 (.pow 1838 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1873 (env : ℕ → ℝ) :
    Annotated.value graph env 1873 = Annotated.value graph env 1840 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1873 (.pow 1840 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1874 (env : ℕ → ℝ) :
    Annotated.value graph env 1874 = Annotated.value graph env 1872 + Annotated.value graph env 1873 := by
  simpa [Instr.value] using Annotated.value_at graph env 1874 (.add 1872 1873)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1875 (env : ℕ → ℝ) :
    Annotated.value graph env 1875 = Annotated.value graph env 1874 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1875 (.mul 1874 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1876 (env : ℕ → ℝ) :
    Annotated.value graph env 1876 = Annotated.value graph env 1871 + Annotated.value graph env 1875 := by
  simpa [Instr.value] using Annotated.value_at graph env 1876 (.add 1871 1875)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1877 (env : ℕ → ℝ) :
    Annotated.value graph env 1877 = Annotated.value graph env 1876 * Annotated.value graph env 1209 := by
  simpa [Instr.value] using Annotated.value_at graph env 1877 (.mul 1876 1209)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1878 (env : ℕ → ℝ) :
    Annotated.value graph env 1878 = Annotated.value graph env 1877 + Annotated.value graph env 1864 := by
  simpa [Instr.value] using Annotated.value_at graph env 1878 (.add 1877 1864)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1879 (env : ℕ → ℝ) :
    Annotated.value graph env 1879 = -Annotated.value graph env 1867 := by
  simpa [Instr.value] using Annotated.value_at graph env 1879 (.neg 1867)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1880 (env : ℕ → ℝ) :
    Annotated.value graph env 1880 = -Annotated.value graph env 1864 := by
  simpa [Instr.value] using Annotated.value_at graph env 1880 (.neg 1864)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1881 (env : ℕ → ℝ) :
    Annotated.value graph env 1881 = Annotated.value graph env 1877 + Annotated.value graph env 1880 := by
  simpa [Instr.value] using Annotated.value_at graph env 1881 (.add 1877 1880)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1882 (env : ℕ → ℝ) :
    Annotated.value graph env 1882 = Annotated.value graph env 1537 * Annotated.value graph env 1834 := by
  simpa [Instr.value] using Annotated.value_at graph env 1882 (.mul 1537 1834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1883 (env : ℕ → ℝ) :
    Annotated.value graph env 1883 = Annotated.value graph env 1853 * Annotated.value graph env 1836 := by
  simpa [Instr.value] using Annotated.value_at graph env 1883 (.mul 1853 1836)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1884 (env : ℕ → ℝ) :
    Annotated.value graph env 1884 = -Annotated.value graph env 1883 := by
  simpa [Instr.value] using Annotated.value_at graph env 1884 (.neg 1883)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1885 (env : ℕ → ℝ) :
    Annotated.value graph env 1885 = Annotated.value graph env 1882 + Annotated.value graph env 1884 := by
  simpa [Instr.value] using Annotated.value_at graph env 1885 (.add 1882 1884)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1886 (env : ℕ → ℝ) :
    Annotated.value graph env 1886 = Annotated.value graph env 1537 * Annotated.value graph env 1836 := by
  simpa [Instr.value] using Annotated.value_at graph env 1886 (.mul 1537 1836)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1887 (env : ℕ → ℝ) :
    Annotated.value graph env 1887 = Annotated.value graph env 1853 * Annotated.value graph env 1834 := by
  simpa [Instr.value] using Annotated.value_at graph env 1887 (.mul 1853 1834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1888 (env : ℕ → ℝ) :
    Annotated.value graph env 1888 = Annotated.value graph env 1886 + Annotated.value graph env 1887 := by
  simpa [Instr.value] using Annotated.value_at graph env 1888 (.add 1886 1887)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1889 (env : ℕ → ℝ) :
    Annotated.value graph env 1889 = Annotated.value graph env 1885 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1889 (.mul 1885 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1890 (env : ℕ → ℝ) :
    Annotated.value graph env 1890 = Annotated.value graph env 1888 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1890 (.mul 1888 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1891 (env : ℕ → ℝ) :
    Annotated.value graph env 1891 = -Annotated.value graph env 1890 := by
  simpa [Instr.value] using Annotated.value_at graph env 1891 (.neg 1890)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1892 (env : ℕ → ℝ) :
    Annotated.value graph env 1892 = Annotated.value graph env 1889 + Annotated.value graph env 1891 := by
  simpa [Instr.value] using Annotated.value_at graph env 1892 (.add 1889 1891)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1893 (env : ℕ → ℝ) :
    Annotated.value graph env 1893 = Annotated.value graph env 1885 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1893 (.mul 1885 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1894 (env : ℕ → ℝ) :
    Annotated.value graph env 1894 = Annotated.value graph env 1888 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1894 (.mul 1888 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1895 (env : ℕ → ℝ) :
    Annotated.value graph env 1895 = Annotated.value graph env 1893 + Annotated.value graph env 1894 := by
  simpa [Instr.value] using Annotated.value_at graph env 1895 (.add 1893 1894)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1896 (env : ℕ → ℝ) :
    Annotated.value graph env 1896 = -Annotated.value graph env 1895 := by
  simpa [Instr.value] using Annotated.value_at graph env 1896 (.neg 1895)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1897 (env : ℕ → ℝ) :
    Annotated.value graph env 1897 = Annotated.value graph env 1537 * Annotated.value graph env 1838 := by
  simpa [Instr.value] using Annotated.value_at graph env 1897 (.mul 1537 1838)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1898 (env : ℕ → ℝ) :
    Annotated.value graph env 1898 = Annotated.value graph env 1853 * Annotated.value graph env 1840 := by
  simpa [Instr.value] using Annotated.value_at graph env 1898 (.mul 1853 1840)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1899 (env : ℕ → ℝ) :
    Annotated.value graph env 1899 = -Annotated.value graph env 1898 := by
  simpa [Instr.value] using Annotated.value_at graph env 1899 (.neg 1898)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1900 (env : ℕ → ℝ) :
    Annotated.value graph env 1900 = Annotated.value graph env 1897 + Annotated.value graph env 1899 := by
  simpa [Instr.value] using Annotated.value_at graph env 1900 (.add 1897 1899)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1901 (env : ℕ → ℝ) :
    Annotated.value graph env 1901 = Annotated.value graph env 1537 * Annotated.value graph env 1840 := by
  simpa [Instr.value] using Annotated.value_at graph env 1901 (.mul 1537 1840)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1902 (env : ℕ → ℝ) :
    Annotated.value graph env 1902 = Annotated.value graph env 1853 * Annotated.value graph env 1838 := by
  simpa [Instr.value] using Annotated.value_at graph env 1902 (.mul 1853 1838)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1903 (env : ℕ → ℝ) :
    Annotated.value graph env 1903 = Annotated.value graph env 1901 + Annotated.value graph env 1902 := by
  simpa [Instr.value] using Annotated.value_at graph env 1903 (.add 1901 1902)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1904 (env : ℕ → ℝ) :
    Annotated.value graph env 1904 = Annotated.value graph env 1900 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1904 (.mul 1900 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1905 (env : ℕ → ℝ) :
    Annotated.value graph env 1905 = Annotated.value graph env 1903 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1905 (.mul 1903 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1906 (env : ℕ → ℝ) :
    Annotated.value graph env 1906 = -Annotated.value graph env 1905 := by
  simpa [Instr.value] using Annotated.value_at graph env 1906 (.neg 1905)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1907 (env : ℕ → ℝ) :
    Annotated.value graph env 1907 = Annotated.value graph env 1904 + Annotated.value graph env 1906 := by
  simpa [Instr.value] using Annotated.value_at graph env 1907 (.add 1904 1906)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1908 (env : ℕ → ℝ) :
    Annotated.value graph env 1908 = Annotated.value graph env 1900 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1908 (.mul 1900 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1909 (env : ℕ → ℝ) :
    Annotated.value graph env 1909 = Annotated.value graph env 1903 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1909 (.mul 1903 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1910 (env : ℕ → ℝ) :
    Annotated.value graph env 1910 = Annotated.value graph env 1908 + Annotated.value graph env 1909 := by
  simpa [Instr.value] using Annotated.value_at graph env 1910 (.add 1908 1909)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1911 (env : ℕ → ℝ) :
    Annotated.value graph env 1911 = -Annotated.value graph env 1910 := by
  simpa [Instr.value] using Annotated.value_at graph env 1911 (.neg 1910)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1912 (env : ℕ → ℝ) :
    Annotated.value graph env 1912 = -Annotated.value graph env 1907 := by
  simpa [Instr.value] using Annotated.value_at graph env 1912 (.neg 1907)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1913 (env : ℕ → ℝ) :
    Annotated.value graph env 1913 = -Annotated.value graph env 1543 := by
  simpa [Instr.value] using Annotated.value_at graph env 1913 (.neg 1543)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1914 (env : ℕ → ℝ) :
    Annotated.value graph env 1914 = Annotated.value graph env 1541 * Annotated.value graph env 1834 := by
  simpa [Instr.value] using Annotated.value_at graph env 1914 (.mul 1541 1834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1915 (env : ℕ → ℝ) :
    Annotated.value graph env 1915 = Annotated.value graph env 1913 * Annotated.value graph env 1836 := by
  simpa [Instr.value] using Annotated.value_at graph env 1915 (.mul 1913 1836)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1916 (env : ℕ → ℝ) :
    Annotated.value graph env 1916 = -Annotated.value graph env 1915 := by
  simpa [Instr.value] using Annotated.value_at graph env 1916 (.neg 1915)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1917 (env : ℕ → ℝ) :
    Annotated.value graph env 1917 = Annotated.value graph env 1914 + Annotated.value graph env 1916 := by
  simpa [Instr.value] using Annotated.value_at graph env 1917 (.add 1914 1916)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1918 (env : ℕ → ℝ) :
    Annotated.value graph env 1918 = Annotated.value graph env 1541 * Annotated.value graph env 1836 := by
  simpa [Instr.value] using Annotated.value_at graph env 1918 (.mul 1541 1836)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1919 (env : ℕ → ℝ) :
    Annotated.value graph env 1919 = Annotated.value graph env 1913 * Annotated.value graph env 1834 := by
  simpa [Instr.value] using Annotated.value_at graph env 1919 (.mul 1913 1834)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1920 (env : ℕ → ℝ) :
    Annotated.value graph env 1920 = Annotated.value graph env 1918 + Annotated.value graph env 1919 := by
  simpa [Instr.value] using Annotated.value_at graph env 1920 (.add 1918 1919)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1921 (env : ℕ → ℝ) :
    Annotated.value graph env 1921 = Annotated.value graph env 1537 * Annotated.value graph env 1842 := by
  simpa [Instr.value] using Annotated.value_at graph env 1921 (.mul 1537 1842)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1922 (env : ℕ → ℝ) :
    Annotated.value graph env 1922 = Annotated.value graph env 1853 * Annotated.value graph env 1844 := by
  simpa [Instr.value] using Annotated.value_at graph env 1922 (.mul 1853 1844)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1923 (env : ℕ → ℝ) :
    Annotated.value graph env 1923 = -Annotated.value graph env 1922 := by
  simpa [Instr.value] using Annotated.value_at graph env 1923 (.neg 1922)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1924 (env : ℕ → ℝ) :
    Annotated.value graph env 1924 = Annotated.value graph env 1921 + Annotated.value graph env 1923 := by
  simpa [Instr.value] using Annotated.value_at graph env 1924 (.add 1921 1923)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1925 (env : ℕ → ℝ) :
    Annotated.value graph env 1925 = Annotated.value graph env 1537 * Annotated.value graph env 1844 := by
  simpa [Instr.value] using Annotated.value_at graph env 1925 (.mul 1537 1844)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1926 (env : ℕ → ℝ) :
    Annotated.value graph env 1926 = Annotated.value graph env 1853 * Annotated.value graph env 1842 := by
  simpa [Instr.value] using Annotated.value_at graph env 1926 (.mul 1853 1842)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1927 (env : ℕ → ℝ) :
    Annotated.value graph env 1927 = Annotated.value graph env 1925 + Annotated.value graph env 1926 := by
  simpa [Instr.value] using Annotated.value_at graph env 1927 (.add 1925 1926)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1928 (env : ℕ → ℝ) :
    Annotated.value graph env 1928 = Annotated.value graph env 1917 + Annotated.value graph env 1924 := by
  simpa [Instr.value] using Annotated.value_at graph env 1928 (.add 1917 1924)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1929 (env : ℕ → ℝ) :
    Annotated.value graph env 1929 = Annotated.value graph env 1920 + Annotated.value graph env 1927 := by
  simpa [Instr.value] using Annotated.value_at graph env 1929 (.add 1920 1927)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1930 (env : ℕ → ℝ) :
    Annotated.value graph env 1930 = Annotated.value graph env 1928 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1930 (.mul 1928 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1931 (env : ℕ → ℝ) :
    Annotated.value graph env 1931 = Annotated.value graph env 1929 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1931 (.mul 1929 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1932 (env : ℕ → ℝ) :
    Annotated.value graph env 1932 = -Annotated.value graph env 1931 := by
  simpa [Instr.value] using Annotated.value_at graph env 1932 (.neg 1931)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1933 (env : ℕ → ℝ) :
    Annotated.value graph env 1933 = Annotated.value graph env 1930 + Annotated.value graph env 1932 := by
  simpa [Instr.value] using Annotated.value_at graph env 1933 (.add 1930 1932)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1934 (env : ℕ → ℝ) :
    Annotated.value graph env 1934 = Annotated.value graph env 1928 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1934 (.mul 1928 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1935 (env : ℕ → ℝ) :
    Annotated.value graph env 1935 = Annotated.value graph env 1929 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1935 (.mul 1929 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1936 (env : ℕ → ℝ) :
    Annotated.value graph env 1936 = Annotated.value graph env 1934 + Annotated.value graph env 1935 := by
  simpa [Instr.value] using Annotated.value_at graph env 1936 (.add 1934 1935)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1937 (env : ℕ → ℝ) :
    Annotated.value graph env 1937 = -Annotated.value graph env 1936 := by
  simpa [Instr.value] using Annotated.value_at graph env 1937 (.neg 1936)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1938 (env : ℕ → ℝ) :
    Annotated.value graph env 1938 = Annotated.value graph env 1541 * Annotated.value graph env 1838 := by
  simpa [Instr.value] using Annotated.value_at graph env 1938 (.mul 1541 1838)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1939 (env : ℕ → ℝ) :
    Annotated.value graph env 1939 = Annotated.value graph env 1913 * Annotated.value graph env 1840 := by
  simpa [Instr.value] using Annotated.value_at graph env 1939 (.mul 1913 1840)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1940 (env : ℕ → ℝ) :
    Annotated.value graph env 1940 = -Annotated.value graph env 1939 := by
  simpa [Instr.value] using Annotated.value_at graph env 1940 (.neg 1939)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1941 (env : ℕ → ℝ) :
    Annotated.value graph env 1941 = Annotated.value graph env 1938 + Annotated.value graph env 1940 := by
  simpa [Instr.value] using Annotated.value_at graph env 1941 (.add 1938 1940)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1942 (env : ℕ → ℝ) :
    Annotated.value graph env 1942 = Annotated.value graph env 1541 * Annotated.value graph env 1840 := by
  simpa [Instr.value] using Annotated.value_at graph env 1942 (.mul 1541 1840)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1943 (env : ℕ → ℝ) :
    Annotated.value graph env 1943 = Annotated.value graph env 1913 * Annotated.value graph env 1838 := by
  simpa [Instr.value] using Annotated.value_at graph env 1943 (.mul 1913 1838)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1944 (env : ℕ → ℝ) :
    Annotated.value graph env 1944 = Annotated.value graph env 1942 + Annotated.value graph env 1943 := by
  simpa [Instr.value] using Annotated.value_at graph env 1944 (.add 1942 1943)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1945 (env : ℕ → ℝ) :
    Annotated.value graph env 1945 = Annotated.value graph env 1537 * Annotated.value graph env 1846 := by
  simpa [Instr.value] using Annotated.value_at graph env 1945 (.mul 1537 1846)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1946 (env : ℕ → ℝ) :
    Annotated.value graph env 1946 = Annotated.value graph env 1853 * Annotated.value graph env 1848 := by
  simpa [Instr.value] using Annotated.value_at graph env 1946 (.mul 1853 1848)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1947 (env : ℕ → ℝ) :
    Annotated.value graph env 1947 = -Annotated.value graph env 1946 := by
  simpa [Instr.value] using Annotated.value_at graph env 1947 (.neg 1946)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1948 (env : ℕ → ℝ) :
    Annotated.value graph env 1948 = Annotated.value graph env 1945 + Annotated.value graph env 1947 := by
  simpa [Instr.value] using Annotated.value_at graph env 1948 (.add 1945 1947)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1949 (env : ℕ → ℝ) :
    Annotated.value graph env 1949 = Annotated.value graph env 1537 * Annotated.value graph env 1848 := by
  simpa [Instr.value] using Annotated.value_at graph env 1949 (.mul 1537 1848)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1950 (env : ℕ → ℝ) :
    Annotated.value graph env 1950 = Annotated.value graph env 1853 * Annotated.value graph env 1846 := by
  simpa [Instr.value] using Annotated.value_at graph env 1950 (.mul 1853 1846)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1951 (env : ℕ → ℝ) :
    Annotated.value graph env 1951 = Annotated.value graph env 1949 + Annotated.value graph env 1950 := by
  simpa [Instr.value] using Annotated.value_at graph env 1951 (.add 1949 1950)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1952 (env : ℕ → ℝ) :
    Annotated.value graph env 1952 = Annotated.value graph env 1941 + Annotated.value graph env 1948 := by
  simpa [Instr.value] using Annotated.value_at graph env 1952 (.add 1941 1948)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1953 (env : ℕ → ℝ) :
    Annotated.value graph env 1953 = Annotated.value graph env 1944 + Annotated.value graph env 1951 := by
  simpa [Instr.value] using Annotated.value_at graph env 1953 (.add 1944 1951)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1954 (env : ℕ → ℝ) :
    Annotated.value graph env 1954 = Annotated.value graph env 1952 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1954 (.mul 1952 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1955 (env : ℕ → ℝ) :
    Annotated.value graph env 1955 = Annotated.value graph env 1953 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1955 (.mul 1953 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1956 (env : ℕ → ℝ) :
    Annotated.value graph env 1956 = -Annotated.value graph env 1955 := by
  simpa [Instr.value] using Annotated.value_at graph env 1956 (.neg 1955)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1957 (env : ℕ → ℝ) :
    Annotated.value graph env 1957 = Annotated.value graph env 1954 + Annotated.value graph env 1956 := by
  simpa [Instr.value] using Annotated.value_at graph env 1957 (.add 1954 1956)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1958 (env : ℕ → ℝ) :
    Annotated.value graph env 1958 = Annotated.value graph env 1952 * Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 1958 (.mul 1952 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1959 (env : ℕ → ℝ) :
    Annotated.value graph env 1959 = Annotated.value graph env 1953 * Annotated.value graph env 12 := by
  simpa [Instr.value] using Annotated.value_at graph env 1959 (.mul 1953 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1960 (env : ℕ → ℝ) :
    Annotated.value graph env 1960 = Annotated.value graph env 1958 + Annotated.value graph env 1959 := by
  simpa [Instr.value] using Annotated.value_at graph env 1960 (.add 1958 1959)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1961 (env : ℕ → ℝ) :
    Annotated.value graph env 1961 = -Annotated.value graph env 1960 := by
  simpa [Instr.value] using Annotated.value_at graph env 1961 (.neg 1960)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1962 (env : ℕ → ℝ) :
    Annotated.value graph env 1962 = -Annotated.value graph env 1957 := by
  simpa [Instr.value] using Annotated.value_at graph env 1962 (.neg 1957)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1963 (env : ℕ → ℝ) :
    Annotated.value graph env 1963 = Annotated.value graph env 1892 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1963 (.pow 1892 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1964 (env : ℕ → ℝ) :
    Annotated.value graph env 1964 = Annotated.value graph env 1892 * Annotated.value graph env 1896 := by
  simpa [Instr.value] using Annotated.value_at graph env 1964 (.mul 1892 1896)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1965 (env : ℕ → ℝ) :
    Annotated.value graph env 1965 = Annotated.value graph env 1896 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1965 (.pow 1896 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1966 (env : ℕ → ℝ) :
    Annotated.value graph env 1966 = Annotated.value graph env 1963 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1966 (.mul 1963 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1967 (env : ℕ → ℝ) :
    Annotated.value graph env 1967 = Annotated.value graph env 1964 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1967 (.mul 1964 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1968 (env : ℕ → ℝ) :
    Annotated.value graph env 1968 = Annotated.value graph env 1965 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1968 (.mul 1965 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1969 (env : ℕ → ℝ) :
    Annotated.value graph env 1969 = Annotated.value graph env 1911 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1969 (.pow 1911 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1970 (env : ℕ → ℝ) :
    Annotated.value graph env 1970 = Annotated.value graph env 1911 * Annotated.value graph env 1912 := by
  simpa [Instr.value] using Annotated.value_at graph env 1970 (.mul 1911 1912)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1971 (env : ℕ → ℝ) :
    Annotated.value graph env 1971 = Annotated.value graph env 1912 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1971 (.pow 1912 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1972 (env : ℕ → ℝ) :
    Annotated.value graph env 1972 = Annotated.value graph env 1969 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1972 (.mul 1969 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1973 (env : ℕ → ℝ) :
    Annotated.value graph env 1973 = Annotated.value graph env 1970 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1973 (.mul 1970 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1974 (env : ℕ → ℝ) :
    Annotated.value graph env 1974 = Annotated.value graph env 1971 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1974 (.mul 1971 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1975 (env : ℕ → ℝ) :
    Annotated.value graph env 1975 = Annotated.value graph env 1966 + Annotated.value graph env 1972 := by
  simpa [Instr.value] using Annotated.value_at graph env 1975 (.add 1966 1972)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1976 (env : ℕ → ℝ) :
    Annotated.value graph env 1976 = Annotated.value graph env 1967 + Annotated.value graph env 1973 := by
  simpa [Instr.value] using Annotated.value_at graph env 1976 (.add 1967 1973)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1977 (env : ℕ → ℝ) :
    Annotated.value graph env 1977 = Annotated.value graph env 1968 + Annotated.value graph env 1974 := by
  simpa [Instr.value] using Annotated.value_at graph env 1977 (.add 1968 1974)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1978 (env : ℕ → ℝ) :
    Annotated.value graph env 1978 = Annotated.value graph env 1933 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1978 (.pow 1933 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1979 (env : ℕ → ℝ) :
    Annotated.value graph env 1979 = Annotated.value graph env 1933 * Annotated.value graph env 1937 := by
  simpa [Instr.value] using Annotated.value_at graph env 1979 (.mul 1933 1937)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1980 (env : ℕ → ℝ) :
    Annotated.value graph env 1980 = Annotated.value graph env 1937 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1980 (.pow 1937 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1981 (env : ℕ → ℝ) :
    Annotated.value graph env 1981 = Annotated.value graph env 1978 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1981 (.mul 1978 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1982 (env : ℕ → ℝ) :
    Annotated.value graph env 1982 = Annotated.value graph env 1979 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1982 (.mul 1979 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1983 (env : ℕ → ℝ) :
    Annotated.value graph env 1983 = Annotated.value graph env 1980 * Annotated.value graph env 1198 := by
  simpa [Instr.value] using Annotated.value_at graph env 1983 (.mul 1980 1198)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1984 (env : ℕ → ℝ) :
    Annotated.value graph env 1984 = Annotated.value graph env 1961 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1984 (.pow 1961 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1985 (env : ℕ → ℝ) :
    Annotated.value graph env 1985 = Annotated.value graph env 1961 * Annotated.value graph env 1962 := by
  simpa [Instr.value] using Annotated.value_at graph env 1985 (.mul 1961 1962)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1986 (env : ℕ → ℝ) :
    Annotated.value graph env 1986 = Annotated.value graph env 1962 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 1986 (.pow 1962 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1987 (env : ℕ → ℝ) :
    Annotated.value graph env 1987 = Annotated.value graph env 1984 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1987 (.mul 1984 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1988 (env : ℕ → ℝ) :
    Annotated.value graph env 1988 = Annotated.value graph env 1985 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1988 (.mul 1985 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1989 (env : ℕ → ℝ) :
    Annotated.value graph env 1989 = Annotated.value graph env 1986 * Annotated.value graph env 1204 := by
  simpa [Instr.value] using Annotated.value_at graph env 1989 (.mul 1986 1204)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1990 (env : ℕ → ℝ) :
    Annotated.value graph env 1990 = Annotated.value graph env 1981 + Annotated.value graph env 1987 := by
  simpa [Instr.value] using Annotated.value_at graph env 1990 (.add 1981 1987)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1991 (env : ℕ → ℝ) :
    Annotated.value graph env 1991 = Annotated.value graph env 1982 + Annotated.value graph env 1988 := by
  simpa [Instr.value] using Annotated.value_at graph env 1991 (.add 1982 1988)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1992 (env : ℕ → ℝ) :
    Annotated.value graph env 1992 = Annotated.value graph env 1983 + Annotated.value graph env 1989 := by
  simpa [Instr.value] using Annotated.value_at graph env 1992 (.add 1983 1989)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1993 (env : ℕ → ℝ) :
    Annotated.value graph env 1993 = (50 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 1993 (.integer 50)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1994 (env : ℕ → ℝ) :
    Annotated.value graph env 1994 = 1 / Annotated.value graph env 1993 := by
  simpa [Instr.value] using Annotated.value_at graph env 1994 (.inv 1993 9)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1995 (env : ℕ → ℝ) :
    Annotated.value graph env 1995 = Annotated.value graph env 943 * Annotated.value graph env 1994 := by
  simpa [Instr.value] using Annotated.value_at graph env 1995 (.mul 943 1994)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1996 (env : ℕ → ℝ) :
    Annotated.value graph env 1996 = Annotated.value graph env 1975 * Annotated.value graph env 1995 := by
  simpa [Instr.value] using Annotated.value_at graph env 1996 (.mul 1975 1995)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1997 (env : ℕ → ℝ) :
    Annotated.value graph env 1997 = Annotated.value graph env 1976 * Annotated.value graph env 1995 := by
  simpa [Instr.value] using Annotated.value_at graph env 1997 (.mul 1976 1995)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1998 (env : ℕ → ℝ) :
    Annotated.value graph env 1998 = Annotated.value graph env 1977 * Annotated.value graph env 1995 := by
  simpa [Instr.value] using Annotated.value_at graph env 1998 (.mul 1977 1995)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_1999 (env : ℕ → ℝ) :
    Annotated.value graph env 1999 = Annotated.value graph env 1878 + Annotated.value graph env 1996 := by
  simpa [Instr.value] using Annotated.value_at graph env 1999 (.add 1878 1996)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2000 (env : ℕ → ℝ) :
    Annotated.value graph env 2000 = Annotated.value graph env 1879 + Annotated.value graph env 1997 := by
  simpa [Instr.value] using Annotated.value_at graph env 2000 (.add 1879 1997)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2001 (env : ℕ → ℝ) :
    Annotated.value graph env 2001 = Annotated.value graph env 1881 + Annotated.value graph env 1998 := by
  simpa [Instr.value] using Annotated.value_at graph env 2001 (.add 1881 1998)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2002 (env : ℕ → ℝ) :
    Annotated.value graph env 2002 = (51 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2002 (.integer 51)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2003 (env : ℕ → ℝ) :
    Annotated.value graph env 2003 = (2000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2003 (.integer 2000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2004 (env : ℕ → ℝ) :
    Annotated.value graph env 2004 = 1 / Annotated.value graph env 2003 := by
  simpa [Instr.value] using Annotated.value_at graph env 2004 (.inv 2003 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2005 (env : ℕ → ℝ) :
    Annotated.value graph env 2005 = Annotated.value graph env 2002 * Annotated.value graph env 2004 := by
  simpa [Instr.value] using Annotated.value_at graph env 2005 (.mul 2002 2004)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2006 (env : ℕ → ℝ) :
    Annotated.value graph env 2006 = Annotated.value graph env 1990 * Annotated.value graph env 2005 := by
  simpa [Instr.value] using Annotated.value_at graph env 2006 (.mul 1990 2005)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2007 (env : ℕ → ℝ) :
    Annotated.value graph env 2007 = Annotated.value graph env 1991 * Annotated.value graph env 2005 := by
  simpa [Instr.value] using Annotated.value_at graph env 2007 (.mul 1991 2005)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2008 (env : ℕ → ℝ) :
    Annotated.value graph env 2008 = Annotated.value graph env 1992 * Annotated.value graph env 2005 := by
  simpa [Instr.value] using Annotated.value_at graph env 2008 (.mul 1992 2005)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2009 (env : ℕ → ℝ) :
    Annotated.value graph env 2009 = Annotated.value graph env 1999 + Annotated.value graph env 2006 := by
  simpa [Instr.value] using Annotated.value_at graph env 2009 (.add 1999 2006)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2010 (env : ℕ → ℝ) :
    Annotated.value graph env 2010 = Annotated.value graph env 2000 + Annotated.value graph env 2007 := by
  simpa [Instr.value] using Annotated.value_at graph env 2010 (.add 2000 2007)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2011 (env : ℕ → ℝ) :
    Annotated.value graph env 2011 = Annotated.value graph env 2001 + Annotated.value graph env 2008 := by
  simpa [Instr.value] using Annotated.value_at graph env 2011 (.add 2001 2008)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2012 (env : ℕ → ℝ) :
    Annotated.value graph env 2012 = Annotated.value graph env 943 * Annotated.value graph env 1208 := by
  simpa [Instr.value] using Annotated.value_at graph env 2012 (.mul 943 1208)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2013 (env : ℕ → ℝ) :
    Annotated.value graph env 2013 = Annotated.value graph env 1341 * Annotated.value graph env 2012 := by
  simpa [Instr.value] using Annotated.value_at graph env 2013 (.mul 1341 2012)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2014 (env : ℕ → ℝ) :
    Annotated.value graph env 2014 = Annotated.value graph env 1342 * Annotated.value graph env 2012 := by
  simpa [Instr.value] using Annotated.value_at graph env 2014 (.mul 1342 2012)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2015 (env : ℕ → ℝ) :
    Annotated.value graph env 2015 = Annotated.value graph env 1343 * Annotated.value graph env 2012 := by
  simpa [Instr.value] using Annotated.value_at graph env 2015 (.mul 1343 2012)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2016 (env : ℕ → ℝ) :
    Annotated.value graph env 2016 = Annotated.value graph env 745 * Annotated.value graph env 1208 := by
  simpa [Instr.value] using Annotated.value_at graph env 2016 (.mul 745 1208)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2017 (env : ℕ → ℝ) :
    Annotated.value graph env 2017 = Annotated.value graph env 2009 * Annotated.value graph env 2016 := by
  simpa [Instr.value] using Annotated.value_at graph env 2017 (.mul 2009 2016)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2018 (env : ℕ → ℝ) :
    Annotated.value graph env 2018 = Annotated.value graph env 2010 * Annotated.value graph env 2016 := by
  simpa [Instr.value] using Annotated.value_at graph env 2018 (.mul 2010 2016)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2019 (env : ℕ → ℝ) :
    Annotated.value graph env 2019 = Annotated.value graph env 2011 * Annotated.value graph env 2016 := by
  simpa [Instr.value] using Annotated.value_at graph env 2019 (.mul 2011 2016)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2020 (env : ℕ → ℝ) :
    Annotated.value graph env 2020 = Annotated.value graph env 2013 + Annotated.value graph env 2017 := by
  simpa [Instr.value] using Annotated.value_at graph env 2020 (.add 2013 2017)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2021 (env : ℕ → ℝ) :
    Annotated.value graph env 2021 = Annotated.value graph env 2014 + Annotated.value graph env 2018 := by
  simpa [Instr.value] using Annotated.value_at graph env 2021 (.add 2014 2018)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2022 (env : ℕ → ℝ) :
    Annotated.value graph env 2022 = Annotated.value graph env 2015 + Annotated.value graph env 2019 := by
  simpa [Instr.value] using Annotated.value_at graph env 2022 (.add 2015 2019)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2023 (env : ℕ → ℝ) :
    Annotated.value graph env 2023 = 1 / Annotated.value graph env 276 := by
  simpa [Instr.value] using Annotated.value_at graph env 2023 (.inv 276 11)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2024 (env : ℕ → ℝ) :
    Annotated.value graph env 2024 = Annotated.value graph env 274 * Annotated.value graph env 2023 := by
  simpa [Instr.value] using Annotated.value_at graph env 2024 (.mul 274 2023)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2025 (env : ℕ → ℝ) :
    Annotated.value graph env 2025 = -Annotated.value graph env 2024 := by
  simpa [Instr.value] using Annotated.value_at graph env 2025 (.neg 2024)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2026 (env : ℕ → ℝ) :
    Annotated.value graph env 2026 = Annotated.value graph env 2020 + Annotated.value graph env 2025 := by
  simpa [Instr.value] using Annotated.value_at graph env 2026 (.add 2020 2025)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2027 (env : ℕ → ℝ) :
    Annotated.value graph env 2027 = Annotated.value graph env 2022 + Annotated.value graph env 2025 := by
  simpa [Instr.value] using Annotated.value_at graph env 2027 (.add 2022 2025)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2028 (env : ℕ → ℝ) :
    Annotated.value graph env 2028 = Annotated.value graph env 2026 * Annotated.value graph env 2027 := by
  simpa [Instr.value] using Annotated.value_at graph env 2028 (.mul 2026 2027)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2029 (env : ℕ → ℝ) :
    Annotated.value graph env 2029 = Annotated.value graph env 2021 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2029 (.pow 2021 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2030 (env : ℕ → ℝ) :
    Annotated.value graph env 2030 = -Annotated.value graph env 2029 := by
  simpa [Instr.value] using Annotated.value_at graph env 2030 (.neg 2029)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2031 (env : ℕ → ℝ) :
    Annotated.value graph env 2031 = Annotated.value graph env 2028 + Annotated.value graph env 2030 := by
  simpa [Instr.value] using Annotated.value_at graph env 2031 (.add 2028 2030)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2032 (env : ℕ → ℝ) :
    Annotated.value graph env 2032 = 1 / Annotated.value graph env 631 := by
  simpa [Instr.value] using Annotated.value_at graph env 2032 (.inv 631 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2033 (env : ℕ → ℝ) :
    Annotated.value graph env 2033 = Annotated.value graph env 276 * Annotated.value graph env 2032 := by
  simpa [Instr.value] using Annotated.value_at graph env 2033 (.mul 276 2032)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2034 (env : ℕ → ℝ) :
    Annotated.value graph env 2034 = Annotated.value graph env 1341 * Annotated.value graph env 2033 := by
  simpa [Instr.value] using Annotated.value_at graph env 2034 (.mul 1341 2033)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2035 (env : ℕ → ℝ) :
    Annotated.value graph env 2035 = Annotated.value graph env 1342 * Annotated.value graph env 2033 := by
  simpa [Instr.value] using Annotated.value_at graph env 2035 (.mul 1342 2033)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2036 (env : ℕ → ℝ) :
    Annotated.value graph env 2036 = Annotated.value graph env 1343 * Annotated.value graph env 2033 := by
  simpa [Instr.value] using Annotated.value_at graph env 2036 (.mul 1343 2033)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2037 (env : ℕ → ℝ) :
    Annotated.value graph env 2037 = Annotated.value graph env 943 * Annotated.value graph env 2032 := by
  simpa [Instr.value] using Annotated.value_at graph env 2037 (.mul 943 2032)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2038 (env : ℕ → ℝ) :
    Annotated.value graph env 2038 = Annotated.value graph env 2009 * Annotated.value graph env 2037 := by
  simpa [Instr.value] using Annotated.value_at graph env 2038 (.mul 2009 2037)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2039 (env : ℕ → ℝ) :
    Annotated.value graph env 2039 = Annotated.value graph env 2010 * Annotated.value graph env 2037 := by
  simpa [Instr.value] using Annotated.value_at graph env 2039 (.mul 2010 2037)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2040 (env : ℕ → ℝ) :
    Annotated.value graph env 2040 = Annotated.value graph env 2011 * Annotated.value graph env 2037 := by
  simpa [Instr.value] using Annotated.value_at graph env 2040 (.mul 2011 2037)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2041 (env : ℕ → ℝ) :
    Annotated.value graph env 2041 = Annotated.value graph env 2034 + Annotated.value graph env 2038 := by
  simpa [Instr.value] using Annotated.value_at graph env 2041 (.add 2034 2038)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2042 (env : ℕ → ℝ) :
    Annotated.value graph env 2042 = Annotated.value graph env 2035 + Annotated.value graph env 2039 := by
  simpa [Instr.value] using Annotated.value_at graph env 2042 (.add 2035 2039)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2043 (env : ℕ → ℝ) :
    Annotated.value graph env 2043 = Annotated.value graph env 2036 + Annotated.value graph env 2040 := by
  simpa [Instr.value] using Annotated.value_at graph env 2043 (.add 2036 2040)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2044 (env : ℕ → ℝ) :
    Annotated.value graph env 2044 = Annotated.value graph env 2041 + Annotated.value graph env 2025 := by
  simpa [Instr.value] using Annotated.value_at graph env 2044 (.add 2041 2025)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2045 (env : ℕ → ℝ) :
    Annotated.value graph env 2045 = Annotated.value graph env 2043 + Annotated.value graph env 2025 := by
  simpa [Instr.value] using Annotated.value_at graph env 2045 (.add 2043 2025)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2046 (env : ℕ → ℝ) :
    Annotated.value graph env 2046 = Annotated.value graph env 2044 * Annotated.value graph env 2045 := by
  simpa [Instr.value] using Annotated.value_at graph env 2046 (.mul 2044 2045)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2047 (env : ℕ → ℝ) :
    Annotated.value graph env 2047 = Annotated.value graph env 2042 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2047 (.pow 2042 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2048 (env : ℕ → ℝ) :
    Annotated.value graph env 2048 = -Annotated.value graph env 2047 := by
  simpa [Instr.value] using Annotated.value_at graph env 2048 (.neg 2047)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_2049 (env : ℕ → ℝ) :
    Annotated.value graph env 2049 = Annotated.value graph env 2046 + Annotated.value graph env 2048 := by
  simpa [Instr.value] using Annotated.value_at graph env 2049 (.add 2046 2048)
    (by decide +kernel)
    (by simp [Instr.refs])

end Erdos513.Certificates.Spectral
