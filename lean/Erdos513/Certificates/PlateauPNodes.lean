import Erdos513.Certificates.PlateauPData

/-! Exact covered-domain certificate for Section 6's radial Schur test P.
The generated data are untrusted; all finite acceptance claims are checked
by the kernel, and the complete rectangular cover is proved explicitly. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.PlateauP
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
    Annotated.value graph env 2 = (10000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2 (.integer 10000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_3 (env : ℕ → ℝ) :
    Annotated.value graph env 3 = (19241 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 3 (.integer 19241)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_4 (env : ℕ → ℝ) :
    Annotated.value graph env 4 = 1 / Annotated.value graph env 3 := by
  simpa [Instr.value] using Annotated.value_at graph env 4 (.inv 3 0)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_5 (env : ℕ → ℝ) :
    Annotated.value graph env 5 = Annotated.value graph env 2 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 5 (.mul 2 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_6 (env : ℕ → ℝ) :
    Annotated.value graph env 6 = Annotated.value graph env 0 + Annotated.value graph env 5 := by
  simpa [Instr.value] using Annotated.value_at graph env 6 (.add 0 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_7 (env : ℕ → ℝ) :
    Annotated.value graph env 7 = (77806081 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 7 (.integer 77806081)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_8 (env : ℕ → ℝ) :
    Annotated.value graph env 8 = (329021100 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 8 (.integer 329021100)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_9 (env : ℕ → ℝ) :
    Annotated.value graph env 9 = 1 / Annotated.value graph env 8 := by
  simpa [Instr.value] using Annotated.value_at graph env 9 (.inv 8 1)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_10 (env : ℕ → ℝ) :
    Annotated.value graph env 10 = Annotated.value graph env 7 * Annotated.value graph env 9 := by
  simpa [Instr.value] using Annotated.value_at graph env 10 (.mul 7 9)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_11 (env : ℕ → ℝ) :
    Annotated.value graph env 11 = 1 / Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 11 (.inv 10 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_12 (env : ℕ → ℝ) :
    Annotated.value graph env 12 = Annotated.value graph env 6 * Annotated.value graph env 11 := by
  simpa [Instr.value] using Annotated.value_at graph env 12 (.mul 6 11)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_13 (env : ℕ → ℝ) :
    Annotated.value graph env 13 = ((-20000) : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 13 (.integer (-20000))
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_14 (env : ℕ → ℝ) :
    Annotated.value graph env 14 = Annotated.value graph env 13 * Annotated.value graph env 4 := by
  simpa [Instr.value] using Annotated.value_at graph env 14 (.mul 13 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_15 (env : ℕ → ℝ) :
    Annotated.value graph env 15 = Annotated.value graph env 0 * Annotated.value graph env 14 := by
  simpa [Instr.value] using Annotated.value_at graph env 15 (.mul 0 14)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_16 (env : ℕ → ℝ) :
    Annotated.value graph env 16 = (100000000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 16 (.integer 100000000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_17 (env : ℕ → ℝ) :
    Annotated.value graph env 17 = (370216081 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 17 (.integer 370216081)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_18 (env : ℕ → ℝ) :
    Annotated.value graph env 18 = 1 / Annotated.value graph env 17 := by
  simpa [Instr.value] using Annotated.value_at graph env 18 (.inv 17 3)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_19 (env : ℕ → ℝ) :
    Annotated.value graph env 19 = Annotated.value graph env 16 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 19 (.mul 16 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_20 (env : ℕ → ℝ) :
    Annotated.value graph env 20 = -Annotated.value graph env 19 := by
  simpa [Instr.value] using Annotated.value_at graph env 20 (.neg 19)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_21 (env : ℕ → ℝ) :
    Annotated.value graph env 21 = Annotated.value graph env 15 + Annotated.value graph env 20 := by
  simpa [Instr.value] using Annotated.value_at graph env 21 (.add 15 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_22 (env : ℕ → ℝ) :
    Annotated.value graph env 22 = Annotated.value graph env 12 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 22 (.pow 12 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_23 (env : ℕ → ℝ) :
    Annotated.value graph env 23 = Annotated.value graph env 7 * Annotated.value graph env 18 := by
  simpa [Instr.value] using Annotated.value_at graph env 23 (.mul 7 18)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_24 (env : ℕ → ℝ) :
    Annotated.value graph env 24 = Annotated.value graph env 22 * Annotated.value graph env 23 := by
  simpa [Instr.value] using Annotated.value_at graph env 24 (.mul 22 23)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_25 (env : ℕ → ℝ) :
    Annotated.value graph env 25 = -Annotated.value graph env 24 := by
  simpa [Instr.value] using Annotated.value_at graph env 25 (.neg 24)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_26 (env : ℕ → ℝ) :
    Annotated.value graph env 26 = Annotated.value graph env 21 + Annotated.value graph env 25 := by
  simpa [Instr.value] using Annotated.value_at graph env 26 (.add 21 25)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_27 (env : ℕ → ℝ) :
    Annotated.value graph env 27 = (1 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 27 (.integer 1)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_28 (env : ℕ → ℝ) :
    Annotated.value graph env 28 = -Annotated.value graph env 22 := by
  simpa [Instr.value] using Annotated.value_at graph env 28 (.neg 22)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_29 (env : ℕ → ℝ) :
    Annotated.value graph env 29 = Annotated.value graph env 27 + Annotated.value graph env 28 := by
  simpa [Instr.value] using Annotated.value_at graph env 29 (.add 27 28)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_30 (env : ℕ → ℝ) :
    Annotated.value graph env 30 = Annotated.value graph env 29 * Annotated.value graph env 10 := by
  simpa [Instr.value] using Annotated.value_at graph env 30 (.mul 29 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_31 (env : ℕ → ℝ) :
    Annotated.value graph env 31 = Annotated.value graph env 0 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 31 (.pow 0 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_32 (env : ℕ → ℝ) :
    Annotated.value graph env 32 = (1681 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 32 (.integer 1681)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_33 (env : ℕ → ℝ) :
    Annotated.value graph env 33 = 1 / Annotated.value graph env 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 33 (.inv 2 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_34 (env : ℕ → ℝ) :
    Annotated.value graph env 34 = Annotated.value graph env 32 * Annotated.value graph env 33 := by
  simpa [Instr.value] using Annotated.value_at graph env 34 (.mul 32 33)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_35 (env : ℕ → ℝ) :
    Annotated.value graph env 35 = 1 / Annotated.value graph env 34 := by
  simpa [Instr.value] using Annotated.value_at graph env 35 (.inv 34 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_36 (env : ℕ → ℝ) :
    Annotated.value graph env 36 = Annotated.value graph env 31 * Annotated.value graph env 35 := by
  simpa [Instr.value] using Annotated.value_at graph env 36 (.mul 31 35)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_37 (env : ℕ → ℝ) :
    Annotated.value graph env 37 = (189 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 37 (.integer 189)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_38 (env : ℕ → ℝ) :
    Annotated.value graph env 38 = (250 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 38 (.integer 250)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_39 (env : ℕ → ℝ) :
    Annotated.value graph env 39 = 1 / Annotated.value graph env 38 := by
  simpa [Instr.value] using Annotated.value_at graph env 39 (.inv 38 6)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_40 (env : ℕ → ℝ) :
    Annotated.value graph env 40 = Annotated.value graph env 37 * Annotated.value graph env 39 := by
  simpa [Instr.value] using Annotated.value_at graph env 40 (.mul 37 39)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_41 (env : ℕ → ℝ) :
    Annotated.value graph env 41 = -Annotated.value graph env 36 := by
  simpa [Instr.value] using Annotated.value_at graph env 41 (.neg 36)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_42 (env : ℕ → ℝ) :
    Annotated.value graph env 42 = Annotated.value graph env 40 + Annotated.value graph env 41 := by
  simpa [Instr.value] using Annotated.value_at graph env 42 (.add 40 41)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_43 (env : ℕ → ℝ) :
    Annotated.value graph env 43 = Annotated.value graph env 1 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 43 (.pow 1 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_44 (env : ℕ → ℝ) :
    Annotated.value graph env 44 = (2825761 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 44 (.integer 2825761)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_45 (env : ℕ → ℝ) :
    Annotated.value graph env 45 = 1 / Annotated.value graph env 16 := by
  simpa [Instr.value] using Annotated.value_at graph env 45 (.inv 16 7)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_46 (env : ℕ → ℝ) :
    Annotated.value graph env 46 = Annotated.value graph env 44 * Annotated.value graph env 45 := by
  simpa [Instr.value] using Annotated.value_at graph env 46 (.mul 44 45)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_47 (env : ℕ → ℝ) :
    Annotated.value graph env 47 = 1 / Annotated.value graph env 46 := by
  simpa [Instr.value] using Annotated.value_at graph env 47 (.inv 46 8)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_48 (env : ℕ → ℝ) :
    Annotated.value graph env 48 = Annotated.value graph env 43 * Annotated.value graph env 47 := by
  simpa [Instr.value] using Annotated.value_at graph env 48 (.mul 43 47)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_49 (env : ℕ → ℝ) :
    Annotated.value graph env 49 = -Annotated.value graph env 48 := by
  simpa [Instr.value] using Annotated.value_at graph env 49 (.neg 48)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_50 (env : ℕ → ℝ) :
    Annotated.value graph env 50 = Annotated.value graph env 42 + Annotated.value graph env 49 := by
  simpa [Instr.value] using Annotated.value_at graph env 50 (.add 42 49)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_51 (env : ℕ → ℝ) :
    Annotated.value graph env 51 = (4 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 51 (.integer 4)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_52 (env : ℕ → ℝ) :
    Annotated.value graph env 52 = (5 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 52 (.integer 5)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_53 (env : ℕ → ℝ) :
    Annotated.value graph env 53 = 1 / Annotated.value graph env 52 := by
  simpa [Instr.value] using Annotated.value_at graph env 53 (.inv 52 9)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_54 (env : ℕ → ℝ) :
    Annotated.value graph env 54 = Annotated.value graph env 51 * Annotated.value graph env 53 := by
  simpa [Instr.value] using Annotated.value_at graph env 54 (.mul 51 53)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_55 (env : ℕ → ℝ) :
    Annotated.value graph env 55 = Annotated.value graph env 1 * Annotated.value graph env 54 := by
  simpa [Instr.value] using Annotated.value_at graph env 55 (.mul 1 54)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_56 (env : ℕ → ℝ) :
    Annotated.value graph env 56 = (20 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 56 (.integer 20)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_57 (env : ℕ → ℝ) :
    Annotated.value graph env 57 = 1 / Annotated.value graph env 56 := by
  simpa [Instr.value] using Annotated.value_at graph env 57 (.inv 56 10)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_58 (env : ℕ → ℝ) :
    Annotated.value graph env 58 = Annotated.value graph env 27 * Annotated.value graph env 57 := by
  simpa [Instr.value] using Annotated.value_at graph env 58 (.mul 27 57)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_59 (env : ℕ → ℝ) :
    Annotated.value graph env 59 = -Annotated.value graph env 55 := by
  simpa [Instr.value] using Annotated.value_at graph env 59 (.neg 55)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_60 (env : ℕ → ℝ) :
    Annotated.value graph env 60 = Annotated.value graph env 58 + Annotated.value graph env 59 := by
  simpa [Instr.value] using Annotated.value_at graph env 60 (.add 58 59)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_61 (env : ℕ → ℝ) :
    Annotated.value graph env 61 = -Annotated.value graph env 27 := by
  simpa [Instr.value] using Annotated.value_at graph env 61 (.neg 27)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_62 (env : ℕ → ℝ) :
    Annotated.value graph env 62 = Annotated.value graph env 22 + Annotated.value graph env 61 := by
  simpa [Instr.value] using Annotated.value_at graph env 62 (.add 22 61)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_63 (env : ℕ → ℝ) :
    Annotated.value graph env 63 = -Annotated.value graph env 1 := by
  simpa [Instr.value] using Annotated.value_at graph env 63 (.neg 1)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_64 (env : ℕ → ℝ) :
    Annotated.value graph env 64 = Annotated.value graph env 26 + Annotated.value graph env 63 := by
  simpa [Instr.value] using Annotated.value_at graph env 64 (.add 26 63)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_65 (env : ℕ → ℝ) :
    Annotated.value graph env 65 = -Annotated.value graph env 30 := by
  simpa [Instr.value] using Annotated.value_at graph env 65 (.neg 30)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_66 (env : ℕ → ℝ) :
    Annotated.value graph env 66 = Annotated.value graph env 64 + Annotated.value graph env 65 := by
  simpa [Instr.value] using Annotated.value_at graph env 66 (.add 64 65)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_67 (env : ℕ → ℝ) :
    Annotated.value graph env 67 = -Annotated.value graph env 26 := by
  simpa [Instr.value] using Annotated.value_at graph env 67 (.neg 26)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_68 (env : ℕ → ℝ) :
    Annotated.value graph env 68 = Annotated.value graph env 1 + Annotated.value graph env 67 := by
  simpa [Instr.value] using Annotated.value_at graph env 68 (.add 1 67)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_69 (env : ℕ → ℝ) :
    Annotated.value graph env 69 = Annotated.value graph env 68 + Annotated.value graph env 65 := by
  simpa [Instr.value] using Annotated.value_at graph env 69 (.add 68 65)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_70 (env : ℕ → ℝ) :
    Annotated.value graph env 70 = -Annotated.value graph env 50 := by
  simpa [Instr.value] using Annotated.value_at graph env 70 (.neg 50)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_71 (env : ℕ → ℝ) :
    Annotated.value graph env 71 = Annotated.value graph env 60 ^ 2 := by
  simpa [Instr.value] using Annotated.value_at graph env 71 (.pow 60 2)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_72 (env : ℕ → ℝ) :
    Annotated.value graph env 72 = (4750104241 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 72 (.integer 4750104241)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_73 (env : ℕ → ℝ) :
    Annotated.value graph env 73 = (1000000000000 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 73 (.integer 1000000000000)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_74 (env : ℕ → ℝ) :
    Annotated.value graph env 74 = 1 / Annotated.value graph env 73 := by
  simpa [Instr.value] using Annotated.value_at graph env 74 (.inv 73 11)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_75 (env : ℕ → ℝ) :
    Annotated.value graph env 75 = Annotated.value graph env 72 * Annotated.value graph env 74 := by
  simpa [Instr.value] using Annotated.value_at graph env 75 (.mul 72 74)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_76 (env : ℕ → ℝ) :
    Annotated.value graph env 76 = Annotated.value graph env 50 * Annotated.value graph env 75 := by
  simpa [Instr.value] using Annotated.value_at graph env 76 (.mul 50 75)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_77 (env : ℕ → ℝ) :
    Annotated.value graph env 77 = (8319 : ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 77 (.integer 8319)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_78 (env : ℕ → ℝ) :
    Annotated.value graph env 78 = Annotated.value graph env 77 * Annotated.value graph env 33 := by
  simpa [Instr.value] using Annotated.value_at graph env 78 (.mul 77 33)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_79 (env : ℕ → ℝ) :
    Annotated.value graph env 79 = 1 / Annotated.value graph env 78 := by
  simpa [Instr.value] using Annotated.value_at graph env 79 (.inv 78 12)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_80 (env : ℕ → ℝ) :
    Annotated.value graph env 80 = Annotated.value graph env 76 * Annotated.value graph env 79 := by
  simpa [Instr.value] using Annotated.value_at graph env 80 (.mul 76 79)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_81 (env : ℕ → ℝ) :
    Annotated.value graph env 81 = -Annotated.value graph env 80 := by
  simpa [Instr.value] using Annotated.value_at graph env 81 (.neg 80)
    (by decide +kernel)
    (by simp [Instr.refs])

theorem graph_node_82 (env : ℕ → ℝ) :
    Annotated.value graph env 82 = Annotated.value graph env 71 + Annotated.value graph env 81 := by
  simpa [Instr.value] using Annotated.value_at graph env 82 (.add 71 81)
    (by decide +kernel)
    (by simp [Instr.refs])

end Erdos513.Certificates.PlateauP
