import Erdos513.Certificates.SpectralWeightData
import Erdos513.Certificates.SpectralInfinite

/-! Exact meaning of the additional Section12 weight tests. The new graph
has the original graph as an unchanged prefix. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos513.Certificates.SpectralWeight
open Erdos513.Certificates.IntervalKernel Erdos513.SpectralFormulas

theorem value_prefix (env : ℕ → ℝ) (i : ℕ) (hi : i < 2050) :
    Annotated.value graph env i = Annotated.value Spectral.graph env i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
      conv_lhs => rw [Annotated.value]
      conv_rhs => rw [Annotated.value]
      have hg : graph.node i = Spectral.graph.node i := by simp [graph,hi]
      rw [hg]
      cases hnode : Spectral.graph.node i with
      | none => rfl
      | some inst =>
          apply Instr.value_congr
          intro j _
          by_cases hj : j < i
          · simp only [dite_eq_left hj, ih j hj (by omega)]
          · simp only [dite_eq_right hj]

noncomputable def realGradient (r : Raw) : ℝ := 2*(star r.H*r.U).re

theorem weight_node_2050 (env : ℕ → ℝ) :
    Annotated.value graph env 2050 = -Annotated.value Spectral.graph env 1892 := by
  simpa [Instr.value, value_prefix env 1892 (by decide)] using
    Annotated.value_at graph env 2050 (.neg 1892)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2051 (env : ℕ → ℝ) :
    Annotated.value graph env 2051 = Annotated.value graph env 2050 * Annotated.value Spectral.graph env 2016 := by
  simpa [Instr.value, value_prefix env 2016 (by decide)] using
    Annotated.value_at graph env 2051 (.mul 2050 2016)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2052 (env : ℕ → ℝ) :
    Annotated.value graph env 2052 = Annotated.value Spectral.graph env 1225 * Annotated.value Spectral.graph env 2012 := by
  simpa [Instr.value, value_prefix env 1225 (by decide), value_prefix env 2012 (by decide)] using
    Annotated.value_at graph env 2052 (.mul 1225 2012)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2053 (env : ℕ → ℝ) :
    Annotated.value graph env 2053 = -Annotated.value graph env 2052 := by
  simpa [Instr.value] using
    Annotated.value_at graph env 2053 (.neg 2052)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2054 (env : ℕ → ℝ) :
    Annotated.value graph env 2054 = Annotated.value graph env 2051 + Annotated.value graph env 2053 := by
  simpa [Instr.value] using
    Annotated.value_at graph env 2054 (.add 2051 2053)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2055 (env : ℕ → ℝ) :
    Annotated.value graph env 2055 = Annotated.value Spectral.graph env 1225 * Annotated.value Spectral.graph env 2033 := by
  simpa [Instr.value, value_prefix env 1225 (by decide), value_prefix env 2033 (by decide)] using
    Annotated.value_at graph env 2055 (.mul 1225 2033)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2056 (env : ℕ → ℝ) :
    Annotated.value graph env 2056 = Annotated.value graph env 2050 * Annotated.value Spectral.graph env 2037 := by
  simpa [Instr.value, value_prefix env 2037 (by decide)] using
    Annotated.value_at graph env 2056 (.mul 2050 2037)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2057 (env : ℕ → ℝ) :
    Annotated.value graph env 2057 = -Annotated.value graph env 2056 := by
  simpa [Instr.value] using
    Annotated.value_at graph env 2057 (.neg 2056)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2058 (env : ℕ → ℝ) :
    Annotated.value graph env 2058 = Annotated.value graph env 2055 + Annotated.value graph env 2057 := by
  simpa [Instr.value] using
    Annotated.value_at graph env 2058 (.add 2055 2057)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2059 (env : ℕ → ℝ) :
    Annotated.value graph env 2059 = Annotated.value Spectral.graph env 1541 ^ 2 := by
  simpa [Instr.value, value_prefix env 1541 (by decide)] using
    Annotated.value_at graph env 2059 (.pow 1541 2)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2060 (env : ℕ → ℝ) :
    Annotated.value graph env 2060 = Annotated.value Spectral.graph env 1543 ^ 2 := by
  simpa [Instr.value, value_prefix env 1543 (by decide)] using
    Annotated.value_at graph env 2060 (.pow 1543 2)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2061 (env : ℕ → ℝ) :
    Annotated.value graph env 2061 = Annotated.value graph env 2059 + Annotated.value graph env 2060 := by
  simpa [Instr.value] using
    Annotated.value_at graph env 2061 (.add 2059 2060)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2062 (env : ℕ → ℝ) :
    Annotated.value graph env 2062 = (36:ℝ) := by
  simpa [Instr.value] using
    Annotated.value_at graph env 2062 (.integer 36)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2063 (env : ℕ → ℝ) :
    Annotated.value graph env 2063 = Annotated.value graph env 2062 * Annotated.value Spectral.graph env 1208 := by
  simpa [Instr.value, value_prefix env 1208 (by decide)] using
    Annotated.value_at graph env 2063 (.mul 2062 1208)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2064 (env : ℕ → ℝ) :
    Annotated.value graph env 2064 = -Annotated.value graph env 2061 := by
  simpa [Instr.value] using
    Annotated.value_at graph env 2064 (.neg 2061)
      (by decide +kernel) (by simp [Instr.refs])

theorem weight_node_2065 (env : ℕ → ℝ) :
    Annotated.value graph env 2065 = Annotated.value graph env 2063 + Annotated.value graph env 2064 := by
  simpa [Instr.value] using
    Annotated.value_at graph env 2065 (.add 2063 2064)
      (by decide +kernel) (by simp [Instr.refs])

theorem test_g0 (env : ℕ → ℝ) :
    Annotated.value graph env 1225 = realGradient (Spectral.graphZeroRaw env) := by
  simp only [realGradient, Spectral.graphZeroRaw, Spectral.graphInteriorRaw,
    Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  simp only [value_prefix env 1225 (by decide), Spectral.graph_node_1225, Spectral.graph_node_1224, Spectral.graph_node_1223, Spectral.graph_node_1222, Spectral.graph_node_1221, Spectral.graph_node_1220, Spectral.graph_node_1219, Spectral.graph_node_1218, Spectral.graph_node_1217, Spectral.graph_node_1216, Spectral.graph_node_1215, Spectral.graph_node_1178, Spectral.graph_node_12, Spectral.graph_node_5]
  norm_num
  ring

theorem test_neg_g1 (env : ℕ → ℝ) :
    Annotated.value graph env 2050 = -(realGradient (Spectral.graphInteriorRaw env)) := by
  simp only [realGradient, Spectral.graphZeroRaw, Spectral.graphInteriorRaw,
    Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  simp only [weight_node_2050, Spectral.graph_node_1892, Spectral.graph_node_1891, Spectral.graph_node_1890, Spectral.graph_node_1889, Spectral.graph_node_1888, Spectral.graph_node_1887, Spectral.graph_node_1886, Spectral.graph_node_1885, Spectral.graph_node_1884, Spectral.graph_node_1883, Spectral.graph_node_1882, Spectral.graph_node_1853, Spectral.graph_node_12, Spectral.graph_node_5]
  norm_num
  ring

theorem test_weight_lower (env : ℕ → ℝ) :
    Annotated.value graph env 2054 = (18/25)*(-(realGradient (Spectral.graphInteriorRaw env)))-(7/25)*(realGradient (Spectral.graphZeroRaw env)) := by
  simp only [realGradient, Spectral.graphZeroRaw, Spectral.graphInteriorRaw,
    Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  simp only [weight_node_2054, weight_node_2053, weight_node_2052, weight_node_2051, weight_node_2050, Spectral.graph_node_2016, Spectral.graph_node_2012, Spectral.graph_node_1892, Spectral.graph_node_1891, Spectral.graph_node_1890, Spectral.graph_node_1889, Spectral.graph_node_1888, Spectral.graph_node_1887, Spectral.graph_node_1886, Spectral.graph_node_1885, Spectral.graph_node_1884, Spectral.graph_node_1883, Spectral.graph_node_1882, Spectral.graph_node_1853, Spectral.graph_node_1225, Spectral.graph_node_1224, Spectral.graph_node_1223, Spectral.graph_node_1222, Spectral.graph_node_1221, Spectral.graph_node_1220, Spectral.graph_node_1219, Spectral.graph_node_1218, Spectral.graph_node_1217, Spectral.graph_node_1216, Spectral.graph_node_1215, Spectral.graph_node_1208, Spectral.graph_node_1207, Spectral.graph_node_1178, Spectral.graph_node_943, Spectral.graph_node_745, Spectral.graph_node_12, Spectral.graph_node_5]
  norm_num
  ring

theorem test_weight_upper (env : ℕ → ℝ) :
    Annotated.value graph env 2058 = (3/10)*(realGradient (Spectral.graphZeroRaw env))-(7/10)*(-(realGradient (Spectral.graphInteriorRaw env))) := by
  simp only [realGradient, Spectral.graphZeroRaw, Spectral.graphInteriorRaw,
    Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  simp only [weight_node_2058, weight_node_2057, weight_node_2056, weight_node_2055, weight_node_2050, Spectral.graph_node_2037, Spectral.graph_node_2033, Spectral.graph_node_2032, Spectral.graph_node_1892, Spectral.graph_node_1891, Spectral.graph_node_1890, Spectral.graph_node_1889, Spectral.graph_node_1888, Spectral.graph_node_1887, Spectral.graph_node_1886, Spectral.graph_node_1885, Spectral.graph_node_1884, Spectral.graph_node_1883, Spectral.graph_node_1882, Spectral.graph_node_1853, Spectral.graph_node_1225, Spectral.graph_node_1224, Spectral.graph_node_1223, Spectral.graph_node_1222, Spectral.graph_node_1221, Spectral.graph_node_1220, Spectral.graph_node_1219, Spectral.graph_node_1218, Spectral.graph_node_1217, Spectral.graph_node_1216, Spectral.graph_node_1215, Spectral.graph_node_1178, Spectral.graph_node_943, Spectral.graph_node_631, Spectral.graph_node_276, Spectral.graph_node_12, Spectral.graph_node_5]
  norm_num
  ring

theorem test_Hp_square (env : ℕ → ℝ) :
    Annotated.value graph env 2065 = (36/25)-Complex.normSq (Spectral.graphInteriorRaw env).Hp := by
  simp only [realGradient, Spectral.graphZeroRaw, Spectral.graphInteriorRaw,
    Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  simp only [weight_node_2065, weight_node_2064, weight_node_2063, weight_node_2062, weight_node_2061, weight_node_2060, weight_node_2059, Spectral.graph_node_1208, Spectral.graph_node_1207]
  norm_num
  ring

end Erdos513.Certificates.SpectralWeight
