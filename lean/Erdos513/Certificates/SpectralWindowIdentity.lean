import Erdos513.Certificates.SpectralWindowData
import Erdos513.Certificates.SpectralFiniteIdentity
import Erdos513.RawSecondDerivative

/-! Exact finite formulas for the angular-window graph. All proposed norm
bounds remain explicit real inputs until their squared bounds are checked. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.unusedSimpArgs false

namespace Erdos513.Certificates.SpectralWindows
open Erdos513.Certificates.IntervalKernel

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

theorem window_node_2050 (env : ℕ → ℝ) :
    Annotated.value graph env 2050 = Annotated.value Spectral.graph env 1392*Annotated.value Spectral.graph env 353 := by
  simpa [Instr.value, value_prefix env 1392 (by decide), value_prefix env 353 (by decide)] using Annotated.value_at graph env 2050 (.mul 1392 353)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2051 (env : ℕ → ℝ) :
    Annotated.value graph env 2051 = Annotated.value Spectral.graph env 4*Annotated.value graph env 2050 := by
  simpa [Instr.value, value_prefix env 4 (by decide)] using Annotated.value_at graph env 2051 (.mul 4 2050)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2052 (env : ℕ → ℝ) :
    Annotated.value graph env 2052 = Annotated.value graph env 2051+Annotated.value Spectral.graph env 346 := by
  simpa [Instr.value, value_prefix env 346 (by decide)] using Annotated.value_at graph env 2052 (.add 2051 346)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2053 (env : ℕ → ℝ) :
    Annotated.value graph env 2053 = Annotated.value Spectral.graph env 5*Annotated.value graph env 2050 := by
  simpa [Instr.value, value_prefix env 5 (by decide)] using Annotated.value_at graph env 2053 (.mul 5 2050)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2054 (env : ℕ → ℝ) :
    Annotated.value graph env 2054 = Annotated.value Spectral.graph env 348+Annotated.value graph env 2053 := by
  simpa [Instr.value, value_prefix env 348 (by decide)] using Annotated.value_at graph env 2054 (.add 348 2053)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2055 (env : ℕ → ℝ) :
    Annotated.value graph env 2055 = Annotated.value Spectral.graph env 5+Annotated.value graph env 2052 := by
  simpa [Instr.value, value_prefix env 5 (by decide)] using Annotated.value_at graph env 2055 (.add 5 2052)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2056 (env : ℕ → ℝ) :
    Annotated.value graph env 2056 = Annotated.value Spectral.graph env 5+Annotated.value graph env 2054 := by
  simpa [Instr.value, value_prefix env 5 (by decide)] using Annotated.value_at graph env 2056 (.add 5 2054)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2057 (env : ℕ → ℝ) :
    Annotated.value graph env 2057 = Annotated.value Spectral.graph env 1393*Annotated.value Spectral.graph env 425 := by
  simpa [Instr.value, value_prefix env 1393 (by decide), value_prefix env 425 (by decide)] using Annotated.value_at graph env 2057 (.mul 1393 425)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2058 (env : ℕ → ℝ) :
    Annotated.value graph env 2058 = Annotated.value Spectral.graph env 25*Annotated.value graph env 2057 := by
  simpa [Instr.value, value_prefix env 25 (by decide)] using Annotated.value_at graph env 2058 (.mul 25 2057)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2059 (env : ℕ → ℝ) :
    Annotated.value graph env 2059 = Annotated.value graph env 2058+Annotated.value Spectral.graph env 364 := by
  simpa [Instr.value, value_prefix env 364 (by decide)] using Annotated.value_at graph env 2059 (.add 2058 364)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2060 (env : ℕ → ℝ) :
    Annotated.value graph env 2060 = Annotated.value Spectral.graph env 28*Annotated.value graph env 2057 := by
  simpa [Instr.value, value_prefix env 28 (by decide)] using Annotated.value_at graph env 2060 (.mul 28 2057)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2061 (env : ℕ → ℝ) :
    Annotated.value graph env 2061 = Annotated.value Spectral.graph env 366+Annotated.value graph env 2060 := by
  simpa [Instr.value, value_prefix env 366 (by decide)] using Annotated.value_at graph env 2061 (.add 366 2060)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2062 (env : ℕ → ℝ) :
    Annotated.value graph env 2062 = Annotated.value graph env 2055+Annotated.value graph env 2059 := by
  simpa [Instr.value] using Annotated.value_at graph env 2062 (.add 2055 2059)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2063 (env : ℕ → ℝ) :
    Annotated.value graph env 2063 = Annotated.value graph env 2056+Annotated.value graph env 2061 := by
  simpa [Instr.value] using Annotated.value_at graph env 2063 (.add 2056 2061)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2064 (env : ℕ → ℝ) :
    Annotated.value graph env 2064 = (-50:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2064 (.integer (-50))
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2065 (env : ℕ → ℝ) :
    Annotated.value graph env 2065 = Annotated.value Spectral.graph env 1394*Annotated.value graph env 2064 := by
  simpa [Instr.value, value_prefix env 1394 (by decide)] using Annotated.value_at graph env 2065 (.mul 1394 2064)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2066 (env : ℕ → ℝ) :
    Annotated.value graph env 2066 = Annotated.value Spectral.graph env 39*Annotated.value graph env 2065 := by
  simpa [Instr.value, value_prefix env 39 (by decide)] using Annotated.value_at graph env 2066 (.mul 39 2065)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2067 (env : ℕ → ℝ) :
    Annotated.value graph env 2067 = Annotated.value graph env 2066+Annotated.value Spectral.graph env 382 := by
  simpa [Instr.value, value_prefix env 382 (by decide)] using Annotated.value_at graph env 2067 (.add 2066 382)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2068 (env : ℕ → ℝ) :
    Annotated.value graph env 2068 = Annotated.value Spectral.graph env 42*Annotated.value graph env 2065 := by
  simpa [Instr.value, value_prefix env 42 (by decide)] using Annotated.value_at graph env 2068 (.mul 42 2065)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2069 (env : ℕ → ℝ) :
    Annotated.value graph env 2069 = Annotated.value Spectral.graph env 384+Annotated.value graph env 2068 := by
  simpa [Instr.value, value_prefix env 384 (by decide)] using Annotated.value_at graph env 2069 (.add 384 2068)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2070 (env : ℕ → ℝ) :
    Annotated.value graph env 2070 = Annotated.value graph env 2062+Annotated.value graph env 2067 := by
  simpa [Instr.value] using Annotated.value_at graph env 2070 (.add 2062 2067)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2071 (env : ℕ → ℝ) :
    Annotated.value graph env 2071 = Annotated.value graph env 2063+Annotated.value graph env 2069 := by
  simpa [Instr.value] using Annotated.value_at graph env 2071 (.add 2063 2069)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2072 (env : ℕ → ℝ) :
    Annotated.value graph env 2072 = (-98:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2072 (.integer (-98))
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2073 (env : ℕ → ℝ) :
    Annotated.value graph env 2073 = Annotated.value Spectral.graph env 1395*Annotated.value graph env 2072 := by
  simpa [Instr.value, value_prefix env 1395 (by decide)] using Annotated.value_at graph env 2073 (.mul 1395 2072)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2074 (env : ℕ → ℝ) :
    Annotated.value graph env 2074 = Annotated.value Spectral.graph env 60*Annotated.value graph env 2073 := by
  simpa [Instr.value, value_prefix env 60 (by decide)] using Annotated.value_at graph env 2074 (.mul 60 2073)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2075 (env : ℕ → ℝ) :
    Annotated.value graph env 2075 = Annotated.value graph env 2074+Annotated.value Spectral.graph env 400 := by
  simpa [Instr.value, value_prefix env 400 (by decide)] using Annotated.value_at graph env 2075 (.add 2074 400)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2076 (env : ℕ → ℝ) :
    Annotated.value graph env 2076 = Annotated.value Spectral.graph env 63*Annotated.value graph env 2073 := by
  simpa [Instr.value, value_prefix env 63 (by decide)] using Annotated.value_at graph env 2076 (.mul 63 2073)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2077 (env : ℕ → ℝ) :
    Annotated.value graph env 2077 = Annotated.value Spectral.graph env 402+Annotated.value graph env 2076 := by
  simpa [Instr.value, value_prefix env 402 (by decide)] using Annotated.value_at graph env 2077 (.add 402 2076)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2078 (env : ℕ → ℝ) :
    Annotated.value graph env 2078 = Annotated.value graph env 2070+Annotated.value graph env 2075 := by
  simpa [Instr.value] using Annotated.value_at graph env 2078 (.add 2070 2075)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2079 (env : ℕ → ℝ) :
    Annotated.value graph env 2079 = Annotated.value graph env 2071+Annotated.value graph env 2077 := by
  simpa [Instr.value] using Annotated.value_at graph env 2079 (.add 2071 2077)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2080 (env : ℕ → ℝ) :
    Annotated.value graph env 2080 = (-162:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2080 (.integer (-162))
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2081 (env : ℕ → ℝ) :
    Annotated.value graph env 2081 = Annotated.value Spectral.graph env 1396*Annotated.value graph env 2080 := by
  simpa [Instr.value, value_prefix env 1396 (by decide)] using Annotated.value_at graph env 2081 (.mul 1396 2080)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2082 (env : ℕ → ℝ) :
    Annotated.value graph env 2082 = Annotated.value Spectral.graph env 88*Annotated.value graph env 2081 := by
  simpa [Instr.value, value_prefix env 88 (by decide)] using Annotated.value_at graph env 2082 (.mul 88 2081)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2083 (env : ℕ → ℝ) :
    Annotated.value graph env 2083 = Annotated.value graph env 2082+Annotated.value Spectral.graph env 418 := by
  simpa [Instr.value, value_prefix env 418 (by decide)] using Annotated.value_at graph env 2083 (.add 2082 418)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2084 (env : ℕ → ℝ) :
    Annotated.value graph env 2084 = Annotated.value Spectral.graph env 91*Annotated.value graph env 2081 := by
  simpa [Instr.value, value_prefix env 91 (by decide)] using Annotated.value_at graph env 2084 (.mul 91 2081)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2085 (env : ℕ → ℝ) :
    Annotated.value graph env 2085 = Annotated.value Spectral.graph env 420+Annotated.value graph env 2084 := by
  simpa [Instr.value, value_prefix env 420 (by decide)] using Annotated.value_at graph env 2085 (.add 420 2084)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2086 (env : ℕ → ℝ) :
    Annotated.value graph env 2086 = Annotated.value graph env 2078+Annotated.value graph env 2083 := by
  simpa [Instr.value] using Annotated.value_at graph env 2086 (.add 2078 2083)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2087 (env : ℕ → ℝ) :
    Annotated.value graph env 2087 = Annotated.value graph env 2079+Annotated.value graph env 2085 := by
  simpa [Instr.value] using Annotated.value_at graph env 2087 (.add 2079 2085)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2088 (env : ℕ → ℝ) :
    Annotated.value graph env 2088 = (-242:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2088 (.integer (-242))
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2089 (env : ℕ → ℝ) :
    Annotated.value graph env 2089 = Annotated.value Spectral.graph env 1397*Annotated.value graph env 2088 := by
  simpa [Instr.value, value_prefix env 1397 (by decide)] using Annotated.value_at graph env 2089 (.mul 1397 2088)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2090 (env : ℕ → ℝ) :
    Annotated.value graph env 2090 = Annotated.value Spectral.graph env 123*Annotated.value graph env 2089 := by
  simpa [Instr.value, value_prefix env 123 (by decide)] using Annotated.value_at graph env 2090 (.mul 123 2089)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2091 (env : ℕ → ℝ) :
    Annotated.value graph env 2091 = Annotated.value graph env 2090+Annotated.value Spectral.graph env 436 := by
  simpa [Instr.value, value_prefix env 436 (by decide)] using Annotated.value_at graph env 2091 (.add 2090 436)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2092 (env : ℕ → ℝ) :
    Annotated.value graph env 2092 = Annotated.value Spectral.graph env 126*Annotated.value graph env 2089 := by
  simpa [Instr.value, value_prefix env 126 (by decide)] using Annotated.value_at graph env 2092 (.mul 126 2089)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2093 (env : ℕ → ℝ) :
    Annotated.value graph env 2093 = Annotated.value Spectral.graph env 438+Annotated.value graph env 2092 := by
  simpa [Instr.value, value_prefix env 438 (by decide)] using Annotated.value_at graph env 2093 (.add 438 2092)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2094 (env : ℕ → ℝ) :
    Annotated.value graph env 2094 = Annotated.value graph env 2086+Annotated.value graph env 2091 := by
  simpa [Instr.value] using Annotated.value_at graph env 2094 (.add 2086 2091)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2095 (env : ℕ → ℝ) :
    Annotated.value graph env 2095 = Annotated.value graph env 2087+Annotated.value graph env 2093 := by
  simpa [Instr.value] using Annotated.value_at graph env 2095 (.add 2087 2093)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2096 (env : ℕ → ℝ) :
    Annotated.value graph env 2096 = (-338:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2096 (.integer (-338))
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2097 (env : ℕ → ℝ) :
    Annotated.value graph env 2097 = Annotated.value Spectral.graph env 1398*Annotated.value graph env 2096 := by
  simpa [Instr.value, value_prefix env 1398 (by decide)] using Annotated.value_at graph env 2097 (.mul 1398 2096)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2098 (env : ℕ → ℝ) :
    Annotated.value graph env 2098 = Annotated.value Spectral.graph env 165*Annotated.value graph env 2097 := by
  simpa [Instr.value, value_prefix env 165 (by decide)] using Annotated.value_at graph env 2098 (.mul 165 2097)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2099 (env : ℕ → ℝ) :
    Annotated.value graph env 2099 = Annotated.value graph env 2098+Annotated.value Spectral.graph env 454 := by
  simpa [Instr.value, value_prefix env 454 (by decide)] using Annotated.value_at graph env 2099 (.add 2098 454)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2100 (env : ℕ → ℝ) :
    Annotated.value graph env 2100 = Annotated.value Spectral.graph env 168*Annotated.value graph env 2097 := by
  simpa [Instr.value, value_prefix env 168 (by decide)] using Annotated.value_at graph env 2100 (.mul 168 2097)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2101 (env : ℕ → ℝ) :
    Annotated.value graph env 2101 = Annotated.value Spectral.graph env 456+Annotated.value graph env 2100 := by
  simpa [Instr.value, value_prefix env 456 (by decide)] using Annotated.value_at graph env 2101 (.add 456 2100)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2102 (env : ℕ → ℝ) :
    Annotated.value graph env 2102 = Annotated.value graph env 2094+Annotated.value graph env 2099 := by
  simpa [Instr.value] using Annotated.value_at graph env 2102 (.add 2094 2099)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2103 (env : ℕ → ℝ) :
    Annotated.value graph env 2103 = Annotated.value graph env 2095+Annotated.value graph env 2101 := by
  simpa [Instr.value] using Annotated.value_at graph env 2103 (.add 2095 2101)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2104 (env : ℕ → ℝ) :
    Annotated.value graph env 2104 = (-450:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2104 (.integer (-450))
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2105 (env : ℕ → ℝ) :
    Annotated.value graph env 2105 = Annotated.value Spectral.graph env 1399*Annotated.value graph env 2104 := by
  simpa [Instr.value, value_prefix env 1399 (by decide)] using Annotated.value_at graph env 2105 (.mul 1399 2104)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2106 (env : ℕ → ℝ) :
    Annotated.value graph env 2106 = Annotated.value Spectral.graph env 214*Annotated.value graph env 2105 := by
  simpa [Instr.value, value_prefix env 214 (by decide)] using Annotated.value_at graph env 2106 (.mul 214 2105)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2107 (env : ℕ → ℝ) :
    Annotated.value graph env 2107 = Annotated.value graph env 2106+Annotated.value Spectral.graph env 472 := by
  simpa [Instr.value, value_prefix env 472 (by decide)] using Annotated.value_at graph env 2107 (.add 2106 472)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2108 (env : ℕ → ℝ) :
    Annotated.value graph env 2108 = Annotated.value Spectral.graph env 217*Annotated.value graph env 2105 := by
  simpa [Instr.value, value_prefix env 217 (by decide)] using Annotated.value_at graph env 2108 (.mul 217 2105)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2109 (env : ℕ → ℝ) :
    Annotated.value graph env 2109 = Annotated.value Spectral.graph env 474+Annotated.value graph env 2108 := by
  simpa [Instr.value, value_prefix env 474 (by decide)] using Annotated.value_at graph env 2109 (.add 474 2108)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2110 (env : ℕ → ℝ) :
    Annotated.value graph env 2110 = Annotated.value graph env 2102+Annotated.value graph env 2107 := by
  simpa [Instr.value] using Annotated.value_at graph env 2110 (.add 2102 2107)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2111 (env : ℕ → ℝ) :
    Annotated.value graph env 2111 = Annotated.value graph env 2103+Annotated.value graph env 2109 := by
  simpa [Instr.value] using Annotated.value_at graph env 2111 (.add 2103 2109)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2112 (env : ℕ → ℝ) :
    Annotated.value graph env 2112 = (-578:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2112 (.integer (-578))
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2113 (env : ℕ → ℝ) :
    Annotated.value graph env 2113 = Annotated.value Spectral.graph env 1400*Annotated.value graph env 2112 := by
  simpa [Instr.value, value_prefix env 1400 (by decide)] using Annotated.value_at graph env 2113 (.mul 1400 2112)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2114 (env : ℕ → ℝ) :
    Annotated.value graph env 2114 = Annotated.value Spectral.graph env 270*Annotated.value graph env 2113 := by
  simpa [Instr.value, value_prefix env 270 (by decide)] using Annotated.value_at graph env 2114 (.mul 270 2113)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2115 (env : ℕ → ℝ) :
    Annotated.value graph env 2115 = Annotated.value graph env 2114+Annotated.value Spectral.graph env 490 := by
  simpa [Instr.value, value_prefix env 490 (by decide)] using Annotated.value_at graph env 2115 (.add 2114 490)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2116 (env : ℕ → ℝ) :
    Annotated.value graph env 2116 = Annotated.value Spectral.graph env 273*Annotated.value graph env 2113 := by
  simpa [Instr.value, value_prefix env 273 (by decide)] using Annotated.value_at graph env 2116 (.mul 273 2113)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2117 (env : ℕ → ℝ) :
    Annotated.value graph env 2117 = Annotated.value Spectral.graph env 492+Annotated.value graph env 2116 := by
  simpa [Instr.value, value_prefix env 492 (by decide)] using Annotated.value_at graph env 2117 (.add 492 2116)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2118 (env : ℕ → ℝ) :
    Annotated.value graph env 2118 = Annotated.value graph env 2110+Annotated.value graph env 2115 := by
  simpa [Instr.value] using Annotated.value_at graph env 2118 (.add 2110 2115)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2119 (env : ℕ → ℝ) :
    Annotated.value graph env 2119 = Annotated.value graph env 2111+Annotated.value graph env 2117 := by
  simpa [Instr.value] using Annotated.value_at graph env 2119 (.add 2111 2117)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2120 (env : ℕ → ℝ) :
    Annotated.value graph env 2120 = env 32 := by
  simpa [Instr.value] using Annotated.value_at graph env 2120 (.input 32)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2121 (env : ℕ → ℝ) :
    Annotated.value graph env 2121 = Annotated.value graph env 2118+Annotated.value graph env 2120 := by
  simpa [Instr.value] using Annotated.value_at graph env 2121 (.add 2118 2120)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2122 (env : ℕ → ℝ) :
    Annotated.value graph env 2122 = env 33 := by
  simpa [Instr.value] using Annotated.value_at graph env 2122 (.input 33)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2123 (env : ℕ → ℝ) :
    Annotated.value graph env 2123 = Annotated.value graph env 2119+Annotated.value graph env 2122 := by
  simpa [Instr.value] using Annotated.value_at graph env 2123 (.add 2119 2122)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2124 (env : ℕ → ℝ) :
    Annotated.value graph env 2124 = Annotated.value Spectral.graph env 1541^2 := by
  simpa [Instr.value, value_prefix env 1541 (by decide)] using Annotated.value_at graph env 2124 (.pow 1541 2)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2125 (env : ℕ → ℝ) :
    Annotated.value graph env 2125 = Annotated.value Spectral.graph env 1543^2 := by
  simpa [Instr.value, value_prefix env 1543 (by decide)] using Annotated.value_at graph env 2125 (.pow 1543 2)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2126 (env : ℕ → ℝ) :
    Annotated.value graph env 2126 = Annotated.value graph env 2124+Annotated.value graph env 2125 := by
  simpa [Instr.value] using Annotated.value_at graph env 2126 (.add 2124 2125)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2127 (env : ℕ → ℝ) :
    Annotated.value graph env 2127 = Annotated.value graph env 2121^2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2127 (.pow 2121 2)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2128 (env : ℕ → ℝ) :
    Annotated.value graph env 2128 = Annotated.value graph env 2123^2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2128 (.pow 2123 2)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2129 (env : ℕ → ℝ) :
    Annotated.value graph env 2129 = Annotated.value graph env 2127+Annotated.value graph env 2128 := by
  simpa [Instr.value] using Annotated.value_at graph env 2129 (.add 2127 2128)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2130 (env : ℕ → ℝ) :
    Annotated.value graph env 2130 = env 34 := by
  simpa [Instr.value] using Annotated.value_at graph env 2130 (.input 34)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2131 (env : ℕ → ℝ) :
    Annotated.value graph env 2131 = env 35 := by
  simpa [Instr.value] using Annotated.value_at graph env 2131 (.input 35)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2132 (env : ℕ → ℝ) :
    Annotated.value graph env 2132 = env 36 := by
  simpa [Instr.value] using Annotated.value_at graph env 2132 (.input 36)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2133 (env : ℕ → ℝ) :
    Annotated.value graph env 2133 = Annotated.value Spectral.graph env 1537*Annotated.value graph env 2121 := by
  simpa [Instr.value, value_prefix env 1537 (by decide)] using Annotated.value_at graph env 2133 (.mul 1537 2121)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2134 (env : ℕ → ℝ) :
    Annotated.value graph env 2134 = Annotated.value Spectral.graph env 1853*Annotated.value graph env 2123 := by
  simpa [Instr.value, value_prefix env 1853 (by decide)] using Annotated.value_at graph env 2134 (.mul 1853 2123)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2135 (env : ℕ → ℝ) :
    Annotated.value graph env 2135 = -Annotated.value graph env 2134 := by
  simpa [Instr.value] using Annotated.value_at graph env 2135 (.neg 2134)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2136 (env : ℕ → ℝ) :
    Annotated.value graph env 2136 = Annotated.value graph env 2133+Annotated.value graph env 2135 := by
  simpa [Instr.value] using Annotated.value_at graph env 2136 (.add 2133 2135)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2137 (env : ℕ → ℝ) :
    Annotated.value graph env 2137 = Annotated.value Spectral.graph env 1537*Annotated.value graph env 2123 := by
  simpa [Instr.value, value_prefix env 1537 (by decide)] using Annotated.value_at graph env 2137 (.mul 1537 2123)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2138 (env : ℕ → ℝ) :
    Annotated.value graph env 2138 = Annotated.value Spectral.graph env 1853*Annotated.value graph env 2121 := by
  simpa [Instr.value, value_prefix env 1853 (by decide)] using Annotated.value_at graph env 2138 (.mul 1853 2121)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2139 (env : ℕ → ℝ) :
    Annotated.value graph env 2139 = Annotated.value graph env 2137+Annotated.value graph env 2138 := by
  simpa [Instr.value] using Annotated.value_at graph env 2139 (.add 2137 2138)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2140 (env : ℕ → ℝ) :
    Annotated.value graph env 2140 = Annotated.value graph env 2136*Annotated.value Spectral.graph env 12 := by
  simpa [Instr.value, value_prefix env 12 (by decide)] using Annotated.value_at graph env 2140 (.mul 2136 12)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2141 (env : ℕ → ℝ) :
    Annotated.value graph env 2141 = Annotated.value graph env 2139*Annotated.value Spectral.graph env 5 := by
  simpa [Instr.value, value_prefix env 5 (by decide)] using Annotated.value_at graph env 2141 (.mul 2139 5)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2142 (env : ℕ → ℝ) :
    Annotated.value graph env 2142 = -Annotated.value graph env 2141 := by
  simpa [Instr.value] using Annotated.value_at graph env 2142 (.neg 2141)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2143 (env : ℕ → ℝ) :
    Annotated.value graph env 2143 = Annotated.value graph env 2140+Annotated.value graph env 2142 := by
  simpa [Instr.value] using Annotated.value_at graph env 2143 (.add 2140 2142)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2144 (env : ℕ → ℝ) :
    Annotated.value graph env 2144 = Annotated.value graph env 2136*Annotated.value Spectral.graph env 5 := by
  simpa [Instr.value, value_prefix env 5 (by decide)] using Annotated.value_at graph env 2144 (.mul 2136 5)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2145 (env : ℕ → ℝ) :
    Annotated.value graph env 2145 = Annotated.value graph env 2139*Annotated.value Spectral.graph env 12 := by
  simpa [Instr.value, value_prefix env 12 (by decide)] using Annotated.value_at graph env 2145 (.mul 2139 12)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2146 (env : ℕ → ℝ) :
    Annotated.value graph env 2146 = Annotated.value graph env 2144+Annotated.value graph env 2145 := by
  simpa [Instr.value] using Annotated.value_at graph env 2146 (.add 2144 2145)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2147 (env : ℕ → ℝ) :
    Annotated.value graph env 2147 = Annotated.value graph env 2126*Annotated.value Spectral.graph env 12 := by
  simpa [Instr.value, value_prefix env 12 (by decide)] using Annotated.value_at graph env 2147 (.mul 2126 12)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2148 (env : ℕ → ℝ) :
    Annotated.value graph env 2148 = Annotated.value graph env 2143+Annotated.value graph env 2147 := by
  simpa [Instr.value] using Annotated.value_at graph env 2148 (.add 2143 2147)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2149 (env : ℕ → ℝ) :
    Annotated.value graph env 2149 = (9191:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2149 (.integer 9191)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2150 (env : ℕ → ℝ) :
    Annotated.value graph env 2150 = (10000:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2150 (.integer 10000)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2151 (env : ℕ → ℝ) :
    Annotated.value graph env 2151 = 1/Annotated.value graph env 2150 := by
  simpa [Instr.value] using Annotated.value_at graph env 2151 (.inv 2150 13)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2152 (env : ℕ → ℝ) :
    Annotated.value graph env 2152 = Annotated.value graph env 2149*Annotated.value graph env 2151 := by
  simpa [Instr.value] using Annotated.value_at graph env 2152 (.mul 2149 2151)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2153 (env : ℕ → ℝ) :
    Annotated.value graph env 2153 = Annotated.value graph env 2130*Annotated.value graph env 2152 := by
  simpa [Instr.value] using Annotated.value_at graph env 2153 (.mul 2130 2152)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2154 (env : ℕ → ℝ) :
    Annotated.value graph env 2154 = -Annotated.value graph env 2153 := by
  simpa [Instr.value] using Annotated.value_at graph env 2154 (.neg 2153)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2155 (env : ℕ → ℝ) :
    Annotated.value graph env 2155 = Annotated.value graph env 2148+Annotated.value graph env 2154 := by
  simpa [Instr.value] using Annotated.value_at graph env 2155 (.add 2148 2154)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2156 (env : ℕ → ℝ) :
    Annotated.value graph env 2156 = (13:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2156 (.integer 13)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2157 (env : ℕ → ℝ) :
    Annotated.value graph env 2157 = 1/Annotated.value Spectral.graph env 775 := by
  simpa [Instr.value, value_prefix env 775 (by decide)] using Annotated.value_at graph env 2157 (.inv 775 14)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2158 (env : ℕ → ℝ) :
    Annotated.value graph env 2158 = Annotated.value graph env 2156*Annotated.value graph env 2157 := by
  simpa [Instr.value] using Annotated.value_at graph env 2158 (.mul 2156 2157)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2159 (env : ℕ → ℝ) :
    Annotated.value graph env 2159 = Annotated.value graph env 2131*Annotated.value graph env 2158 := by
  simpa [Instr.value] using Annotated.value_at graph env 2159 (.mul 2131 2158)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2160 (env : ℕ → ℝ) :
    Annotated.value graph env 2160 = (2907:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2160 (.integer 2907)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2161 (env : ℕ → ℝ) :
    Annotated.value graph env 2161 = Annotated.value graph env 2160*Annotated.value Spectral.graph env 1994 := by
  simpa [Instr.value, value_prefix env 1994 (by decide)] using Annotated.value_at graph env 2161 (.mul 2160 1994)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2162 (env : ℕ → ℝ) :
    Annotated.value graph env 2162 = Annotated.value graph env 2159+Annotated.value graph env 2161 := by
  simpa [Instr.value] using Annotated.value_at graph env 2162 (.add 2159 2161)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2163 (env : ℕ → ℝ) :
    Annotated.value graph env 2163 = (22321:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2163 (.integer 22321)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2164 (env : ℕ → ℝ) :
    Annotated.value graph env 2164 = Annotated.value graph env 2163*Annotated.value graph env 2151 := by
  simpa [Instr.value] using Annotated.value_at graph env 2164 (.mul 2163 2151)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2165 (env : ℕ → ℝ) :
    Annotated.value graph env 2165 = Annotated.value graph env 2162+Annotated.value graph env 2164 := by
  simpa [Instr.value] using Annotated.value_at graph env 2165 (.add 2162 2164)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2166 (env : ℕ → ℝ) :
    Annotated.value graph env 2166 = (101:ℝ) := by
  simpa [Instr.value] using Annotated.value_at graph env 2166 (.integer 101)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2167 (env : ℕ → ℝ) :
    Annotated.value graph env 2167 = Annotated.value graph env 2166*Annotated.value Spectral.graph env 2004 := by
  simpa [Instr.value, value_prefix env 2004 (by decide)] using Annotated.value_at graph env 2167 (.mul 2166 2004)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2168 (env : ℕ → ℝ) :
    Annotated.value graph env 2168 = Annotated.value graph env 2165*Annotated.value graph env 2167 := by
  simpa [Instr.value] using Annotated.value_at graph env 2168 (.mul 2165 2167)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2169 (env : ℕ → ℝ) :
    Annotated.value graph env 2169 = -Annotated.value graph env 2168 := by
  simpa [Instr.value] using Annotated.value_at graph env 2169 (.neg 2168)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2170 (env : ℕ → ℝ) :
    Annotated.value graph env 2170 = Annotated.value graph env 2155+Annotated.value graph env 2169 := by
  simpa [Instr.value] using Annotated.value_at graph env 2170 (.add 2155 2169)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2171 (env : ℕ → ℝ) :
    Annotated.value graph env 2171 = Annotated.value graph env 2170+Annotated.value graph env 2132 := by
  simpa [Instr.value] using Annotated.value_at graph env 2171 (.add 2170 2132)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2172 (env : ℕ → ℝ) :
    Annotated.value graph env 2172 = Annotated.value graph env 2130^2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2172 (.pow 2130 2)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2173 (env : ℕ → ℝ) :
    Annotated.value graph env 2173 = -Annotated.value graph env 2126 := by
  simpa [Instr.value] using Annotated.value_at graph env 2173 (.neg 2126)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2174 (env : ℕ → ℝ) :
    Annotated.value graph env 2174 = Annotated.value graph env 2172+Annotated.value graph env 2173 := by
  simpa [Instr.value] using Annotated.value_at graph env 2174 (.add 2172 2173)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2175 (env : ℕ → ℝ) :
    Annotated.value graph env 2175 = Annotated.value graph env 2131^2 := by
  simpa [Instr.value] using Annotated.value_at graph env 2175 (.pow 2131 2)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2176 (env : ℕ → ℝ) :
    Annotated.value graph env 2176 = -Annotated.value graph env 2129 := by
  simpa [Instr.value] using Annotated.value_at graph env 2176 (.neg 2129)
    (by decide +kernel) (by simp [Instr.refs])

theorem window_node_2177 (env : ℕ → ℝ) :
    Annotated.value graph env 2177 = Annotated.value graph env 2175+Annotated.value graph env 2176 := by
  simpa [Instr.value] using Annotated.value_at graph env 2177 (.add 2175 2176)
    (by decide +kernel) (by simp [Instr.refs])

theorem finite_hSecond_re (env : ℕ → ℝ) :
    Annotated.value graph env 2118 =
      (Erdos513.RawSecondDerivative.finiteHSecond (Spectral.inputCurvature env) (env 3)).re := by
  simp only [window_node_2118, window_node_2115, window_node_2114, window_node_2113, window_node_2112, window_node_2110, window_node_2107, window_node_2106, window_node_2105, window_node_2104, window_node_2102, window_node_2099, window_node_2098, window_node_2097, window_node_2096, window_node_2094, window_node_2091, window_node_2090, window_node_2089, window_node_2088, window_node_2086, window_node_2083, window_node_2082, window_node_2081, window_node_2080, window_node_2078, window_node_2075, window_node_2074, window_node_2073, window_node_2072, window_node_2070, window_node_2067, window_node_2066, window_node_2065, window_node_2064, window_node_2062, window_node_2059, window_node_2058, window_node_2057, window_node_2055, window_node_2052, window_node_2051, window_node_2050, Spectral.graph_node_490, Spectral.graph_node_489, Spectral.graph_node_472, Spectral.graph_node_471, Spectral.graph_node_454, Spectral.graph_node_453, Spectral.graph_node_436, Spectral.graph_node_435, Spectral.graph_node_425, Spectral.graph_node_418, Spectral.graph_node_417, Spectral.graph_node_400, Spectral.graph_node_399, Spectral.graph_node_382, Spectral.graph_node_381, Spectral.graph_node_364, Spectral.graph_node_363, Spectral.graph_node_353, Spectral.graph_node_346, Spectral.graph_node_345, Spectral.graph_power_0_re, Spectral.graph_power_0_im, Spectral.graph_power_1_re, Spectral.graph_power_1_im, Spectral.graph_power_2_re, Spectral.graph_power_2_im, Spectral.graph_power_3_re, Spectral.graph_power_3_im, Spectral.graph_power_4_re, Spectral.graph_power_4_im, Spectral.graph_power_5_re, Spectral.graph_power_5_im, Spectral.graph_power_6_re, Spectral.graph_power_6_im, Spectral.graph_power_7_re, Spectral.graph_power_7_im, Spectral.graph_power_8_re, Spectral.graph_power_8_im, Spectral.graph_power_9_re, Spectral.graph_power_9_im, Spectral.graph_power_10_re, Spectral.graph_power_10_im, Spectral.graph_power_11_re, Spectral.graph_power_11_im, Spectral.graph_power_12_re, Spectral.graph_power_12_im, Spectral.graph_power_13_re, Spectral.graph_power_13_im, Spectral.graph_power_14_re, Spectral.graph_power_14_im, Spectral.graph_power_15_re, Spectral.graph_power_15_im, Spectral.graph_power_16_re, Spectral.graph_power_16_im, Spectral.graph_power_17_re, Spectral.graph_power_17_im, Spectral.graph_power_18_re, Spectral.graph_power_18_im, Spectral.graph_power_19_re, Spectral.graph_power_19_im, Spectral.graph_power_20_re, Spectral.graph_power_20_im, Spectral.graph_power_21_re, Spectral.graph_power_21_im, Spectral.graph_power_22_re, Spectral.graph_power_22_im, Spectral.graph_power_23_re, Spectral.graph_power_23_im, Spectral.graph_power_24_re, Spectral.graph_power_24_im, Spectral.graph_power_25_re, Spectral.graph_power_25_im, Spectral.graph_power_26_re, Spectral.graph_power_26_im, Spectral.graph_power_27_re, Spectral.graph_power_27_im, Spectral.graph_power_28_re, Spectral.graph_power_28_im, Spectral.graph_power_29_re, Spectral.graph_power_29_im, Spectral.graph_power_30_re, Spectral.graph_power_30_im, Spectral.graph_power_31_re, Spectral.graph_power_31_im, Spectral.graph_power_32_re, Spectral.graph_power_32_im, Spectral.graph_power_33_re, Spectral.graph_power_33_im, Spectral.graph_power_34_re, Spectral.graph_power_34_im, Spectral.graph_power_35_re, Spectral.graph_power_35_im, Spectral.graph_power_36_re, Spectral.graph_power_36_im, Spectral.graph_interior_co_0, Spectral.graph_interior_co_1, Spectral.graph_interior_co_2, Spectral.graph_interior_co_3, Spectral.graph_interior_co_4, Spectral.graph_interior_co_5, Spectral.graph_interior_co_6, Spectral.graph_interior_co_7, Spectral.graph_interior_co_8]
  norm_num [Erdos513.RawSecondDerivative.finiteHSecond,Erdos513.RawSecondDerivative.hSecondTerm,
    Erdos513.RawSpectralAnalytic.frequency,Erdos513.Theta.triangular,Nat.choose,
    Finset.sum_range_succ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

theorem finite_hSecond_im (env : ℕ → ℝ) :
    Annotated.value graph env 2119 =
      (Erdos513.RawSecondDerivative.finiteHSecond (Spectral.inputCurvature env) (env 3)).im := by
  simp only [window_node_2119, window_node_2117, window_node_2116, window_node_2113, window_node_2112, window_node_2111, window_node_2109, window_node_2108, window_node_2105, window_node_2104, window_node_2103, window_node_2101, window_node_2100, window_node_2097, window_node_2096, window_node_2095, window_node_2093, window_node_2092, window_node_2089, window_node_2088, window_node_2087, window_node_2085, window_node_2084, window_node_2081, window_node_2080, window_node_2079, window_node_2077, window_node_2076, window_node_2073, window_node_2072, window_node_2071, window_node_2069, window_node_2068, window_node_2065, window_node_2064, window_node_2063, window_node_2061, window_node_2060, window_node_2057, window_node_2056, window_node_2054, window_node_2053, window_node_2050, Spectral.graph_node_492, Spectral.graph_node_474, Spectral.graph_node_456, Spectral.graph_node_438, Spectral.graph_node_425, Spectral.graph_node_420, Spectral.graph_node_402, Spectral.graph_node_384, Spectral.graph_node_366, Spectral.graph_node_353, Spectral.graph_node_348, Spectral.graph_power_0_re, Spectral.graph_power_0_im, Spectral.graph_power_1_re, Spectral.graph_power_1_im, Spectral.graph_power_2_re, Spectral.graph_power_2_im, Spectral.graph_power_3_re, Spectral.graph_power_3_im, Spectral.graph_power_4_re, Spectral.graph_power_4_im, Spectral.graph_power_5_re, Spectral.graph_power_5_im, Spectral.graph_power_6_re, Spectral.graph_power_6_im, Spectral.graph_power_7_re, Spectral.graph_power_7_im, Spectral.graph_power_8_re, Spectral.graph_power_8_im, Spectral.graph_power_9_re, Spectral.graph_power_9_im, Spectral.graph_power_10_re, Spectral.graph_power_10_im, Spectral.graph_power_11_re, Spectral.graph_power_11_im, Spectral.graph_power_12_re, Spectral.graph_power_12_im, Spectral.graph_power_13_re, Spectral.graph_power_13_im, Spectral.graph_power_14_re, Spectral.graph_power_14_im, Spectral.graph_power_15_re, Spectral.graph_power_15_im, Spectral.graph_power_16_re, Spectral.graph_power_16_im, Spectral.graph_power_17_re, Spectral.graph_power_17_im, Spectral.graph_power_18_re, Spectral.graph_power_18_im, Spectral.graph_power_19_re, Spectral.graph_power_19_im, Spectral.graph_power_20_re, Spectral.graph_power_20_im, Spectral.graph_power_21_re, Spectral.graph_power_21_im, Spectral.graph_power_22_re, Spectral.graph_power_22_im, Spectral.graph_power_23_re, Spectral.graph_power_23_im, Spectral.graph_power_24_re, Spectral.graph_power_24_im, Spectral.graph_power_25_re, Spectral.graph_power_25_im, Spectral.graph_power_26_re, Spectral.graph_power_26_im, Spectral.graph_power_27_re, Spectral.graph_power_27_im, Spectral.graph_power_28_re, Spectral.graph_power_28_im, Spectral.graph_power_29_re, Spectral.graph_power_29_im, Spectral.graph_power_30_re, Spectral.graph_power_30_im, Spectral.graph_power_31_re, Spectral.graph_power_31_im, Spectral.graph_power_32_re, Spectral.graph_power_32_im, Spectral.graph_power_33_re, Spectral.graph_power_33_im, Spectral.graph_power_34_re, Spectral.graph_power_34_im, Spectral.graph_power_35_re, Spectral.graph_power_35_im, Spectral.graph_power_36_re, Spectral.graph_power_36_im, Spectral.graph_interior_co_0, Spectral.graph_interior_co_1, Spectral.graph_interior_co_2, Spectral.graph_interior_co_3, Spectral.graph_interior_co_4, Spectral.graph_interior_co_5, Spectral.graph_interior_co_6, Spectral.graph_interior_co_7, Spectral.graph_interior_co_8]
  norm_num [Erdos513.RawSecondDerivative.finiteHSecond,Erdos513.RawSecondDerivative.hSecondTerm,
    Erdos513.RawSpectralAnalytic.frequency,Erdos513.Theta.triangular,Nat.choose,
    Finset.sum_range_succ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

noncomputable def graphHSecond (env : ℕ → ℝ) : ℂ :=
  ⟨Annotated.value graph env 2121,Annotated.value graph env 2123⟩

theorem graphHSecond_eq_finite_error (env : ℕ → ℝ) :
    graphHSecond env = Erdos513.RawSecondDerivative.finiteHSecond
      (Spectral.inputCurvature env) (env 3)+⟨env 32,env 33⟩ := by
  apply Complex.ext <;> simp only [graphHSecond,Complex.add_re,Complex.add_im,
    window_node_2121, window_node_2120, window_node_2123, window_node_2122, finite_hSecond_re,finite_hSecond_im]

theorem test_upperHp (env : ℕ → ℝ) :
    Annotated.value graph env 2130 = env 34 := window_node_2130 env

theorem test_upperHpp (env : ℕ → ℝ) :
    Annotated.value graph env 2131 = env 35 := window_node_2131 env

theorem test_hp_square (env : ℕ → ℝ) :
    Annotated.value graph env 2174 = (env 34)^2-Complex.normSq (Spectral.graphInteriorRaw env).Hp := by
  simp only [Spectral.graphInteriorRaw,graphHSecond,Complex.normSq_apply,
    Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  simp only [window_node_2174, window_node_2173, window_node_2172, window_node_2130, window_node_2126, window_node_2125, window_node_2124]
  norm_num <;> ring

theorem test_hpp_square (env : ℕ → ℝ) :
    Annotated.value graph env 2177 = (env 35)^2-Complex.normSq (graphHSecond env) := by
  simp only [Spectral.graphInteriorRaw,graphHSecond,Complex.normSq_apply,
    Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  simp only [window_node_2177, window_node_2176, window_node_2175, window_node_2131, window_node_2129, window_node_2128, window_node_2127]
  norm_num <;> ring

theorem test_margin (env : ℕ → ℝ) :
    Annotated.value graph env 2171 = 2*(star (Spectral.graphInteriorRaw env).H*graphHSecond env).re+2*Complex.normSq (Spectral.graphInteriorRaw env).Hp
      -4*(101/4000)*(91/10)*(env 34)
      -2*(101/4000)*((171/100)*34+(13/5)*(env 35)+(101/4000)*(13/5)*34)+env 36 := by
  simp only [Spectral.graphInteriorRaw,graphHSecond,Complex.normSq_apply,
    Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  simp only [window_node_2171, window_node_2170, window_node_2169, window_node_2168, window_node_2167, window_node_2166, window_node_2165, window_node_2164, window_node_2163, window_node_2162, window_node_2161, window_node_2160, window_node_2159, window_node_2158, window_node_2157, window_node_2156, window_node_2155, window_node_2154, window_node_2153, window_node_2152, window_node_2151, window_node_2150, window_node_2149, window_node_2148, window_node_2147, window_node_2143, window_node_2142, window_node_2141, window_node_2140, window_node_2139, window_node_2138, window_node_2137, window_node_2136, window_node_2135, window_node_2134, window_node_2133, window_node_2132, window_node_2131, window_node_2130, window_node_2126, window_node_2125, window_node_2124, Spectral.graph_node_2004, Spectral.graph_node_2003, Spectral.graph_node_1994, Spectral.graph_node_1993, Spectral.graph_node_1853, Spectral.graph_node_775, Spectral.graph_node_12, Spectral.graph_node_5]
  norm_num <;> ring

end Erdos513.Certificates.SpectralWindows
