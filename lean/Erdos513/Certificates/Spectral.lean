import Erdos513.Certificates.SpectralCover
import Erdos513.Certificates.SpectralLeaf00
import Erdos513.Certificates.SpectralLeaf01
import Erdos513.Certificates.SpectralLeaf02
import Erdos513.Certificates.SpectralLeaf03
import Erdos513.Certificates.SpectralLeaf04
import Erdos513.Certificates.SpectralLeaf05
import Erdos513.Certificates.SpectralLeaf06
import Erdos513.Certificates.SpectralLeaf07
import Erdos513.Certificates.SpectralLeaf08
import Erdos513.Certificates.SpectralLeaf09
import Erdos513.Certificates.SpectralLeaf10
import Erdos513.Certificates.SpectralLeaf11
import Erdos513.Certificates.SpectralLeaf12
import Erdos513.Certificates.SpectralLeaf13
import Erdos513.Certificates.SpectralLeaf14
import Erdos513.Certificates.SpectralLeaf15
import Erdos513.Certificates.SpectralLeaf16
import Erdos513.Certificates.SpectralLeaf17
import Erdos513.Certificates.SpectralLeaf18
import Erdos513.Certificates.SpectralLeaf19
import Erdos513.Certificates.SpectralLeaf20
import Erdos513.Certificates.SpectralLeaf21
import Erdos513.Certificates.SpectralLeaf22
import Erdos513.Certificates.SpectralLeaf23
import Erdos513.Certificates.SpectralLeaf24
import Erdos513.Certificates.SpectralLeaf25
import Erdos513.Certificates.SpectralLeaf26
import Erdos513.Certificates.SpectralLeaf27
import Erdos513.Certificates.SpectralLeaf28
import Erdos513.Certificates.SpectralLeaf29
import Erdos513.Certificates.SpectralLeaf30
import Erdos513.Certificates.SpectralLeaf31
import Erdos513.Certificates.SpectralLeaf32
import Erdos513.Certificates.SpectralLeaf33
import Erdos513.Certificates.SpectralLeaf34
import Erdos513.Certificates.SpectralLeaf35
import Erdos513.Certificates.SpectralLeaf36
import Erdos513.Certificates.SpectralLeaf37
import Erdos513.Certificates.SpectralLeaf38
import Erdos513.Certificates.SpectralLeaf39
import Erdos513.Certificates.SpectralLeaf40
import Erdos513.Certificates.SpectralLeaf41

/-! Generated from the exact spectral graph and proposed interval witnesses.
Generator: scripts/certificates/emit_spectral_lean.py.  The generator is not
trusted; all finite acceptance claims below are checked by the Lean kernel.
The graph's connection with the manuscript's spectral formulas and analytic
tail quantities is a separate formalization obligation. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.Spectral
open Erdos513.Certificates.IntervalKernel


def certifiedValues (k : Fin 42) : ℕ → RE :=
  match k.val with
  | 0 => values00
  | 1 => values01
  | 2 => values02
  | 3 => values03
  | 4 => values04
  | 5 => values05
  | 6 => values06
  | 7 => values07
  | 8 => values08
  | 9 => values09
  | 10 => values10
  | 11 => values11
  | 12 => values12
  | 13 => values13
  | 14 => values14
  | 15 => values15
  | 16 => values16
  | 17 => values17
  | 18 => values18
  | 19 => values19
  | 20 => values20
  | 21 => values21
  | 22 => values22
  | 23 => values23
  | 24 => values24
  | 25 => values25
  | 26 => values26
  | 27 => values27
  | 28 => values28
  | 29 => values29
  | 30 => values30
  | 31 => values31
  | 32 => values32
  | 33 => values33
  | 34 => values34
  | 35 => values35
  | 36 => values36
  | 37 => values37
  | 38 => values38
  | 39 => values39
  | 40 => values40
  | _ => values41

theorem all_nodes_checked (k : Fin 42) (i : ℕ) (hi : i < graph.size) :
    Annotated.checkNode 60 (inputs k) (witnesses k) graph (certifiedValues k) i = true := by
  fin_cases k
  · exact leaf_00_checked i hi
  · exact leaf_01_checked i hi
  · exact leaf_02_checked i hi
  · exact leaf_03_checked i hi
  · exact leaf_04_checked i hi
  · exact leaf_05_checked i hi
  · exact leaf_06_checked i hi
  · exact leaf_07_checked i hi
  · exact leaf_08_checked i hi
  · exact leaf_09_checked i hi
  · exact leaf_10_checked i hi
  · exact leaf_11_checked i hi
  · exact leaf_12_checked i hi
  · exact leaf_13_checked i hi
  · exact leaf_14_checked i hi
  · exact leaf_15_checked i hi
  · exact leaf_16_checked i hi
  · exact leaf_17_checked i hi
  · exact leaf_18_checked i hi
  · exact leaf_19_checked i hi
  · exact leaf_20_checked i hi
  · exact leaf_21_checked i hi
  · exact leaf_22_checked i hi
  · exact leaf_23_checked i hi
  · exact leaf_24_checked i hi
  · exact leaf_25_checked i hi
  · exact leaf_26_checked i hi
  · exact leaf_27_checked i hi
  · exact leaf_28_checked i hi
  · exact leaf_29_checked i hi
  · exact leaf_30_checked i hi
  · exact leaf_31_checked i hi
  · exact leaf_32_checked i hi
  · exact leaf_33_checked i hi
  · exact leaf_34_checked i hi
  · exact leaf_35_checked i hi
  · exact leaf_36_checked i hi
  · exact leaf_37_checked i hi
  · exact leaf_38_checked i hi
  · exact leaf_39_checked i hi
  · exact leaf_40_checked i hi
  · exact leaf_41_checked i hi

theorem all_outputs_checked (k : Fin 42) :
    outputs.all (fun i => decide (i < graph.size ∧
      0 < (certifiedValues k i).lower)) = true := by
  fin_cases k
  · exact leaf_00_outputs_positive
  · exact leaf_01_outputs_positive
  · exact leaf_02_outputs_positive
  · exact leaf_03_outputs_positive
  · exact leaf_04_outputs_positive
  · exact leaf_05_outputs_positive
  · exact leaf_06_outputs_positive
  · exact leaf_07_outputs_positive
  · exact leaf_08_outputs_positive
  · exact leaf_09_outputs_positive
  · exact leaf_10_outputs_positive
  · exact leaf_11_outputs_positive
  · exact leaf_12_outputs_positive
  · exact leaf_13_outputs_positive
  · exact leaf_14_outputs_positive
  · exact leaf_15_outputs_positive
  · exact leaf_16_outputs_positive
  · exact leaf_17_outputs_positive
  · exact leaf_18_outputs_positive
  · exact leaf_19_outputs_positive
  · exact leaf_20_outputs_positive
  · exact leaf_21_outputs_positive
  · exact leaf_22_outputs_positive
  · exact leaf_23_outputs_positive
  · exact leaf_24_outputs_positive
  · exact leaf_25_outputs_positive
  · exact leaf_26_outputs_positive
  · exact leaf_27_outputs_positive
  · exact leaf_28_outputs_positive
  · exact leaf_29_outputs_positive
  · exact leaf_30_outputs_positive
  · exact leaf_31_outputs_positive
  · exact leaf_32_outputs_positive
  · exact leaf_33_outputs_positive
  · exact leaf_34_outputs_positive
  · exact leaf_35_outputs_positive
  · exact leaf_36_outputs_positive
  · exact leaf_37_outputs_positive
  · exact leaf_38_outputs_positive
  · exact leaf_39_outputs_positive
  · exact leaf_40_outputs_positive
  · exact leaf_41_outputs_positive

theorem positive_in_leaf (env : ℕ → ℝ) (hd : Domain env) (k : Fin 42)
    (hk : WithinLeaf k (env 2) (env 3)) (i : ℕ) (hi : i ∈ outputs) :
    0 < Annotated.value graph env i := by
  have hp := List.all_eq_true.mp (all_outputs_checked k) i hi
  have hp' : i < graph.size ∧ 0 < (certifiedValues k i).lower := by
    simpa only [decide_eq_true_eq] using hp
  exact Annotated.positive_of_check 60 (inputs k) (witnesses k) graph
    (certifiedValues k) env (leaf_input_enclosures env hd k hk)
    (all_nodes_checked k) i hp'.1 hp'.2

/-- Every listed finite spectral test is strictly positive on the full real
parameter rectangle, allowing each of the 28 independent tail coordinates
any value in its stated interval. This is the exact graph-level result. -/
theorem positive_on_domain (env : ℕ → ℝ) (hd : Domain env) (i : ℕ)
    (hi : i ∈ outputs) : 0 < Annotated.value graph env i := by
  obtain ⟨k, hk⟩ := cover (env 2) (env 3) ⟨hd.xlo, hd.xhi⟩ ⟨hd.ylo, hd.yhi⟩
  exact positive_in_leaf env hd k hk i hi

theorem six_finite_tests_positive (env : ℕ → ℝ) (hd : Domain env) :
    0 < Annotated.value graph env 2026 ∧
    0 < Annotated.value graph env 2027 ∧
    0 < Annotated.value graph env 2031 ∧
    0 < Annotated.value graph env 2044 ∧
    0 < Annotated.value graph env 2045 ∧
    0 < Annotated.value graph env 2049 := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;>
    apply positive_on_domain env hd <;> decide

end Erdos513.Certificates.Spectral
