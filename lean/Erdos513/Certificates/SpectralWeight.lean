import Erdos513.Certificates.SpectralWeightCover
import Erdos513.Certificates.SpectralWeightLeaf00
import Erdos513.Certificates.SpectralWeightLeaf01
import Erdos513.Certificates.SpectralWeightLeaf02
import Erdos513.Certificates.SpectralWeightLeaf03
import Erdos513.Certificates.SpectralWeightLeaf04

/-! Generated from the exact spectral graph and proposed interval witnesses.
Generator: scripts/certificates/generate_spectral_weight.py.  The generator is not
trusted; all finite acceptance claims below are checked by the Lean kernel.
The graph's connection with the manuscript's spectral formulas and analytic
tail quantities is a separate formalization obligation. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.SpectralWeight
open Erdos513.Certificates.IntervalKernel


def certifiedValues (k : Fin 5) : ℕ → RE :=
  match k.val with
  | 0 => values00
  | 1 => values01
  | 2 => values02
  | 3 => values03
  | _ => values04

theorem all_nodes_checked (k : Fin 5) (i : ℕ) (hi : i < graph.size) :
    Annotated.checkNode 60 (inputs k) (witnesses k) graph (certifiedValues k) i = true := by
  fin_cases k
  · exact leaf_00_checked i hi
  · exact leaf_01_checked i hi
  · exact leaf_02_checked i hi
  · exact leaf_03_checked i hi
  · exact leaf_04_checked i hi

theorem all_outputs_checked (k : Fin 5) :
    outputs.all (fun i => decide (i < graph.size ∧
      0 < (certifiedValues k i).lower)) = true := by
  fin_cases k
  · exact leaf_00_outputs_positive
  · exact leaf_01_outputs_positive
  · exact leaf_02_outputs_positive
  · exact leaf_03_outputs_positive
  · exact leaf_04_outputs_positive

theorem positive_in_leaf (env : ℕ → ℝ) (hd : Domain env) (k : Fin 5)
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

theorem five_finite_tests_positive (env : ℕ → ℝ) (hd : Domain env) :
    0 < Annotated.value graph env 1225 ∧
    0 < Annotated.value graph env 2050 ∧
    0 < Annotated.value graph env 2054 ∧
    0 < Annotated.value graph env 2058 ∧
    0 < Annotated.value graph env 2065 := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;>
    apply positive_on_domain env hd <;> decide

end Erdos513.Certificates.SpectralWeight
