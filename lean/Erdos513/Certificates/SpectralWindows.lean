import Erdos513.Certificates.SpectralWindowDomain
import Erdos513.Certificates.SpectralWindowLeaf00
import Erdos513.Certificates.SpectralWindowLeaf01
import Erdos513.Certificates.SpectralWindowLeaf02
import Erdos513.Certificates.SpectralWindowLeaf03
import Erdos513.Certificates.SpectralWindowLeaf04
import Erdos513.Certificates.SpectralWindowLeaf05
import Erdos513.Certificates.SpectralWindowLeaf06
import Erdos513.Certificates.SpectralWindowLeaf07
import Erdos513.Certificates.SpectralWindowLeaf08
import Erdos513.Certificates.SpectralWindowLeaf09
import Erdos513.Certificates.SpectralWindowLeaf10

namespace Erdos513.Certificates.SpectralWindows
open Erdos513.Certificates.IntervalKernel

def certifiedValues (k : Fin 11) : ℕ → RE :=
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
  | _ => values10

theorem all_nodes_checked (k : Fin 11) (i : ℕ) (hi : i < graph.size) :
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

theorem all_outputs_checked (k : Fin 11) :
    outputs.all (fun i => decide (i < graph.size ∧ 0 < (certifiedValues k i).lower)) = true := by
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

theorem positive_in_leaf (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin 11) (hk : WithinLeaf k (env 3)) (i : ℕ) (hi : i ∈ outputs) :
    0 < Annotated.value graph (augment env k) i := by
  have h := List.all_eq_true.mp (all_outputs_checked k) i hi
  have hp : i < graph.size ∧ 0 < (certifiedValues k i).lower := by
    simpa only [decide_eq_true_eq] using h
  exact Annotated.positive_of_check 60 (inputs k) (witnesses k) graph
    (certifiedValues k) (augment env k) (leaf_input_enclosures env hd k hk)
    (all_nodes_checked k) i hp.1 hp.2

theorem five_finite_tests_positive (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin 11) (hk : WithinLeaf k (env 3)) :
    0 < Annotated.value graph (augment env k) 2130 ∧
    0 < Annotated.value graph (augment env k) 2131 ∧
    0 < Annotated.value graph (augment env k) 2174 ∧
    0 < Annotated.value graph (augment env k) 2177 ∧
    0 < Annotated.value graph (augment env k) 2171 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply positive_in_leaf env hd k hk <;> decide

end Erdos513.Certificates.SpectralWindows
