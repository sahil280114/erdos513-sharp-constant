import Erdos513.Certificates.ThetaAngularDomain
import Erdos513.Certificates.ThetaAngularLeaf00
import Erdos513.Certificates.ThetaAngularLeaf01
import Erdos513.Certificates.ThetaAngularLeaf02
import Erdos513.Certificates.ThetaAngularLeaf03
import Erdos513.Certificates.ThetaAngularLeaf04
import Erdos513.Certificates.ThetaAngularLeaf05
import Erdos513.Certificates.ThetaAngularLeaf06
import Erdos513.Certificates.ThetaAngularLeaf07
import Erdos513.Certificates.ThetaAngularLeaf08
import Erdos513.Certificates.ThetaAngularLeaf09
import Erdos513.Certificates.ThetaAngularLeaf10
import Erdos513.Certificates.ThetaAngularLeaf11
import Erdos513.Certificates.ThetaAngularLeaf12
import Erdos513.Certificates.ThetaAngularLeaf13
import Erdos513.Certificates.ThetaAngularLeaf14
import Erdos513.Certificates.ThetaAngularLeaf15
import Erdos513.Certificates.ThetaAngularLeaf16
import Erdos513.Certificates.ThetaAngularLeaf17
import Erdos513.Certificates.ThetaAngularLeaf18
import Erdos513.Certificates.ThetaAngularLeaf19
import Erdos513.Certificates.ThetaAngularLeaf20
import Erdos513.Certificates.ThetaAngularLeaf21
import Erdos513.Certificates.ThetaAngularLeaf22
import Erdos513.Certificates.ThetaAngularLeaf23
import Erdos513.Certificates.ThetaAngularLeaf24
import Erdos513.Certificates.ThetaAngularLeaf25
import Erdos513.Certificates.ThetaAngularLeaf26
import Erdos513.Certificates.ThetaAngularLeaf27
import Erdos513.Certificates.ThetaAngularLeaf28
import Erdos513.Certificates.ThetaAngularLeaf29
import Erdos513.Certificates.ThetaAngularLeaf30
import Erdos513.Certificates.ThetaAngularLeaf31
import Erdos513.Certificates.ThetaAngularLeaf32
import Erdos513.Certificates.ThetaAngularLeaf33
import Erdos513.Certificates.ThetaAngularLeaf34

/-! Section 4 angular-sign certificate. These proposed integer enclosures and
graph equations are checked by Lean's kernel; the generator is untrusted.
Original formulas: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaAngular
open Erdos513.Certificates.IntervalKernel


def certifiedValues (k : Fin 35) : ℕ → RE :=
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
  | _ => values34

theorem all_nodes_checked (k : Fin 35) (i : ℕ) (hi : i < graph.size) :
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

theorem all_outputs_checked (k : Fin 35) :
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

theorem positive_in_leaf (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin 35) (hk : WithinLeaf k (env 2)) (i : ℕ) (hi : i ∈ outputs) :
    0 < Annotated.value graph (augment env k) i := by
  have h := List.all_eq_true.mp (all_outputs_checked k) i hi
  have hp : i < graph.size ∧ 0 < (certifiedValues k i).lower := by
    simpa only [decide_eq_true_eq] using h
  exact Annotated.positive_of_check 60 (inputs k) (witnesses k) graph
    (certifiedValues k) (augment env k) (leaf_input_enclosures env hd k hk)
    (all_nodes_checked k) i hp.1 hp.2

theorem finite_test_positive (env : ℕ → ℝ) (hd : BaseDomain env)
    (k : Fin 35) (hk : WithinLeaf k (env 2)) :
    0 < Annotated.value graph (augment env k) 594 := by
  apply positive_in_leaf env hd k hk
  decide

end Erdos513.Certificates.ThetaAngular
