import Erdos513.Certificates.ThetaNewtonDomain
import Erdos513.Certificates.ThetaNewtonLeaf00
import Erdos513.Certificates.ThetaNewtonLeaf01

/-! Generated exact Newton certificate data. The generator is untrusted;
each proposed integer enclosure is checked by Lean's kernel. These arithmetic
claims are connected to the actual infinite jets in ThetaNewtonInfinite. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaNewton
open Erdos513.Certificates.IntervalKernel



def certifiedValues (k : Fin 2) : ℕ → RE := if k = 0 then values00 else values01

theorem all_nodes_checked (k : Fin 2) (i : ℕ) (hi : i < graph.size) :
    Annotated.checkNode 120 (inputs k) (witnesses k) graph (certifiedValues k) i = true := by
  fin_cases k
  · simpa [certifiedValues] using leaf_00_checked i hi
  · simpa [certifiedValues] using leaf_01_checked i hi

theorem all_outputs_checked (k : Fin 2) :
    (outputs k).all (fun i => decide (i < graph.size ∧ 0 < (certifiedValues k i).lower)) = true := by
  fin_cases k
  · simpa [certifiedValues] using leaf_00_outputs_positive
  · simpa [certifiedValues] using leaf_01_outputs_positive

theorem positive_in_leaf (k : Fin 2) (env : ℕ → ℝ)
    (hp : ParameterDomain k env) (ht : TailDomain env) (i : ℕ) (hi : i ∈ outputs k) :
    0 < Annotated.value graph env i := by
  have h := List.all_eq_true.mp (all_outputs_checked k) i hi
  have hpos : i < graph.size ∧ 0 < (certifiedValues k i).lower := by
    simpa only [decide_eq_true_eq] using h
  exact Annotated.positive_of_check 120 (inputs k) (witnesses k) graph
    (certifiedValues k) env (leaf_input_enclosures k env hp ht)
    (all_nodes_checked k) i hpos.1 hpos.2

end Erdos513.Certificates.ThetaNewton
