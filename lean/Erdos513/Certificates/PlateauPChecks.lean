import Erdos513.Certificates.PlateauPData
import Erdos513.Certificates.IntervalBox

/-! Exact covered-domain certificate for Section 6's radial Schur test P.
The generated data are untrusted; all finite acceptance claims are checked
by the kernel, and the complete rectangular cover is proved explicitly. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.PlateauP
open Erdos513.Certificates.IntervalKernel



theorem input_ranges_checked : ∀ k : Fin 80, ∀ i : Fin 2,
    (inputs k i).ratRangeCheck 60 (inputRange k i).1 (inputRange k i).2 = true := by
  decide +kernel

theorem all_ranges_checked : ∀ k : Fin 80,
    Annotated.checkRange 60 (inputs k) witnesses graph (values k) 0 83 = true := by
  decide +kernel

theorem all_outputs_checked : ∀ k : Fin 80,
    (outputs k).all (fun i => decide (i < graph.size ∧ 0 < (values k i).lower)) = true := by
  decide +kernel

theorem all_nodes_checked (k : Fin 80) (i : ℕ) (hi : i < graph.size) :
    Annotated.checkNode 60 (inputs k) witnesses graph (values k) i = true := by
  exact Annotated.checkRange_sound 60 _ _ graph (values k) 0 83
    (all_ranges_checked k) i (by omega) (by simpa [graph_size] using hi)

theorem leaf_input_enclosures (k : Fin 80) (c u : ℝ) (h : WithinLeaf k c u) :
    ∀ i, (inputs k i).Encl 60 (environment c u i) := by
  intro i
  by_cases hi : i < 2
  · have hr : ((inputRange k ⟨i,hi⟩).1:ℝ) ≤ environment c u i ∧
        environment c u i ≤ ((inputRange k ⟨i,hi⟩).2:ℝ) := by
      interval_cases i
      · simpa [inputRange,environment] using h.1
      · simpa [inputRange,environment] using h.2
    exact RE.ratRangeCheck_sound 60 _ _ _ (input_ranges_checked k ⟨i,hi⟩) _ hr.1 hr.2
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simpa [inputs,hi,environment,h0,h1] using RE.ofInt_encl 60 0

theorem positive_in_leaf (k : Fin 80) (c u : ℝ) (h : WithinLeaf k c u)
    (i : ℕ) (hi : i ∈ outputs k) : 0 < Annotated.value graph (environment c u) i := by
  have hp := List.all_eq_true.mp (all_outputs_checked k) i hi
  have hp' : i < graph.size ∧ 0 < (values k i).lower := by
    simpa only [decide_eq_true_eq] using hp
  exact Annotated.positive_of_check 60 (inputs k) witnesses graph (values k)
    (environment c u) (leaf_input_enclosures k c u h) (all_nodes_checked k) i hp'.1 hp'.2

end Erdos513.Certificates.PlateauP
