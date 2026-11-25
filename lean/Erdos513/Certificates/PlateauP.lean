import Erdos513.Certificates.PlateauPChecks
import Erdos513.Certificates.PlateauPCover
import Erdos513.Certificates.PlateauPIdentity

/-! Exact covered-domain certificate for Section 6's radial Schur test P.
The generated data are untrusted; all finite acceptance claims are checked
by the kernel, and the complete rectangular cover is proved explicitly. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.PlateauP
open Erdos513.Certificates.IntervalKernel


open Erdos513.PlateauP

theorem impossible_in_leaf (k : Fin 80) (c u : ℝ) (hc : WithinLeaf k c u)
    (h : Necessary c u) : False := by
  generalize hk : rejectKind k = kind
  fin_cases kind
  · have hp := positive_in_leaf k c u hc 62 (by simp [outputs,outputFor,hk,testNodes])
    rw [test_identity_0] at hp
    linarith [h.xi_sq]
  · have hp := positive_in_leaf k c u hc 66 (by simp [outputs,outputFor,hk,testNodes])
    rw [test_identity_1] at hp
    linarith [(abs_le.mp h.schur).1]
  · have hp := positive_in_leaf k c u hc 69 (by simp [outputs,outputFor,hk,testNodes])
    rw [test_identity_2] at hp
    linarith [(abs_le.mp h.schur).2]
  · have hp := positive_in_leaf k c u hc 70 (by simp [outputs,outputFor,hk,testNodes])
    rw [test_identity_3] at hp
    linarith [h.energy]
  · have hp := positive_in_leaf k c u hc 60 (by simp [outputs,outputFor,hk,testNodes])
    rw [test_identity_4] at hp
    have hq := positive_in_leaf k c u hc 82 (by simp [outputs,outputFor,hk,testNodes])
    rw [test_identity_5] at hq
    rcases h.transport with ht | ht <;> linarith

/-- The full numerical necessary conditions in the radial test are inconsistent.
The proof covers every point of the complete original coefficient rectangle. -/
theorem necessary_impossible (c u : ℝ) (hc : c ∈ Set.Icc (-1:ℝ) 0)
    (hu : u ∈ Set.Icc (-1:ℝ) 1) (h : Necessary c u) : False := by
  obtain ⟨k,hk⟩ := cover c u hc hu
  exact impossible_in_leaf k c u hk h

theorem explicit_inequalities_impossible (c u : ℝ)
    (hc : c ∈ Set.Icc (-1:ℝ) 0) (hu : u ∈ Set.Icc (-1:ℝ) 1)
    (hxi : (xi c)^2 ≤ 1) (hschur : |u-c2 c| ≤ allowance c)
    (henergy : 0 ≤ remainder c u)
    (htransport : linearTest u ≤ 0 ∨ (linearTest u)^2 ≤ cutoff^3*remainder c u/(1-cutoff)) :
    False := necessary_impossible c u hc hu ⟨hxi,hschur,henergy,htransport⟩

theorem square_root_inequalities_impossible (c u : ℝ)
    (hc : c ∈ Set.Icc (-1:ℝ) 0) (hu : u ∈ Set.Icc (-1:ℝ) 1)
    (hxi : (xi c)^2 ≤ 1) (hschur : |u-c2 c| ≤ allowance c)
    (henergy : 0 ≤ remainder c u)
    (htransport : linearTest u ≤ Real.sqrt (cutoff^3*remainder c u/(1-cutoff))) :
    False := necessary_impossible c u hc hu
      ⟨hxi,hschur,henergy,transport_of_sqrt henergy htransport⟩

end Erdos513.Certificates.PlateauP
