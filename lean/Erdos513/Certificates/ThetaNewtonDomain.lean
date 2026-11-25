import Erdos513.Certificates.ThetaNewtonData
import Erdos513.Certificates.IntervalBox

/-! Generated exact Newton certificate data. The generator is untrusted;
each proposed integer enclosure is checked by Lean's kernel. These arithmetic
claims are connected to the actual infinite jets in ThetaNewtonInfinite. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaNewton
open Erdos513.Certificates.IntervalKernel



def ParameterDomain (k : Fin 2) (env : ℕ → ℝ) : Prop :=
  ∀ i : Fin 3, ((parameterRange k i).1:ℝ) ≤ env i ∧ env i ≤ ((parameterRange k i).2:ℝ)

structure TailDomain (env : ℕ → ℝ) : Prop where
  tails : ∀ i, 3 ≤ i → i < 27 → -(1/10^24:ℝ) ≤ env i ∧ env i ≤ 1/10^24
  zero : ∀ i, 27 ≤ i → env i = 0

theorem input_ranges_checked : ∀ k : Fin 2, ∀ i : Fin 27,
    (inputs k i).ratRangeCheck 120 (inputRange k i).1 (inputRange k i).2 = true := by
  decide +kernel

theorem leaf_input_enclosures (k : Fin 2) (env : ℕ → ℝ)
    (hp : ParameterDomain k env) (ht : TailDomain env) :
    ∀ i, (inputs k i).Encl 120 (env i) := by
  intro i
  by_cases hi : i < 27
  · apply RE.ratRangeCheck_sound 120 (inputs k i) _ _ (input_ranges_checked k ⟨i,hi⟩)
    · by_cases hj : i < 3
      · simpa [inputRange,hj] using (hp ⟨i,hj⟩).1
      · norm_num [inputRange,hj,hi]
        linarith [(ht.tails i (by omega) hi).1]
    · by_cases hj : i < 3
      · simpa [inputRange,hj] using (hp ⟨i,hj⟩).2
      · norm_num [inputRange,hj,hi]
        linarith [(ht.tails i (by omega) hi).2]
  · have hz := ht.zero i (by omega)
    simpa [inputs,hi,hz] using RE.ofInt_encl 120 0

end Erdos513.Certificates.ThetaNewton
