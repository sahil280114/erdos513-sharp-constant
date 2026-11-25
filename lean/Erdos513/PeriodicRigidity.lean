/-
The final zero-deviation alternative for the Section12 comparison.
Based on Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
This module supplies finite mean-square facts and the actual constant-profile
conclusion. The spectral comparison itself is connected separately.
-/
import Erdos513.ActiveAngles
import Erdos513.SpectralCoercivity

namespace Erdos513.PeriodicRigidity

open CurvatureMeanTest ProductAverages
open scoped BigOperators

variable {N : ℕ} [NeZero N]

theorem rms_sq_zero_iff (v : ZMod N → ℂ) : rms v^2=0 ↔ ∀ k, v k=0 := by
  rw [rms_sq]
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [ZMod.card,div_eq_zero_iff,hN,or_false]
  constructor
  · intro h k
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h k (by simp)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  · intro h
    simp [h]

theorem rms_sq_nonzero_pos {v : ZMod N → ℂ} (hv : ∃ k, v k ≠ 0) : 0 < rms v^2 := by
  have hne : rms v^2 ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := hv
    exact hk ((rms_sq_zero_iff v).mp h k)
  exact lt_of_le_of_ne (sq_nonneg _) hne.symm

theorem fullProfile_zero (w : ℂ) (x : ℝ) (k : ZMod N) :
    fullProfile w (fun _ : ZMod N => 0) x k = baseProfile w x := by
  simpa [fullProfile] using constant_cyclicProfile w x k

theorem fullProfile_of_rms_sq_zero {w : ℂ} {v : ZMod N → ℂ}
    (hv : rms v^2=0) (x : ℝ) (k : ZMod N) :
    fullProfile w v x k = baseProfile w x := by
  have heq : v = fun _ => 0 := funext ((rms_sq_zero_iff v).mp hv)
  rw [heq,fullProfile_zero]

/-- The exact spectral coefficient `4/3` and the error coefficient at most one
force every cyclic deviation to vanish. -/
theorem deviations_zero_of_energy_upper {q t y : ℝ} {v : ZMod N → ℂ}
    (hbox : Target.parameterBox q t y)
    (hupper : SpectralCoercivity.fourierEnergy ((q:ℂ)*Theta.arc t) y
      (Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y) v ≤ rms v^2) :
    ∀ k, v k=0 := by
  have hlow := SpectralCoercivity.active_fourierEnergy_lower hbox v
  have hz : rms v^2=0 := by nlinarith [sq_nonneg (rms v)]
  exact (rms_sq_zero_iff v).mp hz

/-- When the actual spectral energy has the required upper bound, the
constant active profile attains the cap at every knot. -/
theorem norm_zero_angle_of_energy_upper {q t y : ℝ} {v : ZMod N → ℂ}
    (hbox : Target.parameterBox q t y)
    (hupper : SpectralCoercivity.fourierEnergy ((q:ℂ)*Theta.arc t) y
      (Certificates.SpectralWeight.activeWeight ((q:ℂ)*Theta.arc t) y) v ≤ rms v^2)
    (k : ZMod N) :
    ‖fullProfile ((q:ℂ)*Theta.arc t) v 0 k‖ = Theta.activeNorm q t := by
  have heq : v = fun _ => 0 := funext (deviations_zero_of_energy_upper hbox hupper)
  rw [heq,fullProfile_zero,ActiveAngles.norm_baseProfile_zero]

end Erdos513.PeriodicRigidity
