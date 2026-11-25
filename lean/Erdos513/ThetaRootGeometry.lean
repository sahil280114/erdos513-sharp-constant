/-
The exact coordinate box for the validated theta critical root.
These are geometric consequences of the rational center and radius; they
do not assume or assert that the root certificate has been completed.
New formalization prepared with AI assistance.
-/
import Erdos513.Certificates.ThetaNewtonConstants
import Erdos513.ValidatedRoot
import Erdos513.RawSpectral
import Erdos513.Target
import Erdos513.ThetaCriticalUniqueness

namespace Erdos513.ThetaRoot

open Certificates.ThetaNewton

def InBox (x : Fin 3 → ℝ) : Prop := ∀ i, |x i-center i| ≤ radius

theorem center_inBox : InBox center := by
  intro i
  simpa only [sub_self,abs_zero] using radius_pos.le

theorem inBox_iff_closedBall (x : Fin 3 → ℝ) :
    InBox x ↔ x ∈ Metric.closedBall center radius :=
  (ValidatedRoot.mem_closedBall_pi_iff radius_pos.le).symm

/-- The entire tiny validated box lies strictly inside the source parameter
box; the non-strict form is convenient for the existing theorem interfaces. -/
theorem inBox_parameterBox {x : Fin 3 → ℝ} (hx : InBox x) :
    Target.parameterBox (x 0) (x 1) (x 2) := by
  have h0 := abs_le.mp (hx 0)
  have h1 := abs_le.mp (hx 1)
  have h2 := abs_le.mp (hx 2)
  norm_num [center,radius] at h0 h1 h2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem inBox_y_unit {x : Fin 3 → ℝ} (hx : InBox x) : x 2 ∈ Set.Icc (0:ℝ) 1 := by
  have h := (inBox_parameterBox hx).2.2
  constructor <;> linarith [h.1,h.2]

theorem inBox_q_pos {x : Fin 3 → ℝ} (hx : InBox x) : 0 < x 0 := by
  linarith [(inBox_parameterBox hx).1.1]

theorem inBox_q_lt_one {x : Fin 3 → ℝ} (hx : InBox x) : x 0 < 1 := by
  linarith [(inBox_parameterBox hx).1.2]

theorem inBox_norm_curvature_le {x : Fin 3 → ℝ} (hx : InBox x) :
    ‖((x 0:ℝ):ℂ)*Theta.arc (x 1)‖ ≤ SpectralTail.radius :=
  RawSpectral.norm_curvature_le (inBox_parameterBox hx).1

/-- Strict squared-value bounds give the exact requested norm enclosure. -/
theorem activeNorm_bounds_of_squaredValue_bounds {q t : ℝ}
    (hlo : lowerNorm^2 < Theta.squaredValue q t 1)
    (hhi : Theta.squaredValue q t 1 < upperNorm^2) :
    (170917142/100000000:ℝ) < Theta.activeNorm q t ∧
      Theta.activeNorm q t < (170917143/100000000:ℝ) := by
  rw [← ThetaCriticalUniqueness.activeNorm_sq] at hlo hhi
  have hnonneg : 0 ≤ Theta.activeNorm q t := Real.sqrt_nonneg _
  norm_num [lowerNorm,upperNorm] at hlo hhi
  constructor <;> nlinarith

end Erdos513.ThetaRoot
