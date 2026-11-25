/-
Exact rational constants for the validated theta critical root.
These are definitions, not numerical assumptions. The residual and Jacobian
inequalities are proved separately by kernel-checked certificates.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

namespace Erdos513.Certificates.ThetaNewton

noncomputable section

def center : Fin 3 → ℝ := ![
  280254492427389197/1000000000000000000,
  434601754699965735/1000000000000000000,
  638040014212835629/1000000000000000000]

def radius : ℝ := 1/10^10
def eta : ℝ := 1/10^17
def kappa : ℝ := 1/10^4
def tailAllowance : ℝ := 1/10^24

def J : Matrix (Fin 3) (Fin 3) ℝ := !![
  -17829705493/250000000000, 48725731863/500000000000, -2023530327/250000000000;
  -38656117231/1000000000000, 275936830247/1000000000000, -4387163073/1000000000000;
  835173041/125000000000, -36843213117/1000000000000, 5602096937/250000000000]

def lowerNorm : ℝ := 170917142/10^8
def upperNorm : ℝ := 170917143/10^8

theorem radius_pos : 0 < radius := by norm_num [radius]
theorem kappa_lt_one : kappa < 1 := by norm_num [kappa]
theorem contraction_room : eta+kappa*radius ≤ radius := by norm_num [eta,kappa,radius]

end
end Erdos513.Certificates.ThetaNewton
