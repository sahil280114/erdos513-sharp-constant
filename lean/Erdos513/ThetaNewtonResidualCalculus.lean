/-
Actual finite-dimensional chain rules for the three theta critical equations.
The coordinate Jacobian is derived by product rules, not assumed as an input.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
-/
import Erdos513.ThetaNewtonJetCalculus

namespace Erdos513.ThetaNewtonResidualCalculus

noncomputable section

open ThetaNewtonFormulas ThetaNewtonDifferential

def freezeY (y : ℝ) (x : Space) : Space := ![x 0,x 1,y]

def freezeDerivative : Space →L[ℝ] Space :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,ContinuousLinearMap.proj 1,0]

@[simp] theorem freezeDerivative_apply (v : Space) :
    freezeDerivative v = ![v 0,v 1,0] := by
  ext i
  fin_cases i <;> rfl

theorem freezeY_hasFDerivAt (y : ℝ) (x : Space) :
    HasFDerivAt (freezeY y) freezeDerivative x := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact coord_hasFDerivAt x 0
  · exact coord_hasFDerivAt x 1
  · exact hasFDerivAt_const y x

theorem freeze_hasFDerivAt {f : Space → ℝ} {x : Space} {y a b c : ℝ}
    (hf : HasFDerivAt f (row a b c) (freezeY y x)) :
    HasFDerivAt (fun z => f (freezeY y z)) (row a b 0) x := by
  convert! hf.comp x (freezeY_hasFDerivAt y x) using 1
  ext v
  simp [row_apply]

theorem residual_hasFDerivAt {j : Space → RealJet} {x : Space}
    (hR : HasFDerivAt (fun z => (j z).R) (row (j x).Rq (j x).Rt (j x).Ry) x)
    (hRq : HasFDerivAt (fun z => (j z).Rq) (row (j x).Rqq (j x).Rqt (j x).Rqy) x)
    (hRt : HasFDerivAt (fun z => (j z).Rt) (row (j x).Rqt (j x).Rtt (j x).Rty) x)
    (hRy : HasFDerivAt (fun z => (j z).Ry) (row (j x).Rqy (j x).Rty (j x).Ryy) x)
    (hR0 : HasFDerivAt (fun z => (j z).R)
      (row (j (freezeY 1 x)).Rq (j (freezeY 1 x)).Rt (j (freezeY 1 x)).Ry) (freezeY 1 x))
    (hRq0 : HasFDerivAt (fun z => (j z).Rq)
      (row (j (freezeY 1 x)).Rqq (j (freezeY 1 x)).Rqt (j (freezeY 1 x)).Rqy) (freezeY 1 x))
    (hRt0 : HasFDerivAt (fun z => (j z).Rt)
      (row (j (freezeY 1 x)).Rqt (j (freezeY 1 x)).Rtt (j (freezeY 1 x)).Rty) (freezeY 1 x)) :
    HasFDerivAt (fun z => residualFromJets (j (freezeY 1 z)) (j z))
      (ValidatedMatrix.matrixCLM (jacobianFromJets (j (freezeY 1 x)) (j x))) x := by
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · convert! hRy using 1
    ext v
    simp [ValidatedMatrix.matrixCLM_apply,jacobianFromJets,Fin.sum_univ_three,row_apply]
  · convert! rsub (freeze_hasFDerivAt hR0) hR using 1
    ext v
    simp [ValidatedMatrix.matrixCLM_apply,jacobianFromJets,Fin.sum_univ_three,row_apply]
  · convert! rsub (rmul (freeze_hasFDerivAt hRq0) hRt)
      (rmul (freeze_hasFDerivAt hRt0) hRq) using 1
    ext v
    simp [ValidatedMatrix.matrixCLM_apply,jacobianFromJets,Fin.sum_univ_three,row_apply]
    ring

end
end Erdos513.ThetaNewtonResidualCalculus
