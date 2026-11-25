/-
Actual derivatives of the infinite theta jets in real parameter coordinates.
Source construction: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance at the user's request.
-/
import Erdos513.ThetaJointAnalytic
import Erdos513.ThetaNewtonDifferential
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

namespace Erdos513.ThetaNewtonParameterJets

noncomputable section

open ThetaJointJets ThetaJointAnalytic ThetaNewtonFormulas ThetaNewtonDifferential

def parameterPoint (x : Space) : Joint := ((x 0:ℂ)*Theta.arc (x 1),(x 2:ℂ))

theorem curvature_hasFDerivAt (x : Space) :
    HasFDerivAt (fun z : Space => (z 0:ℂ)*Theta.arc (z 1))
      (crow (Theta.arc (x 1)) (arcFirst (x 1)*(x 0:ℂ)) 0) x := by
  simpa only [one_mul,mul_zero,zero_mul,zero_add,add_zero,mul_comm] using
    cmul (cq_hasFDerivAt x) (e_hasFDerivAt x)

theorem angular_hasFDerivAt (x : Space) :
    HasFDerivAt (fun z : Space => (z 2:ℂ)) (crow 0 0 1) x := by
  convert! Complex.ofRealCLM.hasFDerivAt.comp x (coord_hasFDerivAt x 2) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [crow_apply]

theorem parameterPoint_hasFDerivAt (x : Space) :
    HasFDerivAt parameterPoint
      ((crow (Theta.arc (x 1)) (arcFirst (x 1)*(x 0:ℂ)) 0).prod (crow 0 0 1)) x := by
  exact (curvature_hasFDerivAt x).prodMk (angular_hasFDerivAt x)

theorem cfull_parameter_hasFDerivAt (kind : Kind) (x : Space) (a b : ℂ)
    (hd : HasFDerivAt (cfull kind) (jointDerivative a b) (parameterPoint x)) :
    HasFDerivAt (fun z => cfull kind (parameterPoint z))
      (crow (a*Theta.arc (x 1)) (a*arcFirst (x 1)*(x 0:ℂ)) b) x := by
  have h := (hd.restrictScalars ℝ).comp x (parameterPoint_hasFDerivAt x)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [jointDerivative_apply,crow_apply]
  ring

/-- The first derivatives of the actual source theta series in q,t,y. -/
theorem S_hasFDerivAt (x : Space)
    (hw : ‖(x 0:ℂ)*Theta.arc (x 1)‖ < 3/10) (hy : |x 2| < 2) :
    HasFDerivAt (fun z : Space => (actualJet ((z 0:ℂ)*Theta.arc (z 1)) (z 2)).S)
      (crow
        ((actualJet ((x 0:ℂ)*Theta.arc (x 1)) (x 2)).Sw*Theta.arc (x 1))
        ((actualJet ((x 0:ℂ)*Theta.arc (x 1)) (x 2)).Sw*arcFirst (x 1)*(x 0:ℂ))
        (actualJet ((x 0:ℂ)*Theta.arc (x 1)) (x 2)).Sy) x := by
  have h := cfull_parameter_hasFDerivAt .S x _ _
    (hasFDerivAt_cfull_S (mem_domain_ofReal hw hy))
  simpa only [parameterPoint,cfull_ofReal,actualJet] using h

/-- The q,t,y derivatives of the actual curvature jet. -/
theorem Sw_hasFDerivAt (x : Space)
    (hw : ‖(x 0:ℂ)*Theta.arc (x 1)‖ < 3/10) (hy : |x 2| < 2) :
    HasFDerivAt (fun z : Space => (actualJet ((z 0:ℂ)*Theta.arc (z 1)) (z 2)).Sw)
      (crow
        ((actualJet ((x 0:ℂ)*Theta.arc (x 1)) (x 2)).Sww*Theta.arc (x 1))
        ((actualJet ((x 0:ℂ)*Theta.arc (x 1)) (x 2)).Sww*arcFirst (x 1)*(x 0:ℂ))
        (actualJet ((x 0:ℂ)*Theta.arc (x 1)) (x 2)).Swy) x := by
  have h := cfull_parameter_hasFDerivAt .Sw x _ _
    (hasFDerivAt_cfull_Sw (mem_domain_ofReal hw hy))
  simpa only [parameterPoint,cfull_ofReal,actualJet] using h

/-- The q,t,y derivatives of the actual angular jet. -/
theorem Sy_hasFDerivAt (x : Space)
    (hw : ‖(x 0:ℂ)*Theta.arc (x 1)‖ < 3/10) (hy : |x 2| < 2) :
    HasFDerivAt (fun z : Space => (actualJet ((z 0:ℂ)*Theta.arc (z 1)) (z 2)).Sy)
      (crow
        ((actualJet ((x 0:ℂ)*Theta.arc (x 1)) (x 2)).Swy*Theta.arc (x 1))
        ((actualJet ((x 0:ℂ)*Theta.arc (x 1)) (x 2)).Swy*arcFirst (x 1)*(x 0:ℂ))
        (actualJet ((x 0:ℂ)*Theta.arc (x 1)) (x 2)).Syy) x := by
  have h := cfull_parameter_hasFDerivAt .Sy x _ _
    (hasFDerivAt_cfull_Sy (mem_domain_ofReal hw hy))
  simpa only [parameterPoint,cfull_ofReal,actualJet] using h

end
end Erdos513.ThetaNewtonParameterJets
