/-
Hand-specified algebraic formulas for the theta critical residual and its
Jacobian. The six inputs below are genuine infinite curvature/angular jets.
Their identification with analytic derivatives is proved separately in
ThetaNewtonAnalytic, and their numerical enclosure is proved separately by
the certificate checker. No definition refers to a certificate graph.
Source mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
-/
import Erdos513.ThetaJointJets
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Erdos513.ThetaNewtonFormulas

noncomputable section

@[ext] structure RawJet where
  S : ℂ
  Sw : ℂ
  Sy : ℂ
  Sww : ℂ
  Swy : ℂ
  Syy : ℂ

@[ext] structure RealJet where
  R : ℝ
  Rq : ℝ
  Rt : ℝ
  Ry : ℝ
  Rqq : ℝ
  Rqt : ℝ
  Rtt : ℝ
  Rqy : ℝ
  Rty : ℝ
  Ryy : ℝ

def arcFirst (t : ℝ) : ℂ :=
  ⟨4*t/(1+t^2)^2,2*(1-t^2)/(1+t^2)^2⟩

def arcSecond (t : ℝ) : ℂ :=
  ⟨4*(1-3*t^2)/(1+t^2)^3,4*t*(t^2-3)/(1+t^2)^3⟩

def realJet (q t y : ℝ) (a : RawJet) : RealJet :=
  let e := Theta.arc t
  let ep := arcFirst t
  let epp := arcSecond t
  let Sq := a.Sw*e
  let St := a.Sw*ep*(q:ℂ)
  let Sqq := a.Sww*e*e
  let Sqt := a.Sww*e*ep*(q:ℂ)+a.Sw*ep
  let Stt := a.Sww*ep*ep*(q:ℂ)^2+a.Sw*epp*(q:ℂ)
  let Sqy := a.Swy*e
  let Sty := a.Swy*ep*(q:ℂ)
  { R := 4*y*Complex.normSq a.S
    Rq := 8*y*(Sq*star a.S).re
    Rt := 8*y*(St*star a.S).re
    Ry := 4*Complex.normSq a.S+8*y*(a.Sy*star a.S).re
    Rqq := 8*y*((Sqq*star a.S).re+Complex.normSq Sq)
    Rqt := 8*y*(Sqt*star a.S+Sq*star St).re
    Rtt := 8*y*((Stt*star a.S).re+Complex.normSq St)
    Rqy := 8*(Sq*star a.S).re+8*y*(Sqy*star a.S+Sq*star a.Sy).re
    Rty := 8*(St*star a.S).re+8*y*(Sty*star a.S+St*star a.Sy).re
    Ryy := 16*(a.Sy*star a.S).re+8*y*((a.Syy*star a.S).re+Complex.normSq a.Sy) }

def actualJet (w : ℂ) (y : ℝ) : RawJet where
  S := ThetaJointJets.full .S w y
  Sw := ThetaJointJets.full .Sw w y
  Sy := ThetaJointJets.full .Sy w y
  Sww := ThetaJointJets.full .Sww w y
  Swy := ThetaJointJets.full .Swy w y
  Syy := ThetaJointJets.full .Syy w y

def valueJet (q t y : ℝ) : RealJet :=
  realJet q t y (actualJet ((q:ℂ)*Theta.arc t) y)

def residualFromJets (a b : RealJet) : Fin 3 → ℝ := ![
  b.Ry,
  a.R-b.R,
  a.Rq*b.Rt-a.Rt*b.Rq]

def jacobianFromJets (a b : RealJet) : Matrix (Fin 3) (Fin 3) ℝ := !![
  b.Rqy, b.Rty, b.Ryy;
  a.Rq-b.Rq, a.Rt-b.Rt, -b.Ry;
  a.Rqq*b.Rt+a.Rq*b.Rqt-a.Rqt*b.Rq-a.Rt*b.Rqq,
  a.Rqt*b.Rt+a.Rq*b.Rtt-a.Rtt*b.Rq-a.Rt*b.Rqt,
  a.Rq*b.Rty-a.Rt*b.Rqy]

def actualResidual (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  residualFromJets (valueJet (x 0) (x 1) 1) (valueJet (x 0) (x 1) (x 2))

def actualJacobian (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  jacobianFromJets (valueJet (x 0) (x 1) 1) (valueJet (x 0) (x 1) (x 2))

end
end Erdos513.ThetaNewtonFormulas
