/-
The actual three-dimensional theta critical residual is Frechet differentiable
with the hand-specified Jacobian checked by the Newton certificate. The residual
zero equations are identified with the original critical equations.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
-/
import Erdos513.ThetaNewtonParameterJets
import Erdos513.ThetaNewtonResidualCalculus
import Erdos513.ThetaRootGeometry
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Erdos513.ThetaNewtonAnalytic

noncomputable section

open ThetaNewtonFormulas ThetaNewtonDifferential ThetaNewtonResidualCalculus

theorem valueJet_differentials (x : Space)
    (hw : ‖(x 0:ℂ)*Theta.arc (x 1)‖ < 3/10) (hy : |x 2| < 2) :
    let j := valueJet (x 0) (x 1) (x 2)
    HasFDerivAt (fun z : Space => (valueJet (z 0) (z 1) (z 2)).R)
      (row j.Rq j.Rt j.Ry) x ∧
    HasFDerivAt (fun z : Space => (valueJet (z 0) (z 1) (z 2)).Rq)
      (row j.Rqq j.Rqt j.Rqy) x ∧
    HasFDerivAt (fun z : Space => (valueJet (z 0) (z 1) (z 2)).Rt)
      (row j.Rqt j.Rtt j.Rty) x ∧
    HasFDerivAt (fun z : Space => (valueJet (z 0) (z 1) (z 2)).Ry)
      (row j.Rqy j.Rty j.Ryy) x :=
  ThetaNewtonJetCalculus.realJet_differentials
    (ThetaNewtonParameterJets.S_hasFDerivAt x hw hy)
    (ThetaNewtonParameterJets.Sw_hasFDerivAt x hw hy)
    (ThetaNewtonParameterJets.Sy_hasFDerivAt x hw hy)

theorem hasFDerivAt_actualResidual (x : Space)
    (hw : ‖(x 0:ℂ)*Theta.arc (x 1)‖ < 3/10) (hy : |x 2| < 2) :
    HasFDerivAt actualResidual (ValidatedMatrix.matrixCLM (actualJacobian x)) x := by
  have h := valueJet_differentials x hw hy
  have h0 := valueJet_differentials (freezeY 1 x) (by simpa [freezeY] using hw)
    (by norm_num [freezeY])
  exact residual_hasFDerivAt h.1 h.2.1 h.2.2.1 h.2.2.2 h0.1 h0.2.1 h0.2.2.1

theorem inBox_domain {x : Space} (hx : ThetaRoot.InBox x) :
    ‖(x 0:ℂ)*Theta.arc (x 1)‖ < 3/10 ∧ |x 2| < 2 := by
  have hb := ThetaRoot.inBox_parameterBox hx
  have hq : 0 < x 0 := ThetaRoot.inBox_q_pos hx
  constructor
  · rw [norm_mul,Theta.norm_arc,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
    linarith [hb.1.2]
  · rw [abs_lt]
    constructor <;> linarith [hb.2.2.1,hb.2.2.2]

theorem hasFDerivAt_actualResidual_inBox (x : Space) (hx : ThetaRoot.InBox x) :
    HasFDerivAt actualResidual (ValidatedMatrix.matrixCLM (actualJacobian x)) x :=
  hasFDerivAt_actualResidual x (inBox_domain hx).1 (inBox_domain hx).2

theorem valueJet_R_eq_squaredValue (q t y : ℝ) :
    (valueJet q t y).R = Theta.squaredValue q t y := by
  simp only [valueJet,realJet,actualJet,ThetaJointAnalytic.full_S_eq_innerSeries,
    Theta.squaredValue]

theorem row_q_hasDerivAt {f : Space → ℝ} {x : Space} {a b c : ℝ}
    (hf : HasFDerivAt f (row a b c) x) :
    HasDerivAt (fun q => f ![q,x 1,x 2]) a (x 0) := by
  have hl : HasDerivAt (fun q : ℝ => (![q,x 1,x 2] : Space)) ![1,0,0] (x 0) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id (x 0)
    · exact hasDerivAt_const (x 0) (x 1)
    · exact hasDerivAt_const (x 0) (x 2)
  have he : x = ![x 0,x 1,x 2] := by ext i; fin_cases i <;> rfl
  simpa [Function.comp_def,row_apply] using! hf.comp_hasDerivAt_of_eq (x 0) hl he

theorem row_t_hasDerivAt {f : Space → ℝ} {x : Space} {a b c : ℝ}
    (hf : HasFDerivAt f (row a b c) x) :
    HasDerivAt (fun t => f ![x 0,t,x 2]) b (x 1) := by
  have hl : HasDerivAt (fun t : ℝ => (![x 0,t,x 2] : Space)) ![0,1,0] (x 1) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const (x 1) (x 0)
    · exact hasDerivAt_id (x 1)
    · exact hasDerivAt_const (x 1) (x 2)
  have he : x = ![x 0,x 1,x 2] := by ext i; fin_cases i <;> rfl
  simpa [Function.comp_def,row_apply] using! hf.comp_hasDerivAt_of_eq (x 1) hl he

theorem row_y_hasDerivAt {f : Space → ℝ} {x : Space} {a b c : ℝ}
    (hf : HasFDerivAt f (row a b c) x) :
    HasDerivAt (fun y => f ![x 0,x 1,y]) c (x 2) := by
  have hl : HasDerivAt (fun y : ℝ => (![x 0,x 1,y] : Space)) ![0,0,1] (x 2) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const (x 2) (x 0)
    · exact hasDerivAt_const (x 2) (x 1)
    · exact hasDerivAt_id (x 2)
  have he : x = ![x 0,x 1,x 2] := by ext i; fin_cases i <;> rfl
  simpa [Function.comp_def,row_apply] using! hf.comp_hasDerivAt_of_eq (x 2) hl he

theorem squaredValue_q_hasDerivAt {q t y : ℝ}
    (hw : ‖(q:ℂ)*Theta.arc t‖ < 3/10) (hy : |y| < 2) :
    HasDerivAt (fun Q => Theta.squaredValue Q t y) (valueJet q t y).Rq q := by
  have h := row_q_hasDerivAt (valueJet_differentials ![q,t,y] hw hy).1
  simpa [valueJet_R_eq_squaredValue] using h

theorem squaredValue_t_hasDerivAt {q t y : ℝ}
    (hw : ‖(q:ℂ)*Theta.arc t‖ < 3/10) (hy : |y| < 2) :
    HasDerivAt (fun T => Theta.squaredValue q T y) (valueJet q t y).Rt t := by
  have h := row_t_hasDerivAt (valueJet_differentials ![q,t,y] hw hy).1
  simpa [valueJet_R_eq_squaredValue] using h

theorem squaredValue_y_hasDerivAt {q t y : ℝ}
    (hw : ‖(q:ℂ)*Theta.arc t‖ < 3/10) (hy : |y| < 2) :
    HasDerivAt (fun Y => Theta.squaredValue q t Y) (valueJet q t y).Ry y := by
  have h := row_y_hasDerivAt (valueJet_differentials ![q,t,y] hw hy).1
  simpa [valueJet_R_eq_squaredValue] using h

theorem actualResidual_eq_zero_iff {x : Space}
    (hw : ‖(x 0:ℂ)*Theta.arc (x 1)‖ < 3/10) (hy : |x 2| < 2) :
    actualResidual x = 0 ↔ Target.criticalEquations (x 0) (x 1) (x 2) := by
  have hq0 := (squaredValue_q_hasDerivAt (y:=1) hw (by norm_num)).deriv
  have ht0 := (squaredValue_t_hasDerivAt (y:=1) hw (by norm_num)).deriv
  have hq := (squaredValue_q_hasDerivAt hw hy).deriv
  have ht := (squaredValue_t_hasDerivAt hw hy).deriv
  have hy' := (squaredValue_y_hasDerivAt hw hy).deriv
  rw [Target.criticalEquations,hq0,ht0,hq,ht,hy',
    ← valueJet_R_eq_squaredValue,← valueJet_R_eq_squaredValue]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [actualResidual,residualFromJets,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Pi.zero_apply] at h0 h1 h2
    exact ⟨h0,sub_eq_zero.mp h1,sub_eq_zero.mp h2⟩
  · rintro ⟨h0,h1,h2⟩
    ext i
    fin_cases i <;> simp [actualResidual,residualFromJets,h0,h1,h2]

theorem actualResidual_eq_zero_iff_inBox {x : Space} (hx : ThetaRoot.InBox x) :
    actualResidual x = 0 ↔ Target.criticalEquations (x 0) (x 1) (x 2) :=
  actualResidual_eq_zero_iff (inBox_domain hx).1 (inBox_domain hx).2

end
end Erdos513.ThetaNewtonAnalytic
