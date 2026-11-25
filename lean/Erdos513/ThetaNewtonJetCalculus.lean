/-
The real Hessian chain rules for the theta critical residual. This file proves
the prescribed jet algebra from genuine first derivatives of the three complex
fields S, Sw, Sy. Infinite-series differentiability is supplied separately.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
-/
import Erdos513.ThetaNewtonDifferential

namespace Erdos513.ThetaNewtonJetCalculus

noncomputable section

open ThetaNewtonFormulas ThetaNewtonDifferential

theorem realJet_differentials {f : Space → RawJet} {x : Space}
    (hS : HasFDerivAt (fun z => (f z).S)
      (crow ((f x).Sw*Theta.arc (x 1)) ((f x).Sw*arcFirst (x 1)*(x 0:ℂ)) (f x).Sy) x)
    (hSw : HasFDerivAt (fun z => (f z).Sw)
      (crow ((f x).Sww*Theta.arc (x 1)) ((f x).Sww*arcFirst (x 1)*(x 0:ℂ)) (f x).Swy) x)
    (hSy : HasFDerivAt (fun z => (f z).Sy)
      (crow ((f x).Swy*Theta.arc (x 1)) ((f x).Swy*arcFirst (x 1)*(x 0:ℂ)) (f x).Syy) x) :
    let j := realJet (x 0) (x 1) (x 2) (f x)
    HasFDerivAt (fun z => (realJet (z 0) (z 1) (z 2) (f z)).R)
      (row j.Rq j.Rt j.Ry) x ∧
    HasFDerivAt (fun z => (realJet (z 0) (z 1) (z 2) (f z)).Rq)
      (row j.Rqq j.Rqt j.Rqy) x ∧
    HasFDerivAt (fun z => (realJet (z 0) (z 1) (z 2) (f z)).Rt)
      (row j.Rqt j.Rtt j.Rty) x ∧
    HasFDerivAt (fun z => (realJet (z 0) (z 1) (z 2) (f z)).Ry)
      (row j.Rqy j.Rty j.Ryy) x := by
  have hSq : HasFDerivAt (fun z => (f z).Sw*Theta.arc (z 1))
      (crow ((f x).Sww*Theta.arc (x 1)*Theta.arc (x 1))
        ((f x).Sww*Theta.arc (x 1)*arcFirst (x 1)*(x 0:ℂ)+(f x).Sw*arcFirst (x 1))
        ((f x).Swy*Theta.arc (x 1))) x := by
    convert! cmul hSw (e_hasFDerivAt x) using 1
    ext v
    simp only [crow_apply,zero_mul,mul_zero,add_zero,zero_add]
    ring
  have hSt : HasFDerivAt (fun z => (f z).Sw*arcFirst (z 1)*(z 0:ℂ))
      (crow ((f x).Sww*Theta.arc (x 1)*arcFirst (x 1)*(x 0:ℂ)+(f x).Sw*arcFirst (x 1))
        ((f x).Sww*arcFirst (x 1)*arcFirst (x 1)*(x 0:ℂ)^2+
          (f x).Sw*arcSecond (x 1)*(x 0:ℂ))
        ((f x).Swy*arcFirst (x 1)*(x 0:ℂ))) x := by
    convert! cmul (cmul hSw (ep_hasFDerivAt x)) (cq_hasFDerivAt x) using 1
    ext v
    simp only [crow_apply,zero_mul,mul_zero,add_zero,zero_add,mul_one]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · convert! rmul (rconstmul (y_hasFDerivAt x) 4) (cnormSq hS) using 1
    ext v
    simp only [row_apply,realJet]
    ring
  · convert! rmul (rconstmul (y_hasFDerivAt x) 8) (cpair hSq hS) using 1
    ext v
    simp only [row_apply,realJet,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  · convert! rmul (rconstmul (y_hasFDerivAt x) 8) (cpair hSt hS) using 1
    ext v
    simp only [row_apply,realJet,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  · convert! radd (rconstmul (cnormSq hS) 4)
      (rmul (rconstmul (y_hasFDerivAt x) 8) (cpair hSy hS)) using 1
    ext v
    simp only [row_apply,realJet,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring

end
end Erdos513.ThetaNewtonJetCalculus
