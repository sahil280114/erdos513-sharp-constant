/-
Elementary real differential algebra for the validated theta critical root.
These lemmas supply actual Frechet derivatives, independently of the numerical
certificate. Source mathematics: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
-/
import Erdos513.ThetaNewtonFormulas
import Erdos513.ActiveGradients
import Erdos513.ValidatedMatrix
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace Erdos513.ThetaNewtonDifferential

noncomputable section

open ThetaNewtonFormulas

abbrev Space := Fin 3 → ℝ

def row (a b c : ℝ) : Space →L[ℝ] ℝ :=
  a • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1 +
    c • ContinuousLinearMap.proj 2

def crow (a b c : ℂ) : Space →L[ℝ] ℂ :=
  a • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0)) +
  b • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)) +
  c • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2))

@[simp] theorem row_apply (a b c : ℝ) (v : Space) :
    row a b c v = a*v 0+b*v 1+c*v 2 := rfl

@[simp] theorem crow_apply (a b c : ℂ) (v : Space) :
    crow a b c v = a*(v 0:ℂ)+b*(v 1:ℂ)+c*(v 2:ℂ) := rfl

theorem arc_hasDerivAt (t : ℝ) : HasDerivAt Theta.arc (arcFirst t) t :=
  ActiveGradients.arc_hasDerivAt t

theorem arcFirst_hasDerivAt (t : ℝ) : HasDerivAt arcFirst (arcSecond t) t := by
  have hd : (1+t^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hr := ((hasDerivAt_id t).const_mul 4).div
    ((((hasDerivAt_id t).pow 2).const_add 1).pow 2) (pow_ne_zero 2 hd)
  have hi := ((((hasDerivAt_id t).pow 2).const_sub 1).const_mul 2).div
    ((((hasDerivAt_id t).pow 2).const_add 1).pow 2) (pow_ne_zero 2 hd)
  have h := hr.ofReal_comp.add (hi.ofReal_comp.mul_const Complex.I)
  convert h using 1
  · funext s
    exact (Complex.re_add_im (arcFirst s)).symm
  · apply Complex.ext <;> simp only [arcSecond,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,add_zero,sub_zero,mul_one,zero_add,
      Pi.pow_apply,id_eq]
    all_goals field_simp [hd]; ring

theorem coord_hasFDerivAt (x : Space) (i : Fin 3) :
    HasFDerivAt (fun z : Space => z i) (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) x :=
  hasFDerivAt_apply i x

theorem radd {f g : Space → ℝ} {x : Space} {a b c d e h : ℝ}
    (hf : HasFDerivAt f (row a b c) x) (hg : HasFDerivAt g (row d e h) x) :
    HasFDerivAt (fun z => f z+g z) (row (a+d) (b+e) (c+h)) x := by
  convert hf.add hg using 1
  ext v
  simp only [row_apply,ContinuousLinearMap.add_apply]
  ring

theorem rsub {f g : Space → ℝ} {x : Space} {a b c d e h : ℝ}
    (hf : HasFDerivAt f (row a b c) x) (hg : HasFDerivAt g (row d e h) x) :
    HasFDerivAt (fun z => f z-g z) (row (a-d) (b-e) (c-h)) x := by
  convert hf.sub hg using 1
  ext v
  simp only [row_apply,ContinuousLinearMap.sub_apply]
  ring

theorem rmul {f g : Space → ℝ} {x : Space} {a b c d e h : ℝ}
    (hf : HasFDerivAt f (row a b c) x) (hg : HasFDerivAt g (row d e h) x) :
    HasFDerivAt (fun z => f z*g z)
      (row (a*g x+f x*d) (b*g x+f x*e) (c*g x+f x*h)) x := by
  convert hf.mul hg using 1
  ext v
  simp [row_apply,smul_eq_mul]
  ring

theorem rconstmul {f : Space → ℝ} {x : Space} {a b c : ℝ}
    (hf : HasFDerivAt f (row a b c) x) (r : ℝ) :
    HasFDerivAt (fun z => r*f z) (row (r*a) (r*b) (r*c)) x := by
  convert hf.const_mul r using 1
  ext v
  simp [row_apply,smul_eq_mul]
  ring

theorem cadd {f g : Space → ℂ} {x : Space} {a b c d e h : ℂ}
    (hf : HasFDerivAt f (crow a b c) x) (hg : HasFDerivAt g (crow d e h) x) :
    HasFDerivAt (fun z => f z+g z) (crow (a+d) (b+e) (c+h)) x := by
  convert hf.add hg using 1
  ext v
  simp only [crow_apply,ContinuousLinearMap.add_apply]
  ring

theorem cmul {f g : Space → ℂ} {x : Space} {a b c d e h : ℂ}
    (hf : HasFDerivAt f (crow a b c) x) (hg : HasFDerivAt g (crow d e h) x) :
    HasFDerivAt (fun z => f z*g z)
      (crow (a*g x+f x*d) (b*g x+f x*e) (c*g x+f x*h)) x := by
  convert hf.mul hg using 1
  ext v
  simp [crow_apply,smul_eq_mul]
  ring

theorem cstar {f : Space → ℂ} {x : Space} {a b c : ℂ}
    (hf : HasFDerivAt f (crow a b c) x) :
    HasFDerivAt (fun z => star (f z)) (crow (star a) (star b) (star c)) x := by
  convert hf.star using 1
  ext v
  simp [crow_apply,star_add,star_mul,mul_comm]

theorem cre {f : Space → ℂ} {x : Space} {a b c : ℂ}
    (hf : HasFDerivAt f (crow a b c) x) :
    HasFDerivAt (fun z => (f z).re) (row a.re b.re c.re) x := by
  have he : Complex.reCLM.comp (crow a b c) = row a.re b.re c.re := by
    ext v
    simp [crow_apply,Complex.mul_re]
  simpa only [he] using! Complex.reCLM.hasFDerivAt.comp x hf

theorem cpair {f g : Space → ℂ} {x : Space} {a b c d e h : ℂ}
    (hf : HasFDerivAt f (crow a b c) x) (hg : HasFDerivAt g (crow d e h) x) :
    HasFDerivAt (fun z => (f z*star (g z)).re)
      (row ((a*star (g x)+f x*star d).re) ((b*star (g x)+f x*star e).re)
        ((c*star (g x)+f x*star h).re)) x :=
  cre (cmul hf (cstar hg))

theorem cnormSq {f : Space → ℂ} {x : Space} {a b c : ℂ}
    (hf : HasFDerivAt f (crow a b c) x) :
    HasFDerivAt (fun z => Complex.normSq (f z))
      (row (2*(a*star (f x)).re) (2*(b*star (f x)).re) (2*(c*star (f x)).re)) x := by
  convert cpair hf hf using 1
  · funext z
    simp [Complex.normSq_apply,Complex.mul_re]
  · congr 1 <;> simp [Complex.mul_re] <;> ring

theorem q_hasFDerivAt (x : Space) :
    HasFDerivAt (fun z : Space => z 0) (row 1 0 0) x := by
  simpa [row] using! coord_hasFDerivAt x 0

theorem t_hasFDerivAt (x : Space) :
    HasFDerivAt (fun z : Space => z 1) (row 0 1 0) x := by
  simpa [row] using! coord_hasFDerivAt x 1

theorem y_hasFDerivAt (x : Space) :
    HasFDerivAt (fun z : Space => z 2) (row 0 0 1) x := by
  simpa [row] using! coord_hasFDerivAt x 2

theorem cq_hasFDerivAt (x : Space) :
    HasFDerivAt (fun z : Space => (z 0:ℂ)) (crow 1 0 0) x := by
  convert! Complex.ofRealCLM.hasFDerivAt.comp x (coord_hasFDerivAt x 0) using 1
  ext v
  simp [crow_apply]

theorem e_hasFDerivAt (x : Space) :
    HasFDerivAt (fun z : Space => Theta.arc (z 1))
      (crow 0 (arcFirst (x 1)) 0) x := by
  convert! (arc_hasDerivAt (x 1)).hasFDerivAt.comp x (coord_hasFDerivAt x 1) using 1
  ext v
  simp [crow_apply,Complex.real_smul,mul_comm]

theorem ep_hasFDerivAt (x : Space) :
    HasFDerivAt (fun z : Space => arcFirst (z 1))
      (crow 0 (arcSecond (x 1)) 0) x := by
  convert! (arcFirst_hasDerivAt (x 1)).hasFDerivAt.comp x (coord_hasFDerivAt x 1) using 1
  ext v
  simp [crow_apply,Complex.real_smul,mul_comm]

end
end Erdos513.ThetaNewtonDifferential
