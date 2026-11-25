/-
The six actual curvature/angular theta jets used for the validated critical
root in Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.ThetaAngularJets

namespace Erdos513.ThetaJointJets

open scoped BigOperators

inductive Kind
  | S | Sw | Sy | Sww | Swy | Syy
  deriving DecidableEq, Repr

def degreeLoss : Kind → ℕ
  | .Sw | .Swy => 1
  | .Sww => 2
  | _ => 0

def angularOrder : Kind → Fin 3
  | .Sy | .Swy => 1
  | .Syy => 2
  | _ => 0

def curvatureCoeff (kind : Kind) (n : ℕ) : ℕ :=
  match kind with
  | .Sw | .Swy => Theta.triangular n
  | .Sww => Theta.triangular n*(Theta.triangular n-1)
  | _ => 1

noncomputable def term (kind : Kind) (w : ℂ) (y : ℝ) (n : ℕ) : ℂ :=
  (curvatureCoeff kind n:ℂ)*w^(Theta.triangular n-degreeLoss kind)*
    (ThetaAngularJets.polynomial (angularOrder kind) n y:ℂ)

noncomputable def full (kind : Kind) (w : ℂ) (y : ℝ) : ℂ :=
  ∑' n : ℕ, term kind w y n

noncomputable def finitePart (kind : Kind) (w : ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range 12, term kind w y n

noncomputable def error (kind : Kind) (w : ℂ) (y : ℝ) : ℂ :=
  full kind w y-finitePart kind w y

theorem full_eq_finite_add_error (kind : Kind) (w : ℂ) (y : ℝ) :
    full kind w y = finitePart kind w y+error kind w y := by
  unfold error
  ring

end Erdos513.ThetaJointJets
