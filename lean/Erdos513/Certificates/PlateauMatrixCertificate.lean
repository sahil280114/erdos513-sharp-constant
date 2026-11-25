/-
Compact split/rejection trees for the coupled matrices. Rational quadratic
witnesses are certificates only; all their inequalities are checked exactly.
-/
import Erdos513.Certificates.PlateauQuadraticIntervals
import Erdos513.Certificates.PlateauMatrixDomain

namespace Erdos513.Certificates.PlateauMatrixCertificate
open EndpointInterval CompactBoxChecker PlateauMatrixChecker
open PlateauQuadraticIntervals (Witness)

def FeasibleCompression (p : Parameters) : Prop :=
  p 0 ≤ p 1 ∧ |(secondRow p).g| ≤ 1 ∧ |(secondRow p).a1| ≤ 1 ∧
  |(secondRow p).f0| ≤ 1 ∧ |(secondRow p).f1| ≤ 1 ∧
  PlateauGram.CompressionBound (cap:ℝ) (firstRow p) ∧
  PlateauGram.CompressionBound (cap:ℝ) (secondRow p)

theorem feasible_of_compression {p : Parameters} (h : FeasibleCompression p) : Feasible p :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
    PlateauGram.necessary_of_compressionBound h.2.2.2.2.2.1,
    PlateauGram.necessary_of_compressionBound h.2.2.2.2.2.2⟩

inductive Rejection where
  | ordinary
  | first (w : Witness)
  | second (w : Witness)
  deriving Repr

def Rejection.check (cert : Rejection) (b : MatrixBox) : Bool :=
  match cert with
  | .ordinary => PlateauMatrixChecker.reject b
  | .first w => PlateauQuadraticIntervals.reject exponent c2 (firstIntervals (trim b)) w
  | .second w =>
    let b := trim b
    if 0<(b 0).lo ∧ 0<(b 1).lo ∧ 0<((b 0).mul exponent (b 1)).lo then
      PlateauQuadraticIntervals.reject exponent c2 (clippedSecond b) w
    else false

theorem Rejection.check_sound (cert : Rejection) (b : MatrixBox) (p : Parameters)
    (hb : Within exponent b p) (hc : cert.check b=true) : ¬FeasibleCompression p := by
  intro hp
  have hf := feasible_of_compression hp
  cases cert with
  | ordinary => exact PlateauMatrixChecker.reject_sound b p hb hc hf
  | first w =>
    exact PlateauQuadraticIntervals.reject_sound cap_squared_enclosed
      (first_encl (trim_encl hb hp.1)) w hc hp.2.2.2.2.2.1
  | second w =>
    simp only [Rejection.check] at hc
    split at hc
    · rename_i hpos
      exact PlateauQuadraticIntervals.reject_sound cap_squared_enclosed
        (clipped_second_encl (trim_encl hb hp.1) hpos hf) w hc hp.2.2.2.2.2.2
    · simp at hc

inductive Tree where
  | leaf (cert : Rejection)
  | node (axis : Fin 6) (lower upper : Tree)
  deriving Repr

def Tree.check : Tree → MatrixBox → Bool
  | .leaf cert,b => cert.check b
  | .node axis lower upper,b =>
    let cut := midpoint b axis
    lower.check (left b axis cut) && upper.check (right b axis cut)

theorem Tree.check_sound (t : Tree) (b : MatrixBox) (p : Parameters)
    (hb : Within exponent b p) (hc : t.check b=true) : ¬FeasibleCompression p := by
  induction t generalizing b with
  | leaf cert => exact cert.check_sound b p hb hc
  | node axis lower upper ihl ihu =>
    simp only [Tree.check,Bool.and_eq_true] at hc
    rcases split_cover hb axis (midpoint b axis) with h | h
    · exact ihl _ h hc.1
    · exact ihu _ h hc.2

end Erdos513.Certificates.PlateauMatrixCertificate
