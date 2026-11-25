/-
Exact rational test vectors for finite multiplication-compression bounds.
Choosing a vector requires no trusted optimization: every proposed vector is
validated by the integer interval checker below.
-/
import Erdos513.Certificates.PlateauMatrixChecker

namespace Erdos513.Certificates.PlateauQuadraticIntervals
open EndpointInterval
open scoped Matrix BigOperators

structure Witness where
  q0 : ℤ
  q1 : ℤ
  q2 : ℤ
  deriving Repr, Inhabited, DecidableEq

noncomputable def Witness.vector (w : Witness) : Fin 3 → ℝ :=
  ![(w.q0:ℝ),(w.q1:ℝ),(w.q2:ℝ)]

def test (E : ℕ) (c2 : Interval) (r : PlateauMatrixIntervals.Row) (w : Witness) : Interval :=
  let q0 := Interval.ofInt E w.q0
  let q1 := Interval.ofInt E w.q1
  let q2 := Interval.ofInt E w.q2
  let u1 := r.g.mul E q0
  let u2 := r.a0.mul E q0
  let u3 := (r.a1.mul E q0).add (r.g.mul E q1)
  let u4 := (r.b0.mul E q0).add (r.a0.mul E q1)
  let u5 := ((r.b1.mul E q0).add (r.a1.mul E q1)).add (r.g.mul E q2)
  let u6 := ((r.f0.mul E q0).add (r.b0.mul E q1)).add (r.a0.mul E q2)
  let u7 := ((r.f1.mul E q0).add (r.b1.mul E q1)).add (r.a1.mul E q2)
  let energy := ((((((u1.square E).add (u2.square E)).add (u3.square E)).add
    (u4.square E)).add (u5.square E)).add (u6.square E)).add (u7.square E)
  (c2.mul E (Interval.ofInt E (w.q0^2+w.q1^2+w.q2^2))).sub energy

theorem test_encl {E : ℕ} {c2 : Interval} {C : ℝ}
    {r : PlateauMatrixIntervals.Row} {v : PlateauGram.Row}
    (hc : c2.Encl E (C^2)) (hr : r.Encl E v) (w : Witness) :
    (test E c2 r w).Encl E (C^2*(∑ j, (w.vector j)^2)-
      ∑ k, ((PlateauGram.compression v *ᵥ w.vector) k)^2) := by
  obtain ⟨hg,ha0,ha1,hb0,hb1,hf0,hf1⟩ := hr
  have hq0 := Interval.ofInt_encl E w.q0
  have hq1 := Interval.ofInt_encl E w.q1
  have hq2 := Interval.ofInt_encl E w.q2
  have hu1 := Interval.mul_encl hg hq0
  have hu2 := Interval.mul_encl ha0 hq0
  have hu3 := Interval.add_encl (Interval.mul_encl ha1 hq0) (Interval.mul_encl hg hq1)
  have hu4 := Interval.add_encl (Interval.mul_encl hb0 hq0) (Interval.mul_encl ha0 hq1)
  have hu5 := Interval.add_encl (Interval.add_encl (Interval.mul_encl hb1 hq0)
    (Interval.mul_encl ha1 hq1)) (Interval.mul_encl hg hq2)
  have hu6 := Interval.add_encl (Interval.add_encl (Interval.mul_encl hf0 hq0)
    (Interval.mul_encl hb0 hq1)) (Interval.mul_encl ha0 hq2)
  have hu7 := Interval.add_encl (Interval.add_encl (Interval.mul_encl hf1 hq0)
    (Interval.mul_encl hb1 hq1)) (Interval.mul_encl ha1 hq2)
  have he := Interval.add_encl (Interval.add_encl (Interval.add_encl
    (Interval.add_encl (Interval.add_encl (Interval.add_encl
      (Interval.square_encl hu1) (Interval.square_encl hu2))
        (Interval.square_encl hu3)) (Interval.square_encl hu4))
          (Interval.square_encl hu5)) (Interval.square_encl hu6)) (Interval.square_encl hu7)
  have hq := Interval.ofInt_encl E (w.q0^2+w.q1^2+w.q2^2)
  have h := Interval.sub_encl (Interval.mul_encl hc hq) he
  convert h using 1 <;> first
  | rfl
  | (simp [Witness.vector,PlateauGram.compression,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]; ring)

def reject (E : ℕ) (c2 : Interval) (r : PlateauMatrixIntervals.Row) (w : Witness) : Bool :=
  (test E c2 r w).negative

theorem reject_sound {E : ℕ} {c2 : Interval} {C : ℝ}
    {r : PlateauMatrixIntervals.Row} {v : PlateauGram.Row}
    (hc : c2.Encl E (C^2)) (hr : r.Encl E v) (w : Witness)
    (hj : reject E c2 r w=true) : ¬PlateauGram.CompressionBound C v := by
  intro hb
  have ht := Interval.lt_zero_of_negative hj (test_encl hc hr w)
  have hh := hb w.vector
  linarith

end Erdos513.Certificates.PlateauQuadraticIntervals
