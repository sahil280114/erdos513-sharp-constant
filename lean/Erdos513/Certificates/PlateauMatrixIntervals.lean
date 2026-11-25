/-
The compact interval evaluation of the seven actual Section6 Gram minors.
Diagonal clipping uses the necessary nonnegativity, and is proved sound.
-/
import Erdos513.Certificates.CompactBoxChecker
import Erdos513.PlateauGram

namespace Erdos513.Certificates.PlateauMatrixIntervals
open EndpointInterval

structure Row where
  g : Interval
  a0 : Interval
  a1 : Interval
  b0 : Interval
  b1 : Interval
  f0 : Interval
  f1 : Interval
  deriving Repr, Inhabited

def Row.Encl (E : ℕ) (r : Row) (v : PlateauGram.Row) : Prop :=
  r.g.Encl E v.g ∧ r.a0.Encl E v.a0 ∧ r.a1.Encl E v.a1 ∧
  r.b0.Encl E v.b0 ∧ r.b1.Encl E v.b1 ∧ r.f0.Encl E v.f0 ∧ r.f1.Encl E v.f1

def tests (E : ℕ) (c2 : Interval) (r : Row) : Fin 7 → Interval :=
  let d2 := c2.sub (r.g.square E) |>.sub ((r.a0.square E).add (r.a1.square E))
  let d1 := d2.sub ((r.b0.square E).add (r.b1.square E))
  let d0 := d1.sub ((r.f0.square E).add (r.f1.square E))
  let t0 := d0.nonneg
  let t1 := d1.nonneg
  let t2 := d2.nonneg
  let o12 := ((r.g.mul E r.a1).add (r.a0.mul E r.b0)).add (r.a1.mul E r.b1)
  let o01 := (o12.add (r.b0.mul E r.f0)).add (r.b1.mul E r.f1)
  let o02 := ((r.g.mul E r.b1).add (r.a0.mul E r.f0)).add (r.a1.mul E r.f1)
  let m01 := (t0.mul E t1).sub (o01.square E)
  let m02 := (t0.mul E t2).sub (o02.square E)
  let m12 := (t1.mul E t2).sub (o12.square E)
  let det := ((((t0.mul E t1).mul E t2).sub
    ((((Interval.ofInt E 2).mul E o01).mul E o02).mul E o12)).sub
      (t0.mul E (o12.square E))).sub (t1.mul E (o02.square E)) |>.sub
        (t2.mul E (o01.square E))
  ![d0,d1,d2,m01,m02,m12,det]

theorem tests_encl {E : ℕ} {c2 : Interval} {C : ℝ} {r : Row} {v : PlateauGram.Row}
    (hc : c2.Encl E (C^2)) (hr : r.Encl E v) (h : PlateauGram.Necessary C v)
    (i : Fin 7) : (tests E c2 r i).Encl E (PlateauGram.tests C v i) := by
  obtain ⟨hg,ha0,ha1,hb0,hb1,hf0,hf1⟩ := hr
  have hd2 := Interval.sub_encl (Interval.sub_encl hc (Interval.square_encl hg))
    (Interval.add_encl (Interval.square_encl ha0) (Interval.square_encl ha1))
  have hd1 := Interval.sub_encl hd2
    (Interval.add_encl (Interval.square_encl hb0) (Interval.square_encl hb1))
  have hd0 := Interval.sub_encl hd1
    (Interval.add_encl (Interval.square_encl hf0) (Interval.square_encl hf1))
  have ht0 := Interval.nonneg_encl hd0 (show 0 ≤ PlateauGram.d0 C v from h 0)
  have ht1 := Interval.nonneg_encl hd1 (show 0 ≤ PlateauGram.d1 C v from h 1)
  have ht2 := Interval.nonneg_encl hd2 (show 0 ≤ PlateauGram.d2 C v from h 2)
  have ho12 := Interval.add_encl (Interval.add_encl (Interval.mul_encl hg ha1)
    (Interval.mul_encl ha0 hb0)) (Interval.mul_encl ha1 hb1)
  have ho01 := Interval.add_encl (Interval.add_encl ho12 (Interval.mul_encl hb0 hf0))
    (Interval.mul_encl hb1 hf1)
  have ho02 := Interval.add_encl (Interval.add_encl (Interval.mul_encl hg hb1)
    (Interval.mul_encl ha0 hf0)) (Interval.mul_encl ha1 hf1)
  have hm01 := Interval.sub_encl (Interval.mul_encl ht0 ht1) (Interval.square_encl ho01)
  have hm02 := Interval.sub_encl (Interval.mul_encl ht0 ht2) (Interval.square_encl ho02)
  have hm12 := Interval.sub_encl (Interval.mul_encl ht1 ht2) (Interval.square_encl ho12)
  have hdet := Interval.sub_encl (Interval.sub_encl (Interval.sub_encl
    (Interval.sub_encl (Interval.mul_encl (Interval.mul_encl ht0 ht1) ht2)
      (Interval.mul_encl (Interval.mul_encl (Interval.mul_encl (Interval.ofInt_encl E 2) ho01) ho02) ho12))
        (Interval.mul_encl ht0 (Interval.square_encl ho12)))
          (Interval.mul_encl ht1 (Interval.square_encl ho02)))
            (Interval.mul_encl ht2 (Interval.square_encl ho01))
  fin_cases i <;> first
  | exact hd0
  | exact hd1
  | exact hd2
  | exact hm01
  | exact hm02
  | exact hm12
  | exact hdet

def reject (E : ℕ) (c2 : Interval) (r : Row) : Bool :=
  let v := tests E c2 r
  (v 0).negative || (v 1).negative || (v 2).negative || (v 3).negative ||
    (v 4).negative || (v 5).negative || (v 6).negative

theorem reject_sound {E : ℕ} {c2 : Interval} {C : ℝ} {r : Row} {v : PlateauGram.Row}
    (hc : c2.Encl E (C^2)) (hr : r.Encl E v) (hj : reject E c2 r=true) :
    ¬PlateauGram.Necessary C v := by
  intro h
  have hn (i : Fin 7) : ¬(tests E c2 r i).negative=true := by
    intro hh
    exact not_lt_of_ge (h i) (Interval.lt_zero_of_negative hh (tests_encl hc hr h i))
  simp only [reject,Bool.or_eq_true,or_assoc] at hj
  rcases hj with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact hn 0 h0
  · exact hn 1 h1
  · exact hn 2 h2
  · exact hn 3 h3
  · exact hn 4 h4
  · exact hn 5 h5
  · exact hn 6 h6

end Erdos513.Certificates.PlateauMatrixIntervals
