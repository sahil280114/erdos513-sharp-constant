/-
Sound local rejection for the coupled Section6 matrices. The real predicate
uses the actual Gram rows, rather than the interval checker as a hypothesis.
-/
import Erdos513.Certificates.PlateauMatrixIntervals

namespace Erdos513.Certificates.PlateauMatrixChecker
open EndpointInterval CompactBoxChecker

abbrev Parameters := Fin 6 → ℝ
abbrev MatrixBox := Box 6
def exponent : ℕ := 32
def cap : ℚ := 171/100
def c2 : Interval := Interval.rat exponent 29241 10000
def one : Interval := Interval.ofInt exponent 1
def unit : Interval := ⟨-scale exponent,scale exponent⟩

noncomputable def firstRow (p : Parameters) : PlateauGram.Row :=
  ⟨p 5,1,p 2,1,p 1,p 3,p 4⟩
noncomputable def secondRow (p : Parameters) : PlateauGram.Row :=
  ⟨(p 0)^2*p 5/p 1,p 0,p 0*p 2/p 1,1,1,p 3/p 0,p 4/(p 0*p 1)⟩

def Feasible (p : Parameters) : Prop :=
  p 0 ≤ p 1 ∧ |(secondRow p).g| ≤ 1 ∧ |(secondRow p).a1| ≤ 1 ∧
  |(secondRow p).f0| ≤ 1 ∧ |(secondRow p).f1| ≤ 1 ∧
  PlateauGram.Necessary (cap:ℝ) (firstRow p) ∧
  PlateauGram.Necessary (cap:ℝ) (secondRow p)

def trim (b : MatrixBox) : MatrixBox := ![
  ⟨(b 0).lo,min (b 0).hi (b 1).hi⟩,
  ⟨max (b 1).lo (b 0).lo,(b 1).hi⟩,b 2,b 3,b 4,b 5]
def firstIntervals (b : MatrixBox) : PlateauMatrixIntervals.Row :=
  ⟨b 5,one,b 2,one,b 1,b 3,b 4⟩
def rawSecond (b : MatrixBox) : PlateauMatrixIntervals.Row :=
  ⟨(((b 0).square exponent).mul exponent (b 5)).div exponent (b 1),
    b 0,((b 0).mul exponent (b 2)).div exponent (b 1),one,one,
    (b 3).div exponent (b 0),(b 4).div exponent ((b 0).mul exponent (b 1))⟩
def clippedSecond (b : MatrixBox) : PlateauMatrixIntervals.Row :=
  let r := rawSecond b
  ⟨r.g.inter unit,r.a0,r.a1.inter unit,r.b0,r.b1,r.f0.inter unit,r.f1.inter unit⟩
def reject (b : MatrixBox) : Bool :=
  if (b 1).hi < (b 0).lo then true else
  let b := trim b
  if PlateauMatrixIntervals.reject exponent c2 (firstIntervals b) then true else
  if 0<(b 0).lo ∧ 0<(b 1).lo ∧ 0<((b 0).mul exponent (b 1)).lo then
    let r := clippedSecond b
    r.g.empty || r.a1.empty || r.f0.empty || r.f1.empty ||
      PlateauMatrixIntervals.reject exponent c2 r
  else false

theorem cap_squared_enclosed : c2.Encl exponent ((cap:ℝ)^2) := by
  convert Interval.rat_encl exponent 29241 10000 (by norm_num) using 1 <;> norm_num [cap,c2]

theorem one_enclosed : one.Encl exponent (1:ℝ) := by
  simpa [one] using Interval.ofInt_encl exponent 1

theorem unit_encl {x : ℝ} (h : |x| ≤ 1) : unit.Encl exponent x := by
  rw [Interval.Encl]
  simpa [unit,(scale_real_pos exponent).ne',le_of_eq] using abs_le.mp h

theorem trim_encl {b : MatrixBox} {p : Parameters} (hb : Within exponent b p)
    (hp : p 0 ≤ p 1) : Within exponent (trim b) p := by
  intro i
  fin_cases i
  · rw [Interval.encl_scaled]
    have h0 := Interval.encl_scaled.mp (hb 0)
    have h1 := Interval.encl_scaled.mp (hb 1)
    change ((b 0).lo:ℝ) ≤ p 0*(scale exponent:ℝ) ∧
      p 0*(scale exponent:ℝ) ≤ (min (b 0).hi (b 1).hi:ℤ)
    simp only [Int.cast_min,le_min_iff]
    exact ⟨h0.1,h0.2,(mul_le_mul_of_nonneg_right hp (scale_real_pos exponent).le).trans h1.2⟩
  · rw [Interval.encl_scaled]
    have h0 := Interval.encl_scaled.mp (hb 0)
    have h1 := Interval.encl_scaled.mp (hb 1)
    change ((max (b 1).lo (b 0).lo:ℤ):ℝ) ≤ p 1*(scale exponent:ℝ) ∧
      p 1*(scale exponent:ℝ) ≤ ((b 1).hi:ℝ)
    simp only [Int.cast_max,max_le_iff]
    exact ⟨⟨h1.1,h0.1.trans (mul_le_mul_of_nonneg_right hp (scale_real_pos exponent).le)⟩,h1.2⟩
  · exact hb 2
  · exact hb 3
  · exact hb 4
  · exact hb 5

theorem first_encl {b : MatrixBox} {p : Parameters} (hb : Within exponent b p) :
    (firstIntervals b).Encl exponent (firstRow p) :=
  ⟨hb 5,one_enclosed,hb 2,one_enclosed,hb 1,hb 3,hb 4⟩

theorem raw_second_encl {b : MatrixBox} {p : Parameters} (hb : Within exponent b p)
    (hpos : 0<(b 0).lo ∧ 0<(b 1).lo ∧ 0<((b 0).mul exponent (b 1)).lo) :
    (rawSecond b).Encl exponent (secondRow p) := by
  refine ⟨?_,hb 0,?_,one_enclosed,one_enclosed,?_,?_⟩
  · exact Interval.div_encl (Interval.mul_encl (Interval.square_encl (hb 0)) (hb 5))
      (hb 1) hpos.2.1
  · exact Interval.div_encl (Interval.mul_encl (hb 0) (hb 2)) (hb 1) hpos.2.1
  · exact Interval.div_encl (hb 3) (hb 0) hpos.1
  · exact Interval.div_encl (hb 4) (Interval.mul_encl (hb 0) (hb 1)) hpos.2.2

theorem clipped_second_encl {b : MatrixBox} {p : Parameters} (hb : Within exponent b p)
    (hpos : 0<(b 0).lo ∧ 0<(b 1).lo ∧ 0<((b 0).mul exponent (b 1)).lo)
    (hp : Feasible p) : (clippedSecond b).Encl exponent (secondRow p) := by
  obtain ⟨hg,ha0,ha1,hb0,hb1,hf0,hf1⟩ := raw_second_encl hb hpos
  exact ⟨Interval.inter_encl hg (unit_encl hp.2.1),ha0,
    Interval.inter_encl ha1 (unit_encl hp.2.2.1),hb0,hb1,
    Interval.inter_encl hf0 (unit_encl hp.2.2.2.1),
    Interval.inter_encl hf1 (unit_encl hp.2.2.2.2.1)⟩

theorem reject_sound (b : MatrixBox) (p : Parameters) (hb : Within exponent b p)
    (hj : reject b=true) : ¬Feasible p := by
  intro hp
  unfold reject at hj
  split at hj
  · rename_i horder
    have h0 := Interval.encl_scaled.mp (hb 0)
    have h1 := Interval.encl_scaled.mp (hb 1)
    have hh : ((b 1).hi:ℝ)<(b 0).lo := by exact_mod_cast horder
    have hle := mul_le_mul_of_nonneg_right hp.1 (scale_real_pos exponent).le
    linarith
  · dsimp only at hj
    split at hj
    · rename_i hfirst
      exact PlateauMatrixIntervals.reject_sound cap_squared_enclosed
        (first_encl (trim_encl hb hp.1)) hfirst hp.2.2.2.2.2.1
    · split at hj
      · rename_i hpos
        have h := clipped_second_encl (trim_encl hb hp.1) hpos hp
        simp only [Bool.or_eq_true,or_assoc] at hj
        rcases hj with hg | ha | hf0 | hf1 | hm
        · exact Interval.not_encl_of_empty hg _ h.1
        · exact Interval.not_encl_of_empty ha _ h.2.2.1
        · exact Interval.not_encl_of_empty hf0 _ h.2.2.2.2.2.1
        · exact Interval.not_encl_of_empty hf1 _ h.2.2.2.2.2.2
        · exact PlateauMatrixIntervals.reject_sound cap_squared_enclosed h hm hp.2.2.2.2.2.2
      · simp at hj

/-- Widest-coordinate splitting, breaking ties by the first coordinate. -/
def chooseAxis (b : MatrixBox) : Fin 6 :=
  let choose (i j : Fin 6) := if (b i).hi-(b i).lo < (b j).hi-(b j).lo then j else i
  choose (choose (choose (choose (choose 0 1) 2) 3) 4) 5

def check := CompactBoxChecker.check chooseAxis reject

theorem check_sound (fuel : ℕ) (b : MatrixBox) (hc : check fuel b=true)
    (p : Parameters) (hp : Within exponent b p) : ¬Feasible p :=
  CompactBoxChecker.check_sound chooseAxis reject Feasible reject_sound fuel b hc p hp

end Erdos513.Certificates.PlateauMatrixChecker
