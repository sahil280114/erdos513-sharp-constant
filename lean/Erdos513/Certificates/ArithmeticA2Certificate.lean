/- Certified actual-row moment tables and leaves for Table A2. -/
import Erdos513.Certificates.ArithmeticA2Checker
import Erdos513.Certificates.ArithmeticRectangleCover
import Erdos513.Certificates.IntervalAnnotatedDAG
import Mathlib.Data.List.GetD

namespace Erdos513.Certificates.ArithmeticA2Certificate
open EndpointInterval ArithmeticRowsIntervals ArithmeticA1Checker

def expectedMoments (E : ℕ) (rows : List ArithmeticRows.Row) : List ComplexBox :=
  (List.range 26).map (fun j : ℕ => momentBox E rows (j/13) (((j%13:ℕ):ℤ)-6))

structure MomentData (E : ℕ) where
  rows : List ArithmeticRows.Row
  intervals : List ComplexBox
  valid : Erdos513.ArithmeticA2.Valid rows
  exact_moments : expectedMoments E rows=intervals

def MomentData.read (E : ℕ) (a : MomentData E) (g : ℕ) (n : ℤ) : ComplexBox :=
  a.intervals.getD (g*13+(n+6).toNat) (ComplexBox.ofInt E 0)

theorem MomentData.read_encl (E : ℕ) (a : MomentData E) (g : ℕ) (hg : g ≤ 1)
    (n : ℤ) (hn0 : -6 ≤ n) (hn1 : n ≤ 6) :
    (a.read E g n).Encl E (ArithmeticRows.moment a.rows g n) := by
  unfold MomentData.read
  rw [← a.exact_moments]
  have hidx : g*13+(n+6).toNat < (expectedMoments E a.rows).length := by
    simp only [expectedMoments,List.length_map,List.length_range]
    omega
  rw [List.getD_eq_getElem _ _ hidx]
  simp only [expectedMoments,List.getElem_map,List.getElem_range]
  have hj : (n+6).toNat<13 := by omega
  have hdiv : (g*13+(n+6).toNat)/13=g := by omega
  have hmod : (g*13+(n+6).toNat)%13=(n+6).toNat := by omega
  have he : (((n+6).toNat:ℤ)-6)=n := by omega
  rw [hdiv,hmod,he]
  exact moment_box_encl E a.rows g n a.valid.1

structure Leaf (E : ℕ) where
  rectangle : Rectangle
  data : MomentData E
  roots : Fin 5 → ℤ
  phase_lower : 0 ≤ rectangle.tl
  phase_upper : rectangle.th ≤ 1
  accepted : ArithmeticA2Checker.check E (data.read E) rectangle roots=true

theorem Leaf.lower_gt (E : ℕ) (leaf : Leaf E) (x t : ℝ) (h : leaf.rectangle.Contains x t) :
    Erdos513.ArithmeticA2.cap < Erdos513.ArithmeticA2.rowLower leaf.data.rows x t :=
  ArithmeticA2Checker.check_sound E (leaf.data.read E) (ArithmeticRows.moment leaf.data.rows)
    (leaf.data.read_encl E) leaf.rectangle leaf.roots leaf.accepted
      leaf.phase_lower leaf.phase_upper x t h

end Erdos513.Certificates.ArithmeticA2Certificate
