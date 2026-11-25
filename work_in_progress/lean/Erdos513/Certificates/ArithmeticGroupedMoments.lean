/- Reusable actual-row moment and mass certificates for Tables A5--K. -/
import Erdos513.Certificates.ArithmeticRowsIntervals
import Erdos513.Certificates.IntervalAnnotatedDAG
import Mathlib.Data.List.GetD

namespace Erdos513.Certificates.ArithmeticGroupedMoments
open EndpointInterval ArithmeticRowsIntervals ArithmeticRows

def groupWeight (rows : List Row) (g : ℕ) : ℕ :=
  (rows.map fun r => if r.group=g then r.weight else 0).sum

def massQ (rows : List Row) (g : ℕ) : ℚ := (groupWeight rows g:ℚ)/(total rows:ℚ)

theorem mass_eq (rows : List Row) (g : ℕ) :
    mass rows g=(groupWeight rows g:ℝ)/(total rows:ℝ) := by
  have h (d : ℕ) (rs : List Row) :
      (rs.map fun r => if r.group=g then normalizedWeight d r else 0).sum=
        (groupWeight rs g:ℝ)/(d:ℝ) := by
    induction rs with
    | nil => simp [groupWeight]
    | cons r rs ih =>
      change (if r.group=g then normalizedWeight d r else 0)+
        (rs.map fun r => if r.group=g then normalizedWeight d r else 0).sum=
          (((if r.group=g then r.weight else 0)+groupWeight rs g:ℕ):ℝ)/(d:ℝ)
      rw [ih]
      by_cases hr : r.group=g <;> simp [hr,normalizedWeight,add_div]
  exact h (total rows) rows

theorem massQ_cast (rows : List Row) (g : ℕ) : (massQ rows g:ℝ)=mass rows g := by
  rw [mass_eq]
  simp [massQ]

def Valid (rows : List Row) (G : ℕ) : Prop := 0<total rows ∧ ∀ r∈rows, r.group<G

/-- Frequencies -9 through 9 cover all later A and K comparisons. -/
def expectedMoments (E G : ℕ) (rows : List Row) : List ComplexBox :=
  (List.range (G*19)).map (fun j : ℕ => momentBox E rows (j/19) (((j%19:ℕ):ℤ)-9))

def expectedMasses (G : ℕ) (rows : List Row) : List ℚ :=
  (List.range G).map (massQ rows)

structure MomentData (E G : ℕ) where
  rows : List Row
  intervals : List ComplexBox
  masses : List ℚ
  valid : Valid rows G
  exact_moments : expectedMoments E G rows=intervals
  exact_masses : expectedMasses G rows=masses

def MomentData.read (E G : ℕ) (a : MomentData E G) (g : ℕ) (n : ℤ) : ComplexBox :=
  a.intervals.getD (g*19+(n+9).toNat) (ComplexBox.ofInt E 0)

def MomentData.readMass (E G : ℕ) (a : MomentData E G) (g : ℕ) : ℚ :=
  a.masses.getD g 0

theorem MomentData.read_encl (E G : ℕ) (a : MomentData E G) (g : ℕ) (hg : g<G)
    (n : ℤ) (hn0 : -9≤n) (hn1 : n≤9) :
    (a.read E G g n).Encl E (moment a.rows g n) := by
  unfold MomentData.read
  rw [← a.exact_moments]
  have hidx : g*19+(n+9).toNat<(expectedMoments E G a.rows).length := by
    simp only [expectedMoments,List.length_map,List.length_range]
    omega
  rw [List.getD_eq_getElem _ _ hidx]
  simp only [expectedMoments,List.getElem_map,List.getElem_range]
  have hj : (n+9).toNat<19 := by omega
  have hdiv : (g*19+(n+9).toNat)/19=g := by omega
  have hmod : (g*19+(n+9).toNat)%19=(n+9).toNat := by omega
  have he : (((n+9).toNat:ℤ)-9)=n := by omega
  rw [hdiv,hmod,he]
  exact moment_box_encl E a.rows g n a.valid.1

theorem MomentData.readMass_eq (E G : ℕ) (a : MomentData E G) (g : ℕ) (hg : g<G) :
    (a.readMass E G g:ℝ)=mass a.rows g := by
  unfold MomentData.readMass
  rw [← a.exact_masses]
  have hidx : g<(expectedMasses G a.rows).length := by simpa [expectedMasses] using hg
  rw [List.getD_eq_getElem _ _ hidx]
  simp only [expectedMasses,List.getElem_map,List.getElem_range]
  exact massQ_cast a.rows g

end Erdos513.Certificates.ArithmeticGroupedMoments
