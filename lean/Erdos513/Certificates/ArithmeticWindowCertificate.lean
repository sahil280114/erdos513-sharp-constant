/- Proof-carrying actual rows for the deeper arithmetic windows.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.Certificates.ArithmeticWindowChecker

namespace Erdos513.Certificates.ArithmeticWindowCertificate
open ArithmeticA1Checker ArithmeticGroupedMoments ArithmeticRows
open Erdos513.ArithmeticWindow

theorem readMass_eq_all (E G : ℕ) (a : MomentData E G) (g : ℕ) :
    (a.readMass E G g:ℝ)=mass a.rows g := by
  by_cases hg : g<G
  · exact a.readMass_eq E G g hg
  · have hzero : groupWeight a.rows g=0 := by
      have h (rs : List Row) (hr : ∀ r∈rs,r.group<G) : groupWeight rs g=0 := by
        induction rs with
        | nil => simp [groupWeight]
        | cons r rs ih =>
          have hrg := hr r (by simp)
          have hne : r.group≠g := by omega
          have hrs : ∀ r∈rs,r.group<G := fun r h => hr r (by simp [h])
          simpa [groupWeight,hne] using ih hrs
      exact h a.rows a.valid.2
    rw [mass_eq,hzero]
    unfold MomentData.readMass
    rw [←a.exact_masses,List.getD_eq_default]
    · simp
    · simpa [expectedMasses] using Nat.le_of_not_gt hg

structure Leaf (E : ℕ) (p : Window) where
  rectangle : Rectangle
  data : MomentData E p.groups
  roots : Fin (p.length-1) → ℤ
  phase_lower : 0≤rectangle.tl
  phase_upper : rectangle.th≤1
  accepted : ArithmeticWindowChecker.check E p (data.read E p.groups)
    (data.readMass E p.groups) rectangle roots=true

theorem Leaf.valid_rows (E : ℕ) (p : Window) (leaf : Leaf E p) :
    Erdos513.ArithmeticWindow.Valid p leaf.data.rows := leaf.data.valid

theorem Leaf.lower_gt (E : ℕ) (p : Window) (hp : Geometry p) (leaf : Leaf E p)
    (x t : ℝ) (h : leaf.rectangle.Contains x t) :
    cap<rowLower p leaf.data.rows x t := by
  have he : (fun g => (leaf.data.readMass E p.groups g:ℝ))=mass leaf.data.rows :=
    funext (readMass_eq_all E p.groups leaf.data)
  have h' := ArithmeticWindowChecker.check_sound E p hp (leaf.data.read E p.groups)
    (moment leaf.data.rows) (leaf.data.read_encl E p.groups)
    (leaf.data.readMass E p.groups) leaf.rectangle leaf.roots leaf.accepted
    leaf.phase_lower leaf.phase_upper x t h
  simpa only [rowLower,he] using h'

end Erdos513.Certificates.ArithmeticWindowCertificate
