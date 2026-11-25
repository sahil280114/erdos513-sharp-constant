/- Proof-carrying K rows and checked comparison leaves.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.Certificates.ArithmeticKChecker
import Erdos513.Certificates.ArithmeticKDiskChecker

namespace Erdos513.Certificates.ArithmeticKCertificate
open ArithmeticKCoefficients ArithmeticPairCoefficients ArithmeticGroupedMoments
open ArithmeticKBounds RationalBoxCover ArithmeticRows

def coefficientCheck (a b : Boxes) : Bool := decide (a.base=b.base ∧ a.x=b.x ∧ a.y=b.y ∧
  ∀ s : Bool,∀ i : Fin 7,a.A s (i.val+1)=b.A s (i.val+1) ∧
    a.B s (i.val+1)=b.B s (i.val+1) ∧ a.D s (i.val+1)=b.D s (i.val+1) ∧
      a.E s (i.val+1)=b.E s (i.val+1))

theorem coefficientCheck_sound {a b : Boxes} (h : coefficientCheck a b=true)
    {E : ℕ} {c : Coefficients} (hb : b.Encl E c) : a.Encl E c := by
  simp only [coefficientCheck,decide_eq_true_eq] at h
  refine ⟨by simpa [h.1] using hb.1,by simpa [h.2.1] using hb.2.1,
    by simpa [h.2.2.1] using hb.2.2.1,?_⟩
  intro s n hn hn7
  let i : Fin 7 := ⟨n-1,by omega⟩
  have hi : i.val+1=n := by dsimp [i]; omega
  have he := h.2.2.2 s i
  rw [hi] at he
  simpa only [he.1,he.2.1,he.2.2.1,he.2.2.2] using hb.2.2.2 s n hn hn7

structure RowData (E : ℕ) where
  moments : MomentData E 9
  boxes : Boxes
  exact_coefficients : coefficientCheck boxes
    (ofMomentsBox E (moments.read E 9) (moments.readMass E 9))=true

theorem RowData.encl (E : ℕ) (d : RowData E) :
    d.boxes.Encl E (ofMoments (moment d.moments.rows) (mass d.moments.rows)) := by
  have h := coefficientCheck_sound d.exact_coefficients (ofMomentsBox_encl E
    (d.moments.read E 9) (moment d.moments.rows) (d.moments.readMass E 9) (d.moments.read_encl E 9))
  have he : (fun g => (d.moments.readMass E 9 g:ℝ))=mass d.moments.rows :=
    funext (ArithmeticWindowCertificate.readMass_eq_all E 9 d.moments)
  simpa only [he] using h

structure Leaf (E : ℕ) where
  box : Box 4
  data : RowData E
  bounds : Roots
  corners : (Fin 4 → Bool) → Bool → Fin 7 → ℤ
  accepted : ArithmeticKChecker.check E data.boxes bounds box corners=true

theorem Leaf.lower_gt (E : ℕ) (l : Leaf E) (x : Fin 4 → ℝ) (hx : l.box.Contains x) :
    ArithmeticPair.cap<ArithmeticPair.rowLower l.data.moments.rows (x 0) (x 1) (x 2) (x 3) := by
  have h := ArithmeticKChecker.check_sound E l.data.boxes _ (l.data.encl E)
    l.bounds l.box l.corners l.accepted x hx
  simpa only [value_ofMoments,ArithmeticPair.rowLower] using h

inductive CoverLeaf (E : ℕ) where
  | order (box : Box 4) (checked : ArithmeticKDiskChecker.orderCheck box=true)
  | disk (box : Box 4) (checked : ArithmeticKDiskChecker.diskCheck box=true)
  | comparison (leaf : Leaf E)

def CoverLeaf.box {E : ℕ} : CoverLeaf E → Box 4
  | .order b _ => b
  | .disk b _ => b
  | .comparison l => l.box

theorem CoverLeaf.alternative {E : ℕ} (l : CoverLeaf E) (v : Fin 4 → ℝ)
    (hv : l.box.Contains v) (ho : v 0≤v 2) :
    (‖(v 0:ℂ)*chi (v 1)^2-LocalizationGeometry.center‖≤(1/40:ℝ) ∧
      ‖(v 2:ℂ)*chi (v 3)^2-LocalizationGeometry.center‖≤(1/40:ℝ)) ∨
    ∃ rows : List Row,ArithmeticPair.Valid rows ∧
      ArithmeticPair.cap<ArithmeticPair.rowLower rows (v 0) (v 1) (v 2) (v 3) := by
  cases l with
  | order b h => exact False.elim ((not_lt_of_ge ho) (ArithmeticKDiskChecker.order_check_sound b h v hv))
  | disk b h => exact Or.inl (ArithmeticKDiskChecker.disk_check_sound b h v hv)
  | comparison l => exact Or.inr ⟨l.data.moments.rows,l.data.moments.valid,l.lower_gt E v hv⟩

end Erdos513.Certificates.ArithmeticKCertificate
