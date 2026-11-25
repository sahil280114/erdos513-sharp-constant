/- Directed enclosures of the actual nine-group Table K coefficients.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPairCoefficients
import Erdos513.Certificates.ArithmeticWindowCertificate

namespace Erdos513.Certificates.ArithmeticKCoefficients
open EndpointInterval ArithmeticWindowIntervals ArithmeticPairCoefficients ArithmeticPair
open ArithmeticRows
open scoped BigOperators

structure Boxes where
  base : ComplexBox
  x : ComplexBox
  y : ComplexBox
  A : Bool → ℕ → ComplexBox
  B : Bool → ℕ → ComplexBox
  D : Bool → ℕ → ComplexBox
  E : Bool → ℕ → ComplexBox

def Boxes.Encl (b : Boxes) (E : ℕ) (c : Coefficients) : Prop :=
  b.base.Encl E c.base ∧ b.x.Encl E c.x ∧ b.y.Encl E c.y ∧
  ∀ side n,1≤n → n≤7 → (b.A side n).Encl E (c.A side n) ∧
    (b.B side n).Encl E (c.B side n) ∧ (b.D side n).Encl E (c.D side n) ∧
      (b.E side n).Encl E (c.E side n)

def zero (E : ℕ) : ComplexBox := ComplexBox.ofInt E 0
def scaled (E : ℕ) (q : ℚ) (z : ComplexBox) : ComplexBox :=
  ComplexBox.smul E (Interval.rational E q) z

theorem scaled_encl {E : ℕ} (q : ℚ) {b : ComplexBox} {z : ℂ} (hz : b.Encl E z) :
    (scaled E q b).Encl E ((q:ℂ)*z) := by
  simpa [scaled] using ComplexBox.smul_encl (Interval.rational_encl E q) hz

def nearQ (g n : ℕ) : ℚ := radius^(Theta.triangular (depth g)+Theta.triangular (n-1))/radius^(depth g*n)
def farQ (g n : ℕ) : ℚ := radius^(Theta.triangular (depth g)+Theta.triangular (n-1)+depth g*(n+1))
def knownQ (g : ℕ) : ℚ := radius^Theta.triangular (depth g)
def slopeQ (g : ℕ) : ℚ := radius^(Theta.triangular (depth g)+depth g)

def ofMomentsBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (σ : ℕ → ℚ) : Boxes where
  base := (((M 0 0).add (M 0 1)).add
    (sumBox E 9 (fun g => if leftGroup g then scaled E (knownQ g) (M g 0)
      else if rightGroup g then scaled E (knownQ g) (M g 1) else zero E))).add
      (ComplexBox.rational E (capQ*(σ 4+σ 8)) 0)
  x := sumBox E 9 (fun g => if leftGroup g then scaled E (slopeQ g) (M g 1) else zero E)
  y := sumBox E 9 (fun g => if rightGroup g then scaled E (slopeQ g) (M g 0) else zero E)
  A := fun side n => sumBox E 9 (fun g => if sameGroup side g then
    scaled E (nearQ g n) (M g (mode side n)) else zero E)
  B := fun side n => scaled E (radius^Theta.triangular (n-1)) (M 0 (mode side n))
  D := fun side n => sumBox E 9 (fun g => if sameGroup (!side) g then
    scaled E (farQ g n) (M g (mode side n)) else zero E)
  E := fun side n => if n=2 then
    (scaled E (capQ*σ (if side then 8 else 4)) (directionBox E window 2)).neg else zero E

theorem ofMomentsBox_encl (E : ℕ) (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (σ : ℕ → ℚ) (hm : ∀ g,g<9 → ∀ n : ℤ,-9≤n → n≤9 → (M g n).Encl E (m g n)) :
    (ofMomentsBox E M σ).Encl E (ofMoments m (fun g => (σ g:ℝ))) := by
  have hz : (zero E).Encl E (0:ℂ) := by simpa [zero] using ComplexBox.ofInt_encl E 0
  have hk : (sumBox E 9 (fun g => if leftGroup g then scaled E (knownQ g) (M g 0)
      else if rightGroup g then scaled E (knownQ g) (M g 1) else zero E)).Encl E
      (∑ g∈Finset.range 9,if leftGroup g then (radius^Theta.triangular (depth g):ℂ)*m g 0
        else if rightGroup g then (radius^Theta.triangular (depth g):ℂ)*m g 1 else 0) := by
    apply sumBox_encl
    intro g hg
    split
    · simpa [knownQ] using scaled_encl (knownQ g) (hm g hg 0 (by omega) (by omega))
    · split
      · simpa [knownQ] using scaled_encl (knownQ g) (hm g hg 1 (by omega) (by omega))
      · exact hz
  have hmass : (ComplexBox.rational E (capQ*(σ 4+σ 8)) 0).Encl E
      ((ArithmeticPair.cap*((σ 4:ℝ)+(σ 8:ℝ)):ℝ):ℂ) := by
    have h := ComplexBox.rational_encl E (capQ*(σ 4+σ 8)) 0
    convert h using 1
    apply Complex.ext <;> simp [capQ,ArithmeticPair.cap,ArithmeticWindow.cap,ArithmeticA3.cap]
  refine ⟨?_,?_,?_,?_⟩
  · exact ComplexBox.add_encl (ComplexBox.add_encl
      (ComplexBox.add_encl (hm 0 (by omega) 0 (by omega) (by omega))
        (hm 0 (by omega) 1 (by omega) (by omega))) hk) hmass
  · apply sumBox_encl
    intro g hg
    change (if leftGroup g then scaled E (slopeQ g) (M g 1) else zero E).Encl E _
    split
    · simpa [slopeQ] using scaled_encl (slopeQ g) (hm g hg 1 (by omega) (by omega))
    · exact hz
  · apply sumBox_encl
    intro g hg
    change (if rightGroup g then scaled E (slopeQ g) (M g 0) else zero E).Encl E _
    split
    · simpa [slopeQ] using scaled_encl (slopeQ g) (hm g hg 0 (by omega) (by omega))
    · exact hz
  · intro side n hn hn7
    have hmode : -9≤mode side n ∧ mode side n≤9 := by cases side <;> simp [mode] <;> omega
    refine ⟨?_,?_,?_,?_⟩
    · apply sumBox_encl
      intro g hg
      change (if sameGroup side g then scaled E (nearQ g n) (M g (mode side n)) else zero E).Encl E _
      split
      · simpa [nearQ] using scaled_encl (nearQ g n) (hm g hg _ hmode.1 hmode.2)
      · exact hz
    · simpa [ofMomentsBox,ofMoments,middle] using
        scaled_encl (radius^Theta.triangular (n-1)) (hm 0 (by omega) _ hmode.1 hmode.2)
    · apply sumBox_encl
      intro g hg
      change (if sameGroup (!side) g then scaled E (farQ g n) (M g (mode side n)) else zero E).Encl E _
      split
      · simpa [farQ] using scaled_encl (farQ g n) (hm g hg _ hmode.1 hmode.2)
      · exact hz
    · by_cases hn2 : n=2
      · have h := ComplexBox.neg_encl (scaled_encl (capQ*σ (if side then 8 else 4))
          (direction_box_encl E window 2))
        simpa [ofMomentsBox,ofMoments,hn2,capQ,ArithmeticPair.cap,
          ArithmeticWindow.cap,ArithmeticA3.cap] using h
      · simpa [ofMomentsBox,ofMoments,hn2] using hz

def polynomialBox (E : ℕ) (b : Boxes) (side : Bool) (n : ℕ) (x y : ℚ) : ComplexBox :=
  (b.A side n).add (scaled E (x^n) ((b.B side n).add (scaled E (y^(n+1)) (b.D side n))))
def factorBox (E : ℕ) (b : Boxes) (side : Bool) (n : ℕ) (x y t : ℚ) : ComplexBox :=
  let phase := (RationalComplex.chi t).pow (2*n)
  ((ComplexBox.rational E phase.re phase.im).mul E (polynomialBox E b side n x y)).add (b.E side n)

theorem polynomialBox_encl (E : ℕ) (b : Boxes) (c : Coefficients) (hb : b.Encl E c)
    (side : Bool) (n : ℕ) (hn : 1≤n) (hn7 : n≤7) (x y : ℚ) :
    (polynomialBox E b side n x y).Encl E
      (ArithmeticPairInterpolationCore.polynomial (c.A side n) (c.B side n) (c.D side n) n (x:ℝ) (y:ℝ)) := by
  have h := hb.2.2.2 side n hn hn7
  simpa [polynomialBox,ArithmeticPairInterpolationCore.polynomial] using
    ComplexBox.add_encl h.1 (scaled_encl (x^n) (ComplexBox.add_encl h.2.1 (scaled_encl (y^(n+1)) h.2.2.1)))

theorem factorBox_encl (E : ℕ) (b : Boxes) (c : Coefficients) (hb : b.Encl E c)
    (side : Bool) (n : ℕ) (hn : 1≤n) (hn7 : n≤7) (x y t : ℚ) :
    (factorBox E b side n x y t).Encl E
      (ArithmeticPairInterpolationCore.factor (c.A side n) (c.B side n) (c.D side n) (c.E side n) n
        (x:ℝ) (y:ℝ) (t:ℝ)) := by
  have hp : (ComplexBox.rational E ((RationalComplex.chi t).pow (2*n)).re
      ((RationalComplex.chi t).pow (2*n)).im).Encl E (chi (t:ℝ)^(2*n)) := by
    rw [←RationalComplex.val_chi,←RationalComplex.val_pow]
    exact ComplexBox.rational_encl E _ _
  exact ComplexBox.add_encl (ComplexBox.mul_encl hp (polynomialBox_encl E b c hb side n hn hn7 x y))
    (hb.2.2.2 side n hn hn7).2.2.2

end Erdos513.Certificates.ArithmeticKCoefficients
