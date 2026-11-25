/- Factored exact enclosures for the corrected three-circle comparison. -/
import Erdos513.ArithmeticA5
import Erdos513.Certificates.ArithmeticA4Certificate
import Erdos513.Certificates.ArithmeticGroupedMoments

namespace Erdos513.Certificates.ArithmeticA5Intervals
open EndpointInterval ArithmeticA1Checker ArithmeticSectorSupport

def radiusQ : ℚ := 8/25
def capQ : ℚ := 85459/50000
def slackQ : ℚ := 3/400
def tailQ : ℚ := (1+radiusQ^35)*radiusQ^10/(1-radiusQ^5)
def reducedDegree (n : ℕ) : ℕ := (n-2)*(n-3)/2

noncomputable def reducedFactor (M : ℕ → ℤ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticA5.radius^(2*n-3):ℂ)*M 0 (-(n:ℤ))+
    (x^n:ℂ)*((ArithmeticA5.radius^(2*n-3):ℂ)*M 0 n)+
  (ArithmeticA5.radius^(n-2):ℂ)*M 1 (-(n:ℤ))+
    (x^n:ℂ)*((ArithmeticA5.radius^(3*n-2):ℂ)*M 1 n)+
  M 2 (-(n:ℤ))+(x^n:ℂ)*((ArithmeticA5.radius^(4*n):ℂ)*M 2 n)

theorem factor_eq_reduced (M : ℕ → ℤ → ℂ) (x : ℝ) (n : ℕ) (hn : 2≤n) (hn' : n≤6) :
    ArithmeticA5.factor M x n=(ArithmeticA5.radius^(reducedDegree n):ℂ)*reducedFactor M x n := by
  interval_cases n <;>
    norm_num [ArithmeticA5.factor,ArithmeticA5.triangular,reducedFactor,reducedDegree] <;>
    push_cast <;> ring

def fullFactorBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (X : Interval) (n : ℕ) : ComplexBox :=
  let R := Interval.rational E radiusQ
  let T := ArithmeticA5.triangular (n-1)
  (((((ComplexBox.smul E (R.pow E T) (M 0 (-(n:ℤ)))).add
    (ComplexBox.smul E (X.pow E n) (ComplexBox.smul E (R.pow E T) (M 0 n)))).add
    (ComplexBox.smul E (R.pow E (T+1-n)) (M 1 (-(n:ℤ))))).add
    (ComplexBox.smul E (X.pow E n) (ComplexBox.smul E (R.pow E (T+1+n)) (M 1 n)))).add
    (ComplexBox.smul E (R.pow E (T+3-2*n)) (M 2 (-(n:ℤ))))).add
    (ComplexBox.smul E (X.pow E n) (ComplexBox.smul E (R.pow E (T+3+2*n)) (M 2 n)))

def reducedFactorBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (X : Interval) (n : ℕ) : ComplexBox :=
  let R := Interval.rational E radiusQ
  (((((ComplexBox.smul E (R.pow E (2*n-3)) (M 0 (-(n:ℤ)))).add
    (ComplexBox.smul E (X.pow E n) (ComplexBox.smul E (R.pow E (2*n-3)) (M 0 n)))).add
    (ComplexBox.smul E (R.pow E (n-2)) (M 1 (-(n:ℤ))))).add
    (ComplexBox.smul E (X.pow E n) (ComplexBox.smul E (R.pow E (3*n-2)) (M 1 n)))).add
    (M 2 (-(n:ℤ)))).add
    (ComplexBox.smul E (X.pow E n) (ComplexBox.smul E (R.pow E (4*n)) (M 2 n)))

def factorBox (E : ℕ) (M : ℕ → ℤ → ComplexBox) (X : Interval) (n : ℕ) : ComplexBox :=
  if n=1 then fullFactorBox E M X n else
    ComplexBox.smul E ((Interval.rational E radiusQ).pow E (reducedDegree n)) (reducedFactorBox E M X n)

theorem radius_encl (E : ℕ) : (Interval.rational E radiusQ).Encl E ArithmeticA5.radius := by
  simpa [radiusQ,ArithmeticA5.radius,ArithmeticA3.radius] using Interval.rational_encl E radiusQ

theorem full_factor_box_encl {E : ℕ} {M : ℕ → ℤ → ComplexBox} {m : ℕ → ℤ → ℂ}
    {X : Interval} {x : ℝ} (hx : X.Encl E x) (n : ℕ)
    (hm : ∀ g : ℕ, g≤2 → (M g (-(n:ℤ))).Encl E (m g (-(n:ℤ))) ∧
      (M g n).Encl E (m g n)) :
    (fullFactorBox E M X n).Encl E (ArithmeticA5.factor m x n) := by
  have hR := radius_encl E
  have h := ComplexBox.add_encl (ComplexBox.add_encl (ComplexBox.add_encl
    (ComplexBox.add_encl (ComplexBox.add_encl
      (ComplexBox.smul_encl (Interval.pow_encl hR (ArithmeticA5.triangular (n-1))) (hm 0 (by omega)).1)
      (ComplexBox.smul_encl (Interval.pow_encl hx n)
        (ComplexBox.smul_encl (Interval.pow_encl hR (ArithmeticA5.triangular (n-1))) (hm 0 (by omega)).2)))
      (ComplexBox.smul_encl (Interval.pow_encl hR (ArithmeticA5.triangular (n-1)+1-n)) (hm 1 (by omega)).1))
      (ComplexBox.smul_encl (Interval.pow_encl hx n)
        (ComplexBox.smul_encl (Interval.pow_encl hR (ArithmeticA5.triangular (n-1)+1+n)) (hm 1 (by omega)).2)))
      (ComplexBox.smul_encl (Interval.pow_encl hR (ArithmeticA5.triangular (n-1)+3-2*n)) (hm 2 (by omega)).1))
      (ComplexBox.smul_encl (Interval.pow_encl hx n)
        (ComplexBox.smul_encl (Interval.pow_encl hR (ArithmeticA5.triangular (n-1)+3+2*n)) (hm 2 (by omega)).2))
  simpa [fullFactorBox,ArithmeticA5.factor] using h

theorem reduced_factor_box_encl {E : ℕ} {M : ℕ → ℤ → ComplexBox} {m : ℕ → ℤ → ℂ}
    {X : Interval} {x : ℝ} (hx : X.Encl E x) (n : ℕ)
    (hm : ∀ g : ℕ, g≤2 → (M g (-(n:ℤ))).Encl E (m g (-(n:ℤ))) ∧
      (M g n).Encl E (m g n)) :
    (reducedFactorBox E M X n).Encl E (reducedFactor m x n) := by
  have hR := radius_encl E
  have h := ComplexBox.add_encl (ComplexBox.add_encl (ComplexBox.add_encl
    (ComplexBox.add_encl (ComplexBox.add_encl
      (ComplexBox.smul_encl (Interval.pow_encl hR (2*n-3)) (hm 0 (by omega)).1)
      (ComplexBox.smul_encl (Interval.pow_encl hx n)
        (ComplexBox.smul_encl (Interval.pow_encl hR (2*n-3)) (hm 0 (by omega)).2)))
      (ComplexBox.smul_encl (Interval.pow_encl hR (n-2)) (hm 1 (by omega)).1))
      (ComplexBox.smul_encl (Interval.pow_encl hx n)
        (ComplexBox.smul_encl (Interval.pow_encl hR (3*n-2)) (hm 1 (by omega)).2)))
      (hm 2 (by omega)).1)
      (ComplexBox.smul_encl (Interval.pow_encl hx n)
        (ComplexBox.smul_encl (Interval.pow_encl hR (4*n)) (hm 2 (by omega)).2))
  simpa [reducedFactorBox,reducedFactor] using h

theorem factor_box_encl {E : ℕ} {M : ℕ → ℤ → ComplexBox} {m : ℕ → ℤ → ℂ}
    {X : Interval} {x : ℝ} (hx : X.Encl E x) (n : ℕ) (hn : 1≤n) (hn' : n≤6)
    (hm : ∀ g : ℕ, g≤2 → (M g (-(n:ℤ))).Encl E (m g (-(n:ℤ))) ∧
      (M g n).Encl E (m g n)) :
    (factorBox E M X n).Encl E (ArithmeticA5.factor m x n) := by
  by_cases h1 : n=1
  · simpa [factorBox,h1] using full_factor_box_encl hx n hm
  · have hn2 : 2≤n := by omega
    rw [factorBox,if_neg h1,factor_eq_reduced m x n hn2 hn']
    simpa only [Complex.ofReal_pow] using
      ComplexBox.smul_encl (Interval.pow_encl (radius_encl E) (reducedDegree n)) (reduced_factor_box_encl hx n hm)

theorem correctionDirection_eq : ArithmeticA5.correctionDirection=(⟨-1,-8/15⟩:ℂ) := by
  apply Complex.ext <;>
    norm_num [ArithmeticA5.correctionDirection,ArithmeticA4.leftRay,ArithmeticA4.rightRay,
      ArithmeticRows.chi,ArithmeticSectorSupport.dot_eq,pow_succ,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply]

def correctionBox (E : ℕ) : ComplexBox := ComplexBox.rational E (-1) (-8/15)

theorem correction_box_encl (E : ℕ) : (correctionBox E).Encl E ArithmeticA5.correctionDirection := by
  rw [correctionDirection_eq]
  simpa [correctionBox] using ComplexBox.rational_encl E (-1) (-8/15)

def tailBox (E : ℕ) : Interval := Interval.rational E tailQ

theorem tail_box_encl (E : ℕ) : (tailBox E).Encl E ArithmeticA5.tail := by
  simpa [tailBox,tailQ,radiusQ,ArithmeticA5.tail,ArithmeticA5.radius,ArithmeticA3.radius] using
    Interval.rational_encl E tailQ

end Erdos513.Certificates.ArithmeticA5Intervals
