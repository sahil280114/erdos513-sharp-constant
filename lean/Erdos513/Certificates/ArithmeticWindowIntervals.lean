/- Exact interval ingredients for the shared A9--A11 row checker.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticWindow
import Erdos513.Certificates.ArithmeticA6Checker

namespace Erdos513.Certificates.ArithmeticWindowIntervals
open EndpointInterval ArithmeticRows ArithmeticSectorSupport
open Erdos513.ArithmeticWindow Erdos513.ArithmeticWindow.Window

def sumBox (E : ℕ) : ℕ → (ℕ → ComplexBox) → ComplexBox
  | 0,_ => ComplexBox.ofInt E 0
  | n+1,f => (sumBox E n f).add (f n)

theorem sumBox_encl (E N : ℕ) (f : ℕ → ComplexBox) (z : ℕ → ℂ)
    (h : ∀ n,Nat.lt n N → (f n).Encl E (z n)) :
    (sumBox E N f).Encl E (∑ n∈Finset.range N,z n) := by
  induction N with
  | zero => simpa [sumBox] using ComplexBox.ofInt_encl E 0
  | succ N ih =>
    rw [sumBox,Finset.sum_range_succ]
    exact ComplexBox.add_encl (ih (fun n hn => h n (Nat.lt_succ_of_lt hn))) (h N (Nat.lt_succ_self N))

def leftQ (p : Window) (n : ℕ) : RationalComplex :=
  (RationalComplex.chi p.phaseLower).pow (n*(n-1))
def rightQ (p : Window) (n : ℕ) : RationalComplex :=
  (RationalComplex.chi p.phaseUpper).pow (n*(n-1))
def innerQ (p : Window) (n : ℕ) : ℚ := (p.floor/p.radius)^Theta.triangular (n-1)
def directionQ (p : Window) (n : ℕ) : RationalComplex :=
  let l := leftQ p n
  let r := rightQ p n
  let den := 1+RationalComplex.dot l r
  ⟨(l.re+r.re)/den,-(l.im+r.im)/den⟩
def directionBox (E : ℕ) (p : Window) (n : ℕ) : ComplexBox :=
  ComplexBox.rational E (directionQ p n).re (directionQ p n).im

@[simp] theorem leftQ_val (p : Window) (n : ℕ) : (leftQ p n).val=leftRay p n := by
  simp [leftQ,leftRay]
@[simp] theorem rightQ_val (p : Window) (n : ℕ) : (rightQ p n).val=rightRay p n := by
  simp [rightQ,rightRay]
@[simp] theorem innerQ_cast (p : Window) (n : ℕ) : (innerQ p n:ℝ)=innerRadius p n := by
  simp [innerQ,innerRadius]

theorem directionQ_val (p : Window) (n : ℕ) : (directionQ p n).val=direction p n := by
  rw [direction,←leftQ_val,←rightQ_val,←RationalComplex.dot_cast]
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    simp [directionQ,RationalComplex.val,RationalComplex.dot,Complex.star_def]
  · rw [Complex.div_ofReal_im]
    simp [directionQ,RationalComplex.val,RationalComplex.dot,add_comm]

theorem direction_box_encl (E : ℕ) (p : Window) (n : ℕ) :
    (directionBox E p n).Encl E (direction p n) := by
  rw [←directionQ_val]
  exact ComplexBox.rational_encl E _ _

theorem support_convex (p : Window) (hp : Geometry p) (n : ℕ)
    (hn : 2≤n) (hs : n≤p.sectorN) :
    ConvexOn ℝ Set.univ (support (innerRadius p n) (leftRay p n) (rightRay p n)) := by
  have hratio : (p.floor:ℝ)/(p.radius:ℝ)∈Set.Icc 0 1 :=
    ⟨div_nonneg hp.floor_pos.le hp.radius_pos.le,(div_le_one hp.radius_pos).mpr hp.floor_le_radius⟩
  exact convexOn_support
    ⟨pow_nonneg hratio.1 _,pow_le_one₀ hratio.1 hratio.2⟩
    (by simp [leftRay,norm_pow]) (by simp [rightRay,norm_pow]) (hp.ray_cross_pos n hn hs)

def correctionMassQ (p : Window) (σ : ℕ → ℚ) (n : ℕ) : ℚ :=
  if 2≤n ∧ n≤p.depth then σ (2*n-1) else 0
def correctionTotalQ (p : Window) (σ : ℕ → ℚ) : ℚ :=
  ∑ g∈Finset.range p.groups,if corrected g then σ g else 0
def tailQ (p : Window) : ℚ :=
  2*p.radius^Theta.triangular (p.length-p.depth)/(1-p.radius^(p.length+1-p.depth))
def capQ : ℚ := 85459/50000

@[simp] theorem correctionMassQ_cast (p : Window) (σ : ℕ → ℚ) (n : ℕ) :
    (correctionMassQ p σ n:ℝ)=correctionMass p (fun g => (σ g:ℝ)) n := by
  simp only [correctionMassQ,correctionMass]
  split <;> simp
@[simp] theorem correctionTotalQ_cast (p : Window) (σ : ℕ → ℚ) :
    (correctionTotalQ p σ:ℝ)=correctionTotal p (fun g => (σ g:ℝ)) := by
  simp only [correctionTotalQ,correctionTotal,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro g hg
  split <;> simp
@[simp] theorem tailQ_cast (p : Window) : (tailQ p:ℝ)=tail p := by simp [tailQ,tail]
@[simp] theorem capQ_cast : (capQ:ℝ)=cap := by norm_num [capQ,cap,ArithmeticA3.cap]

def negativeBox (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (n : ℕ) : ComplexBox :=
  sumBox E p.groups (fun g => ComplexBox.smul E
    (Interval.rational E (p.negativeScale g n)) (M g (-(n:ℤ))))
def positiveBox (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (n : ℕ) : ComplexBox :=
  sumBox E p.groups (fun g => ComplexBox.smul E
    (Interval.rational E (p.positiveScale g n)) (M g n))
def factorBox (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (X : Interval) (n : ℕ) : ComplexBox :=
  (negativeBox E p M n).add (ComplexBox.smul E (X.pow E n) (positiveBox E p M n))
def meanBox (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) : ComplexBox :=
  sumBox E p.groups (fun g => ComplexBox.smul E
    (Interval.rational E (p.radius^Theta.triangular (groupDepth g))) (M g 0))

theorem factor_box_encl (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (X : Interval) (x : ℝ) (hx : X.Encl E x) (n : ℕ)
    (hm : ∀ g,g<p.groups → (M g (-(n:ℤ))).Encl E (m g (-(n:ℤ))) ∧ (M g n).Encl E (m g n)) :
    (factorBox E p M X n).Encl E (factor p m x n) := by
  have hn : (negativeBox E p M n).Encl E
      (∑ g∈Finset.range p.groups,(p.negativeScale g n:ℂ)*m g (-(n:ℤ))) := by
    apply sumBox_encl
    intro g hg
    simpa using ComplexBox.smul_encl (Interval.rational_encl E (p.negativeScale g n)) (hm g hg).1
  have hp : (positiveBox E p M n).Encl E
      (∑ g∈Finset.range p.groups,(p.positiveScale g n:ℂ)*m g n) := by
    apply sumBox_encl
    intro g hg
    simpa using ComplexBox.smul_encl (Interval.rational_encl E (p.positiveScale g n)) (hm g hg).2
  have h := ComplexBox.add_encl hn (ComplexBox.smul_encl (Interval.pow_encl hx n) hp)
  simpa only [factorBox,factor,Finset.sum_add_distrib,Finset.mul_sum,Complex.ofReal_pow] using h

theorem mean_box_encl (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (hm : ∀ g,g<p.groups → (M g 0).Encl E (m g 0)) :
    (meanBox E p M).Encl E (mean p m) := by
  apply sumBox_encl
  intro g hg
  simpa using ComplexBox.smul_encl
    (Interval.rational_encl E (p.radius^Theta.triangular (groupDepth g))) (hm g hg)

end Erdos513.Certificates.ArithmeticWindowIntervals
