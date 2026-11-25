/- Kernel-checkable derivative allowances for Table K.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.Certificates.ArithmeticKCoefficients
import Erdos513.Certificates.RationalBoxCover
import Erdos513.ArithmeticPairTensor

namespace Erdos513.Certificates.ArithmeticKBounds
open EndpointInterval ArithmeticKCoefficients ArithmeticPairCoefficients
open ArithmeticPairInterpolationCore ArithmeticPairTensor RationalBoxCover
open scoped BigOperators

def lower (b : Box 4) : Fin 4 → ℝ := fun i => (b.lower i:ℝ)
def upper (b : Box 4) : Fin 4 → ℝ := fun i => (b.upper i:ℝ)
def geometryCheck (b : Box 4) : Bool := decide
  ((∀ i,b.lower i<b.upper i) ∧ 0≤b.lower 0 ∧ 0≤b.lower 2 ∧
    633/1000≤b.lower 1 ∧ b.upper 1≤87/125 ∧ 633/1000≤b.lower 3 ∧ b.upper 3≤87/125)

theorem geometry_check_sound (b : Box 4) (h : geometryCheck b=true) :
    Geometry (lower b) (upper b) ∧ ∀ i,lower b i<upper b i := by
  simp only [geometryCheck,decide_eq_true_eq] at h
  obtain ⟨ho,hx,hy,htl,hth,hsl,hsh⟩ := h
  have ho' (i) : lower b i<upper b i := by dsimp [lower,upper]; exact_mod_cast ho i
  refine ⟨⟨fun i => (ho' i).le,?_,?_,?_,?_,?_,?_⟩,ho'⟩
  · dsimp [lower]; exact_mod_cast hx
  · dsimp [lower]; exact_mod_cast hy
  · have hh := (Rat.cast_le (K:=ℝ)).mpr htl
    norm_num at hh
    exact hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr hth
    norm_num at hh
    exact hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr hsl
    norm_num at hh
    exact hh
  · have hh := (Rat.cast_le (K:=ℝ)).mpr hsh
    norm_num at hh
    exact hh

structure Roots where
  middle : Bool → ℕ → ℤ
  far : Bool → ℕ → ℤ
  whole : Bool → ℕ → ℤ

def rootQ (E : ℕ) (q : ℤ) : ℚ := (q:ℚ)/(scale E:ℚ)
def Roots.bounds (E : ℕ) (r : Roots) : Bounds where
  middle := fun s n => (rootQ E (r.middle s n):ℝ)
  far := fun s n => (rootQ E (r.far s n):ℝ)
  whole := fun s n => (rootQ E (r.whole s n):ℝ)
def middleBox (E : ℕ) (z : Boxes) (s : Bool) (n : ℕ) (y : ℚ) : ComplexBox :=
  (z.B s n).add (scaled E (y^(n+1)) (z.D s n))
def normCheck (E : ℕ) (z : ComplexBox) (q : ℤ) : Bool := (z.normSq E).sqrtCheck E q
def checkTerm (E : ℕ) (z : Boxes) (r : Roots) (b : Box 4) (s : Bool) (n : ℕ) : Bool :=
  let x : Fin 4 := if s then 2 else 0
  let y : Fin 4 := if s then 0 else 2
  normCheck E (z.D s n) (r.far s n) &&
  normCheck E (middleBox E z s n (b.lower y)) (r.middle s n) &&
  normCheck E (middleBox E z s n (b.upper y)) (r.middle s n) &&
  normCheck E (polynomialBox E z s n (b.lower x) (b.lower y)) (r.whole s n) &&
  normCheck E (polynomialBox E z s n (b.lower x) (b.upper y)) (r.whole s n) &&
  normCheck E (polynomialBox E z s n (b.upper x) (b.lower y)) (r.whole s n) &&
  normCheck E (polynomialBox E z s n (b.upper x) (b.upper y)) (r.whole s n)
def check (E : ℕ) (z : Boxes) (r : Roots) (b : Box 4) : Bool :=
  decide (∀ s : Bool,∀ i : Fin 7,checkTerm E z r b s (i.val+1)=true)

theorem normCheck_sound {E : ℕ} {z : ComplexBox} {u : ℂ} {q : ℤ}
    (hz : z.Encl E u) (hc : normCheck E z q=true) : ‖u‖≤(rootQ E q:ℝ) := by
  simpa [rootQ,Interval.sqrtEnclosure] using (ComplexBox.norm_encl_of_check hz hc).2

theorem middleBox_encl (E : ℕ) (z : Boxes) (c : Coefficients) (hz : z.Encl E c)
    (s : Bool) (n : ℕ) (hn : 1≤n) (hn7 : n≤7) (y : ℚ) :
    (middleBox E z s n y).Encl E (c.B s n+(y:ℂ)^(n+1)*c.D s n) := by
  have h := hz.2.2.2 s n hn hn7
  simpa [middleBox] using ComplexBox.add_encl h.2.1 (scaled_encl (y^(n+1)) h.2.2.1)

theorem check_sound (E : ℕ) (z : Boxes) (c : Coefficients) (hz : z.Encl E c)
    (r : Roots) (b : Box 4) (hg : Geometry (lower b) (upper b))
    (hc : check E z r b=true) : (r.bounds E).Valid c (lower b) (upper b) := by
  simp only [check,decide_eq_true_eq] at hc
  intro s n hn hn7 v hv
  let i : Fin 7 := ⟨n-1,by omega⟩
  have hi : i.val+1=n := by dsimp [i]; omega
  have hh := hc s i
  rw [hi] at hh
  dsimp only [checkTerm] at hh
  simp only [Bool.and_eq_true,and_assoc] at hh
  obtain ⟨hD,hB0,hB1,hA00,hA01,hA10,hA11⟩ := hh
  let xi : Fin 4 := if s then 2 else 0
  let yi : Fin 4 := if s then 0 else 2
  have hx0 : 0≤lower b xi := by cases s <;> simp only [xi,ite_false,ite_true,Bool.false_eq_true]; exact hg.x_nonneg; exact hg.y_nonneg
  have hy0 : 0≤lower b yi := by cases s <;> simp only [yi,ite_false,ite_true,Bool.false_eq_true]; exact hg.y_nonneg; exact hg.x_nonneg
  have heX : (if s then v 2 else v 0)=v xi := by cases s <;> rfl
  have heY : (if s then v 0 else v 2)=v yi := by cases s <;> rfl
  have heYc : (if s then (v 0:ℂ) else (v 2:ℂ))=(v yi:ℂ) := by cases s <;> rfl
  change ‖c.B s n+((if s then v 0 else v 2):ℂ)^(n+1)*c.D s n‖≤(rootQ E (r.middle s n):ℝ) ∧
    ‖c.D s n‖≤(rootQ E (r.far s n):ℝ) ∧
    ‖polynomial (c.A s n) (c.B s n) (c.D s n) n (if s then v 2 else v 0)
      (if s then v 0 else v 2)‖≤(rootQ E (r.whole s n):ℝ)
  rw [heX,heY,heYc]
  refine ⟨?_,normCheck_sound (hz.2.2.2 s n hn hn7).2.2.1 hD,?_⟩
  · apply norm_power_affine_le (c.B s n) (c.D s n) (n+1) hy0 (hv yi)
    · simpa [lower] using normCheck_sound (middleBox_encl E z c hz s n hn hn7 (b.lower yi)) hB0
    · simpa [upper] using normCheck_sound (middleBox_encl E z c hz s n hn hn7 (b.upper yi)) hB1
  · apply norm_two_power_affine_le (c.A s n) (c.B s n) (c.D s n) n hx0 hy0 (hv xi) (hv yi)
    · exact normCheck_sound (polynomialBox_encl E z c hz s n hn hn7 (b.lower xi) (b.lower yi)) hA00
    · exact normCheck_sound (polynomialBox_encl E z c hz s n hn hn7 (b.lower xi) (b.upper yi)) hA01
    · exact normCheck_sound (polynomialBox_encl E z c hz s n hn hn7 (b.upper xi) (b.lower yi)) hA10
    · exact normCheck_sound (polynomialBox_encl E z c hz s n hn hn7 (b.upper xi) (b.upper yi)) hA11

def xErrorQ (E : ℕ) (r : Roots) (side : Bool) (n : ℕ) (b : Box 4) : ℚ :=
  let j : Fin 4 := if side then 2 else 0
  (b.upper j-b.lower j)^2*((n:ℚ)*(n-1:ℕ)*(b.upper j)^(n-2))*rootQ E (r.middle side n)/8
def yErrorQ (E : ℕ) (r : Roots) (side : Bool) (n : ℕ) (b : Box 4) : ℚ :=
  let j : Fin 4 := if side then 0 else 2
  let k : Fin 4 := if side then 2 else 0
  (b.upper j-b.lower j)^2*((n:ℚ)*(n+1:ℕ)*(b.upper k)^n*(b.upper j)^(n-1))*rootQ E (r.far side n)/8
def tErrorQ (E : ℕ) (r : Roots) (side : Bool) (n : ℕ) (b : Box 4) : ℚ :=
  let j : Fin 4 := if side then 3 else 1
  (b.upper j-b.lower j)^2*((n:ℚ)^2*(4/(1+(b.lower j)^2))^2+3*n)*rootQ E (r.whole side n)/8
def termErrorQ (E : ℕ) (r : Roots) (side : Bool) (n : ℕ) (b : Box 4) : Fin 4 → ℚ :=
  if side then ![yErrorQ E r side n b,0,xErrorQ E r side n b,tErrorQ E r side n b]
  else ![xErrorQ E r side n b,tErrorQ E r side n b,yErrorQ E r side n b,0]
def errorQ (E : ℕ) (r : Roots) (b : Box 4) : ℚ :=
  ∑ j : Fin 4,∑ i : Fin 7,(termErrorQ E r false (i.val+1) b j+termErrorQ E r true (i.val+1) b j)

theorem termErrorQ_cast (E : ℕ) (r : Roots) (s : Bool) (n : ℕ) (b : Box 4) (j : Fin 4) :
    (termErrorQ E r s n b j:ℝ)=termError (r.bounds E) s n (lower b) (upper b) j := by
  cases s <;> fin_cases j <;>
    simp [termErrorQ,termError,xErrorQ,yErrorQ,tErrorQ,xError,yError,tError,Roots.bounds,lower,upper]

theorem errorQ_cast (E : ℕ) (r : Roots) (b : Box 4) :
    (errorQ E r b:ℝ)=∑ j,totalError (r.bounds E) (lower b) (upper b) j := by
  simp only [errorQ,totalError,Rat.cast_sum,Rat.cast_add,termErrorQ_cast]

end Erdos513.Certificates.ArithmeticKBounds
