/- Exact nine-group adjacent-pair semantics for Table K.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPairCaps
import Erdos513.Certificates.ArithmeticWindowParameters

namespace Erdos513.ArithmeticPair
open ArithmeticRows CurvatureProfiles CurvatureProductSectors ArithmeticSectorSupport
open scoped BigOperators
noncomputable section

def window : ArithmeticWindow.Window := Certificates.ArithmeticWindowParameters.a11 (77/250)
def radius : ℚ := 77/250
def floor : ℚ := 57/250
def cap : ℝ := ArithmeticWindow.cap

theorem geometry : ArithmeticWindow.Geometry window :=
  Certificates.ArithmeticWindowParameters.a11_geometry _ (by norm_num) (by norm_num)

def leftGroup (g : ℕ) : Prop := 1≤g ∧ g≤4
def rightGroup (g : ℕ) : Prop := 5≤g ∧ g≤8
instance (g : ℕ) : Decidable (leftGroup g) := inferInstanceAs (Decidable (1≤g ∧ g≤4))
instance (g : ℕ) : Decidable (rightGroup g) := inferInstanceAs (Decidable (5≤g ∧ g≤8))
def depth (g : ℕ) : ℕ := if g≤4 then min (g-1) 2 else min (g-5) 2

def alpha (w : Curvatures) (k : ℤ) (n : ℕ) : ℂ :=
  scale (radius:ℝ) (Theta.triangular (n-1)) (negativeProduct w (k-1) (n-1))
def beta (w : Curvatures) (k : ℤ) (n : ℕ) : ℂ :=
  scale (radius:ℝ) (Theta.triangular (n-1)) (positiveProduct w (k+1) (n-1))

def base (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) : ℂ :=
  M 0 0+M 0 1+
    (∑ g∈Finset.range 9,if leftGroup g then (radius^Theta.triangular (depth g):ℂ)*M g 0
      else if rightGroup g then (radius^Theta.triangular (depth g):ℂ)*M g 1 else 0)+
    (cap*(σ 4+σ 8):ℝ)
def xCoefficient (M : ℕ → ℤ → ℂ) : ℂ :=
  ∑ g∈Finset.range 9,if leftGroup g then (radius^(Theta.triangular (depth g)+depth g):ℂ)*M g 1 else 0
def yCoefficient (M : ℕ → ℤ → ℂ) : ℂ :=
  ∑ g∈Finset.range 9,if rightGroup g then (radius^(Theta.triangular (depth g)+depth g):ℂ)*M g 0 else 0

def mode (s : Bool) (n : ℕ) : ℤ := if s then (n:ℤ)+1 else -(n:ℤ)
def sameGroup (s : Bool) (g : ℕ) : Prop := if s then rightGroup g else leftGroup g
instance (s : Bool) (g : ℕ) : Decidable (sameGroup s g) := by unfold sameGroup; infer_instance

def near (M : ℕ → ℤ → ℂ) (s : Bool) (n : ℕ) : ℂ :=
  ∑ g∈Finset.range 9,if sameGroup s g then
    (radius^(Theta.triangular (depth g)+Theta.triangular (n-1))/radius^(depth g*n):ℂ)*M g (mode s n) else 0
def middle (M : ℕ → ℤ → ℂ) (s : Bool) (n : ℕ) : ℂ :=
  (radius^Theta.triangular (n-1):ℂ)*M 0 (mode s n)
def far (M : ℕ → ℤ → ℂ) (s : Bool) (n : ℕ) : ℂ :=
  ∑ g∈Finset.range 9,if sameGroup (!s) g then
    (radius^(Theta.triangular (depth g)+Theta.triangular (n-1)+depth g*(n+1)):ℂ)*M g (mode s n) else 0

def factor (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (s : Bool) (x y t : ℝ) (n : ℕ) : ℂ :=
  chi t^(2*n)*(near M s n+(x:ℂ)^n*(middle M s n+(y:ℂ)^(n+1)*far M s n))-
    if n=2 then (cap*σ (if s then 8 else 4):ℂ)*ArithmeticWindow.direction window 2 else 0

def adverse (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (s : Bool) (x y t : ℝ) (n : ℕ) : ℝ :=
  if n≤6 then support (ArithmeticWindow.innerRadius window n)
    (ArithmeticWindow.leftRay window n) (ArithmeticWindow.rightRay window n)
    (-star (factor M σ s x y t n)) else ‖factor M σ s x y t n‖
def tail : ℝ := 2*(radius:ℝ)^15/(1-(radius:ℝ)^6)
def lower (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (x t y s : ℝ) : ℝ :=
  (base M σ+(x:ℂ)*xCoefficient M+(y:ℂ)*yCoefficient M+
    factor M σ false x y t 1+factor M σ true y x s 1).re-
    (∑ i∈Finset.range 6,(adverse M σ false x y t (i+2)+adverse M σ true y x s (i+2)))-tail
def rowLower (rows : List Row) (x t y s : ℝ) : ℝ := lower (moment rows) (mass rows) x t y s

def Valid (rows : List Row) : Prop := 0<total rows ∧ ∀ r∈rows,r.group<9

end
end Erdos513.ArithmeticPair
