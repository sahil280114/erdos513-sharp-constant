/- Shared deeper-circle semantics for Tables A9--A11.
Section 11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticA6
import Erdos513.CurvatureCorrectedVirtual
import Erdos513.CurvatureVirtualTail

namespace Erdos513.ArithmeticWindow
open ArithmeticRows ArithmeticSectorSupport
open scoped BigOperators

structure Window where
  radius : ℚ
  floor : ℚ
  phaseLower : ℚ
  phaseUpper : ℚ
  depth : ℕ
  sectorN : ℕ

def groupDepth (g : ℕ) : ℕ := if g≤1 then g else (g+2)/2
def corrected (g : ℕ) : Prop := 3≤g ∧ g%2=1
instance (g : ℕ) : Decidable (corrected g) := inferInstanceAs (Decidable (3≤g ∧ g%2=1))
def Window.groups (p : Window) : ℕ := 2*p.depth
def Window.length (p : Window) : ℕ := p.depth+5
def Window.negativeScale (p : Window) (g n : ℕ) : ℚ :=
  p.radius^(Theta.triangular (n-1)+Theta.triangular (groupDepth g))/
    p.radius^(groupDepth g*n)
def Window.positiveScale (p : Window) (g n : ℕ) : ℚ :=
  p.radius^(Theta.triangular (n-1)+Theta.triangular (groupDepth g)+groupDepth g*n)

open Window
noncomputable section
def cap : ℝ := ArithmeticA3.cap
def leftRay (p : Window) (n : ℕ) : ℂ := chi (p.phaseLower:ℝ)^(n*(n-1))
def rightRay (p : Window) (n : ℕ) : ℂ := chi (p.phaseUpper:ℝ)^(n*(n-1))
def innerRadius (p : Window) (n : ℕ) : ℝ :=
  ((p.floor:ℝ)/(p.radius:ℝ))^Theta.triangular (n-1)
def direction (p : Window) (n : ℕ) : ℂ :=
  star (leftRay p n+rightRay p n)/(1+dot (leftRay p n) (rightRay p n):ℝ)
def factor (p : Window) (M : ℕ → ℤ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  ∑ g∈Finset.range p.groups,
    ((p.negativeScale g n:ℂ)*M g (-(n:ℤ))+
      (x^n:ℂ)*((p.positiveScale g n:ℂ)*M g n))
def mean (p : Window) (M : ℕ → ℤ → ℂ) : ℂ :=
  ∑ g∈Finset.range p.groups,(p.radius^Theta.triangular (groupDepth g):ℂ)*M g 0
def correctionMass (p : Window) (σ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2≤n ∧ n≤p.depth then σ (2*n-1) else 0
def correctedFactor (p : Window) (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (x t : ℝ) (n : ℕ) : ℂ :=
  chi t^n*factor p M x n-(cap*correctionMass p σ n:ℂ)*direction p n
def adverse (p : Window) (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (x t : ℝ) (n : ℕ) : ℝ :=
  if n≤p.sectorN then support (innerRadius p n) (leftRay p n) (rightRay p n)
    (-star (correctedFactor p M σ x t n)) else ‖factor p M x n‖
def correctionTotal (p : Window) (σ : ℕ → ℝ) : ℝ :=
  ∑ g∈Finset.range p.groups,if corrected g then σ g else 0
def tail (p : Window) : ℝ :=
  2*(p.radius:ℝ)^Theta.triangular (p.length-p.depth)/(1-(p.radius:ℝ)^(p.length+1-p.depth))
def lower (p : Window) (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (x t : ℝ) : ℝ :=
  (mean p M+chi t*factor p M x 1).re+cap*correctionTotal p σ-
    (∑ i∈Finset.range (p.length-1),adverse p M σ x t (i+2))-tail p
def rowLower (p : Window) (rows : List Row) (x t : ℝ) : ℝ :=
  lower p (moment rows) (mass rows) x t
def Valid (p : Window) (rows : List Row) : Prop :=
  0<total rows ∧ ∀ r∈rows,r.group<p.groups

/-- Geometric facts that each rational window certificate must discharge. -/
structure Geometry (p : Window) : Prop where
  radius_pos : 0<(p.radius:ℝ)
  radius_lt_one : (p.radius:ℝ)<1
  floor_pos : 0<(p.floor:ℝ)
  floor_le_radius : (p.floor:ℝ)≤(p.radius:ℝ)
  phaseLower_nonneg : 0≤(p.phaseLower:ℝ)
  phaseUpper_le_one : (p.phaseUpper:ℝ)≤1
  depth_cases : p.depth=3 ∨ p.depth=4
  depth_le_sector : p.depth≤p.sectorN
  sector_le_length : p.sectorN≤p.length
  cross_pos : ∀ j : ℕ,1≤j → j≤Theta.triangular (p.sectorN-1) →
    0<cross ((chi (p.phaseLower:ℝ)^2)^j) ((chi (p.phaseUpper:ℝ)^2)^j)
  strong_depth : ∀ d : ℕ,2≤d → d≤p.depth →
    (p.radius:ℝ)^d≤(p.floor:ℝ)^(d-1)

theorem groupDepth_le {p : Window} {g : ℕ} (h : g<p.groups) : groupDepth g≤p.depth := by
  unfold groupDepth
  unfold groups at h
  split <;> omega

theorem corrected_depth {g : ℕ} (h : corrected g) : 2≤groupDepth g := by
  unfold corrected at h
  unfold groupDepth
  split <;> omega

theorem corrected_group_index {g : ℕ} (h : corrected g) : 2*groupDepth g-1=g := by
  unfold corrected at h
  unfold groupDepth
  split <;> omega

theorem triangular_mono {n m : ℕ} (h : n≤m) : Theta.triangular n≤Theta.triangular m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have := CurvatureProfiles.triangular_add_lower n d
  omega

theorem ray_power (a : ℝ) (n : ℕ) (hn : 1≤n) :
    (chi a^2)^Theta.triangular (n-1)=chi a^(n*(n-1)) := by
  rw [←pow_mul]
  congr 1
  have h := Theta.two_mul_triangular (n-1)
  rw [Nat.sub_add_cancel hn] at h
  nlinarith

theorem Geometry.ray_cross_pos {p : Window} (hp : Geometry p) (n : ℕ)
    (hn : 2≤n) (hs : n≤p.sectorN) : 0<cross (leftRay p n) (rightRay p n) := by
  have ht : 1≤Theta.triangular (n-1) :=
    (by omega : 1≤n-1).trans (Theta.le_triangular (n-1))
  have he := hp.cross_pos (Theta.triangular (n-1)) ht (triangular_mono (by omega))
  simpa only [ray_power _ n (by omega),leftRay,rightRay] using he

end
end Erdos513.ArithmeticWindow
