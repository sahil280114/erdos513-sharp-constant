/- The weighted right-tail bound `B_w` of equation `eq:weighted` (Section 9.1):
its closed form, and the bound itself for three local knots stated as the
named proposition `WeightedTailBound`. The corollaries (weighted boxes of
Section 9.3 and the small-ratio bootstrap) are proved from this proposition in
`PeakWeightedBootstrap.lean`; the proposition is proved separately from the
Gram estimates.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedEnergy
import Erdos513.PeakRadialPairing
import Erdos513.PeakTailDefs

namespace Erdos513.PeakWeighted
noncomputable section

/-- `L₂=Y¹²/(1-Y²)`: geometric majorant of the squared Euclidean tail from `j=6`. -/
def L2 (Y : ℝ) : ℝ := Y^12/(1-Y^2)
/-- `L₅=Y¹⁰/(1-Y²)`: geometric majorant of the squared Euclidean tail from `j=5`. -/
def L5 (Y : ℝ) : ℝ := Y^10/(1-Y^2)
/-- `J₀=(2/21)(2√(L₀L₂)+L₂)`, `L₀=S(Y,c)`: the off-diagonal Gram contribution. -/
def J0 (Y c : ℝ) : ℝ := 2/21*(2*Real.sqrt (PeakTailDefs.S Y c*L2 Y)+L2 Y)
/-- `B_w(Y,c)` of `eq:weighted`. -/
def Bw (Y c : ℝ) : ℝ :=
  Real.sqrt ((B0*G0-Y^2)*(PeakTailDefs.S Y c+J0 Y c/G0))+25*Y/280*Real.sqrt (L5 Y)+
    Real.sqrt (L2 Y)/40

/-- **The weighted tail bound of `eq:weighted`** for three local knots with
`D=gap 2`, `E=gap 1`, `g=gcd(D,E)`: if all normalized norms are at most
`C₁=171/100`, `D/g≥6`, `E/g≥7`, and `β≤Y<1` with `2Y²≤B₀G₀`, then the upper
tail of the middle-knot two-point test is at most `B_w(Y,cos(θ/2))`. -/
def WeightedTailBound : Prop :=
  ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ (K : LocalKnots f) (C : ℝ), C≤171/100 → K.Capped C →
    6≤K.gap 2/Nat.gcd (K.gap 2) (K.gap 1) → 7≤K.gap 1/Nat.gcd (K.gap 2) (K.gap 1) →
    ∀ (Y θ : ℝ), PeakRadial.β K≤Y → Y<1 → 2*Y^2≤B0*G0 →
      ‖PeakRadial.upperTail K θ‖≤Bw Y (Real.cos (θ/2))

end
end Erdos513.PeakWeighted
