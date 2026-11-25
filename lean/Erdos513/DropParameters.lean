/- Parameters of the Section 10 equal-gap models read off an actual local
configuration, shared by every part of the drop exclusion.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 10.
Prepared with AI assistance. -/
import Erdos513.LocalKnots
import Erdos513.SurrogateDModels
import Erdos513.ThreeKnotProfiles

namespace Erdos513.DropParameters
open SurrogateDModels
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

/-- The order `o=d/gcd(d,E)` of the dropped gap `E=gap 2` modulo the repeated
gap `d=gap 0=gap 1`. -/
def order (K : LocalKnots f) : ℕ := K.gap 1/Nat.gcd (K.gap 1) (K.gap 2)

/-- The Table D model selected by that order. -/
def model (K : LocalKnots f) : Model :=
  if order K=2 then .order2 else if order K≤5 then .orders3to5 else .order6up

/-- Gauge-invariant phase of the third tied coefficient of the repeated residue
class: after the rotation making the first two tied coefficients 1 it is `ξ`. -/
def xi (K : LocalKnots f) : ℂ :=
  ThreeKnotProfiles.phase f (K.index 0)*ThreeKnotProfiles.phase f (K.index 2)/
    ThreeKnotProfiles.phase f (K.index 1)^2

/-- `ξ` or its complex conjugate equals `exp(iπt)` for this `t∈[0,1]`. -/
def t (K : LocalKnots f) : ℝ := Real.arccos (xi K).re/Real.pi

/-- `a=e^{-L/h}`, so `a^h=(r₀/r₁)^d`. -/
def a (K : LocalKnots f) : ℝ :=
  (K.radius 0/K.radius 1)^((K.gap 1:ℝ)/(height (model K):ℝ))
/-- `b=e^{-R/h}`, so `b^h=(r₁/r₂)^d`. -/
def b (K : LocalKnots f) : ℝ :=
  (K.radius 1/K.radius 2)^((K.gap 1:ℝ)/(height (model K):ℝ))

def point (K : LocalKnots f) : Fin 3 → ℝ := ![a K,b K,t K]

/-- Margin of an arbitrary complex raw row in a Table D model at real
parameters `p=(a,b,t)`. For Gaussian-integer rows this is `SurrogateDModels.margin`. -/
def complexMargin (m : Model) (raw : Fin 3 → Index → ℂ) (p : Fin 3 → ℝ) : ℝ :=
  SurrogateMonomialRows.numerator (columns m) (p 0) (p 1) raw-
    (85459/50000)*∑ k,SurrogateCoefficientMean.value (sampleNorm m)
      (SurrogateMonomialRows.coefficients (columns m) (p 0) (p 1) (p 2) raw k)

end
end Erdos513.DropParameters
