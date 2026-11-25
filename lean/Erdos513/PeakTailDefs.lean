/- The closed-form tail sum and the two-point tail bound of Section 9.1,
shared by the ordinary and the weighted radial estimates.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Prepared with AI assistance. -/
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Erdos513.PeakTailDefs
noncomputable section

/-- `S(Y,c)=Σ_{j≥1} Y^{2j} cos²((j+1/2)θ)` in closed form, with `c=cos(θ/2)`
and `h=2c²-1=cos θ`. -/
def S (Y c : ℝ) : ℝ :=
  Y^2/(2*(1-Y^2))+
    Y^2*(4*(2*c^2-1)^3-3*(2*c^2-1)-Y^2*(2*c^2-1))/
      (2*(1-2*Y^2*(2*(2*c^2-1)^2-1)+Y^4))

/-- `B(U,c;T)=sqrt((T-U²) S(U,c))`. -/
def B (U c T : ℝ) : ℝ := Real.sqrt ((T-U^2)*S U c)

end
end Erdos513.PeakTailDefs
