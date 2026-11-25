/-
The explicit real symmetric forms in Section12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
This module gives mathematical formulas independently of the certificate graph.
New formalization prepared with AI assistance.
-/
import Erdos513.SpectralPolynomials

namespace Erdos513.SpectralFormulas

noncomputable section

@[ext] structure Raw where
  H : ℂ
  Hp : ℂ
  U : ℂ
  V : ℂ
  Up : ℂ
  Vp : ℂ
  Zraw : ℂ

@[ext] structure SymmetricForm where
  a : ℝ
  b : ℝ
  c : ℝ

def SymmetricForm.value (m : SymmetricForm) (x y : ℝ) : ℝ :=
  m.a*x^2+2*m.b*x*y+m.c*y^2

def SymmetricForm.add (m n : SymmetricForm) : SymmetricForm :=
  ⟨m.a+n.a,m.b+n.b,m.c+n.c⟩

def SymmetricForm.scale (m : SymmetricForm) (s : ℝ) : SymmetricForm :=
  ⟨m.a*s,m.b*s,m.c*s⟩

/-- The outer product of the row `(re z, -im z)`. -/
def rowOuter (z : ℂ) : SymmetricForm := ⟨z.re^2,z.re*(-z.im),(-z.im)^2⟩

def rowMatrix (X : ℝ) (u v : ℂ) : SymmetricForm :=
  ((rowOuter u).scale ((1+X)/2)).add ((rowOuter v).scale ((1-X)/2))

def energy (X : ℝ) (r : Raw) : ℝ :=
  Complex.normSq r.U*((1+X)/2)+Complex.normSq r.V*((1-X)/2)

def quadraticPairing (r : Raw) : ℂ := star r.H*r.Zraw*4

def centralForm (X : ℝ) (r : Raw) : SymmetricForm :=
  ⟨energy X r*(24/25)+(quadraticPairing r).re,
   -(quadraticPairing r).im,
   energy X r*(24/25)-(quadraticPairing r).re⟩

def valueForm (X : ℝ) (r : Raw) : SymmetricForm :=
  rowMatrix X (star r.H*r.U*2) ((star r.H*r.V*2)*Complex.I)

def derivativeForm (X : ℝ) (r : Raw) : SymmetricForm :=
  rowMatrix X ((star r.Hp*r.U+star r.H*r.Up)*2)
    (((star r.Hp*r.V+star r.H*r.Vp)*2)*Complex.I)

/-- The single-angle form, with the retained value and derivative weights. -/
def spectralForm (X kp cq : ℝ) (r : Raw) : SymmetricForm :=
  ((centralForm X r).add ((valueForm X r).scale kp)).add
    ((derivativeForm X r).scale cq)

def zeroForm (X : ℝ) (r : Raw) : SymmetricForm := spectralForm X ((14/5)*(5/8)) ((31/1000)*(1/4)) r
def interiorForm (X : ℝ) (r : Raw) : SymmetricForm := spectralForm X ((1/5)*(7/10)) ((17/500)*(3/4)) r

/-- The weighted form with `(4/3)I` subtracted. -/
def excessForm (X weight : ℝ) (zero interior : Raw) : SymmetricForm :=
  let m := ((zeroForm X zero).scale weight).add ((interiorForm X interior).scale (1-weight))
  ⟨m.a-4/3,m.b,m.c-4/3⟩

end
end Erdos513.SpectralFormulas
