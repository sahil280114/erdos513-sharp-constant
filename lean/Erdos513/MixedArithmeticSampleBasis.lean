/- Shared affine sample coefficients for the Section 7 certificates.
Every stored coefficient is checked against the proved Taylor root table.
Prepared with AI assistance; mathematics: Howe--Huffman--Kohlmeyer--Kruer. -/
import Erdos513.MixedArithmeticSamples

namespace Erdos513.MixedArithmeticSampleBasis
open MixedArithmeticSamples Certificates.IntervalKernel
open scoped BigOperators

structure Basis where
  base : GI
  x : GI
  realPart : GI
  imagPart : GI
  deriving DecidableEq

def basis (r s : ZMod 256) : Basis where
  base := ⟨5*(root (-r)).re+15*(root 0).re+15*(root r).re+5*(root (2*r)).re,
    5*(root (-r)).im+15*(root 0).im+15*(root r).im+5*(root (2*r)).im⟩
  x := ⟨(root (-s)).re-(root s).re,(root (-s)).im-(root s).im⟩
  realPart := ⟨(root (3*r-s)).re-(root (-r+s)).re,(root (3*r-s)).im-(root (-r+s)).im⟩
  imagPart := ⟨-((root (3*r-s)).im+(root (-r+s)).im),(root (3*r-s)).re+(root (-r+s)).re⟩

def Basis.eval (b : Basis) (v : Fin 3 → ℤ) : GI :=
  ⟨b.base.re+v 0*b.x.re+v 1*b.realPart.re+v 2*b.imagPart.re,
    b.base.im+v 0*b.x.im+v 1*b.realPart.im+v 2*b.imagPart.im⟩

theorem sample_eq (v : Fin 3 → ℤ) (r s : ZMod 256) :
    sample v r s=(basis r s).eval v := by
  unfold sample Basis.eval
  congr 1 <;> norm_num [coefficients,indices,basis,GI.mul,Fin.sum_univ_succ] <;> ring

def row (j : ZMod 128) : List Basis :=
  List.ofFn (fun k : ZMod 64 => basis (firstIndex j) (secondIndex k))

theorem row_sum (v : Fin 3 → ℤ) (j : ZMod 128) :
    ((row j).map (fun b => modulusUpper (b.eval v))).sum=
      ∑ k : ZMod 64,sampleUpper v (firstIndex j) (secondIndex k) := by
  change ((List.ofFn (fun k : Fin 64 => basis (firstIndex j) (secondIndex k))).map
    (fun b => modulusUpper (b.eval v))).sum=∑ k : Fin 64,sampleUpper v (firstIndex j) (secondIndex k)
  rw [List.map_ofFn,List.sum_ofFn]
  simp only [sampleUpper,sample_eq,Function.comp_apply]

def fastSum (rows : ZMod 128 → List Basis) (v : Fin 3 → ℤ) : ℕ :=
  ∑ j : ZMod 128,((rows j).map (fun b => modulusUpper (b.eval v))).sum

theorem fastSum_eq (rows : ZMod 128 → List Basis) (hrows : ∀ j,rows j=row j)
    (v : Fin 3 → ℤ) : fastSum rows v=meshSum v := by
  simp only [fastSum,hrows,row_sum,meshSum]

end Erdos513.MixedArithmeticSampleBasis
