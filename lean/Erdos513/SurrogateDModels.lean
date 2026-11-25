/- The exact three Table D models, before their connection to actual knots.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 10.
Prepared with AI assistance. -/
import Erdos513.SurrogateMonomialCorners
import Erdos513.ThreeKnotTransport
import Erdos513.Certificates.SurrogateRoots512

namespace Erdos513.SurrogateDModels
open SurrogateNorms SurrogateSamples SurrogateCoefficientMean SurrogateParameter
open SurrogateMonomialRows SurrogateMonomialCorners SurrogateIntegerQuadrature
open Certificates.IntervalKernel
open scoped BigOperators

inductive Model where
  | order2 | orders3to5 | order6up
  deriving DecidableEq, Repr

def height : Model → ℕ | .order2 => 2 | .orders3to5 => 5 | .order6up => 1
def ceiling : Model → ℕ | .order2 => 1 | .orders3to5 => 4 | .order6up => 1
def mask (i j : Fin 2) : Bool := decide (i≠j)

theorem kernel_mask : SurrogateIntegerSamples.kernel mask=completeKernel := by
  funext i j
  simp [SurrogateIntegerSamples.kernel,mask,completeKernel]

noncomputable def sampleNorm : Model → MagnitudeNorm (Fin 2)
  | .order2 => graphMagnitudeNorm admissible_completeKernel
      (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1/4)
  | .orders3to5 => graphMagnitudeNorm admissible_completeKernel
      (by norm_num : (0:ℝ)≤1/5) (by norm_num : (1/5:ℝ)≤1/4)
  | .order6up => extraMagnitudeNorm

def sampleBound : Model → (Fin 2 → GI) → ℤ
  | .order2 => SurrogateComputedSamples.rootBound
  | .orders3to5 => SurrogateComputedSamples.graphBound mask 1 5
  | .order6up => SurrogateComputedSamples.extraBound

theorem sample_bound (m : Model) (z : Fin 2 → GI) :
    (sampleNorm m).complex (fun i => (z i).toC)≤(sampleBound m z:ℝ) := by
  cases m
  · exact ((sampleNorm .order2).complex_le_euclidean _).trans
      (SurrogateComputedSamples.euclidean_le_rootBound z)
  · have h := SurrogateComputedSamples.graphBound_sound mask 1 5 z
      (by rw [kernel_mask]; exact admissible_completeKernel) (by norm_num)
    rw [kernel_mask] at h
    simpa only [sampleNorm,sampleBound,graphMagnitudeNorm,MagnitudeNorm.complex,
      complexSurrogate,Int.cast_one,Int.cast_ofNat] using h
  · exact SurrogateComputedSamples.extraBound_sound z

abbrev Index := Fin 2 × Fin 19
abbrev Raw := Fin 3 → Index → GI

def mode (m : Model) (v : Index) : ℤ :=
  (height m:ℤ)*((v.2.val:ℤ)-10)+(if v.1=0 then 0 else (ceiling m:ℤ)-(height m:ℤ))
def exponents (h : ℕ) (j : ℤ) : Fin 3 → ℕ × ℕ :=
  if j≤0 then ![(0,0),((-j).toNat,0),((-j).toNat,((h:ℤ)-j).toNat)]
  else if j≤h then ![(j.toNat,0),(0,0),(0,((h:ℤ)-j).toNat)]
  else ![(j.toNat,(j-(h:ℤ)).toNat),(0,(j-(h:ℤ)).toNat),(0,0)]

def columns (m : Model) (v : Index) : Column where
  pivot := ThreeKnotTransport.pivot (height m) (mode m v)
  powers := exponents (height m) (mode m v)
  known := decide ((v.1=0 ∧ (v.2.val=9 ∨ v.2.val=10 ∨ v.2.val=11)) ∨
    (v.1=1 ∧ v.2.val=12))
  phase := decide (v.1=0 ∧ v.2.val=11)

def rawPoints (raw : Raw) (k : Fin 3) (v : Index) : QPoint := point 30 (raw k v)
noncomputable def actualCoefficients (m : Model) (raw : Raw) (p : Fin 3 → ℝ)
    (k : Fin 3) : Coefficients (Fin 2) 19 :=
  coefficients (columns m) (p 0) (p 1) (p 2) (fun k v => pointValue (rawPoints raw k v)) k
noncomputable def actualNumerator (m : Model) (raw : Raw) (p : Fin 3 → ℝ) : ℝ :=
  SurrogateMonomialRows.numerator (columns m) (p 0) (p 1)
    (fun k v => pointValue (rawPoints raw k v))
noncomputable def margin (m : Model) (raw : Raw) (p : Fin 3 → ℝ) : ℝ :=
  coefficientMargin (sampleNorm m) (85459/50000) (actualNumerator m raw p)
    (actualCoefficients m raw p)

end Erdos513.SurrogateDModels
