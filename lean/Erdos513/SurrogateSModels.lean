/- The eight integer-exponent Table S models (Section 9.3), before their
connection to actual knots: six three-component models (classes `F,H,G`) and
the two coincident models of order two and three (classes `F,J`). The mode
index is the 19-mode index of Table D, `n = v.2.val - 9`; raw rows are Gaussian
integers at scale `2^30`; the cap is `C₁ = 171/100`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8 and 9. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.SurrogateDModels

namespace Erdos513.SurrogateSModels
open SurrogateNorms SurrogateSamples SurrogateCoefficientMean SurrogateParameter
open SurrogateMonomialRows SurrogateMonomialCorners SurrogateIntegerQuadrature
open Certificates.IntervalKernel
open scoped BigOperators

/-! ### Three residue classes `F,H,G` (`d+D ≠ E`) -/

namespace Three

inductive Model where
  | euclidean | apMiddleF | apMiddleH | allPairs | twoEdgesF | twoEdgesG
  deriving DecidableEq, Repr

/-- The model denominator `h`. -/
def height : Model → ℕ
  | .euclidean => 9 | .apMiddleF => 1 | .apMiddleH => 1 | .allPairs => 1
  | .twoEdgesF => 1 | .twoEdgesG => 3
/-- The left ceiling `r`: the model needs `d/E ≤ r/h`. -/
def ceilingH : Model → ℕ
  | .euclidean => 8 | .apMiddleF => 1 | .apMiddleH => 1 | .allPairs => 1
  | .twoEdgesF => 1 | .twoEdgesG => 2
/-- The right ceiling `s₁`: the model needs `D/E ≤ s₁/h`. -/
def ceilingG : Model → ℕ
  | .euclidean => 8 | .apMiddleF => 1 | .apMiddleH => 1 | .allPairs => 1
  | .twoEdgesF => 1 | .twoEdgesG => 3

/-- The residue class carried by each coordinate of `Fin 3`: `0` is `F` (the
class of `n₁,n₂`), `1` is `H` (the class of `n₀`), `2` is `G` (the class of
`n₃`). The distinguished class of the AP and star norms sits at coordinate 0. -/
def cls : Model → Fin 3 → Fin 3
  | .euclidean => ![0,1,2]
  | .apMiddleF => ![0,1,2]
  | .apMiddleH => ![1,0,2]
  | .allPairs => ![0,1,2]
  | .twoEdgesF => ![0,1,2]
  | .twoEdgesG => ![2,1,0]

/-- Scaled frequency offset of a residue class: `0`, `-r`, `h+s₁`. -/
def offset (m : Model) (c : Fin 3) : ℤ :=
  if c=0 then 0 else if c=1 then -(ceilingH m:ℤ) else (height m:ℤ)+(ceilingG m:ℤ)

def mask (i j : Fin 3) : Bool := decide (i≠j)
def starMask (i j : Fin 3) : Bool := decide (i≠j ∧ (i=0 ∨ j=0))

theorem kernel_mask : SurrogateIntegerSamples.kernel mask=completeKernel := by
  funext i j
  simp [SurrogateIntegerSamples.kernel,mask,completeKernel]

theorem kernel_starMask : SurrogateIntegerSamples.kernel starMask=starKernel := by
  funext i j
  simp [SurrogateIntegerSamples.kernel,starMask,starKernel]

noncomputable def sampleNorm : Model → MagnitudeNorm (Fin 3)
  | .euclidean => graphMagnitudeNorm admissible_completeKernel
      (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1/4)
  | .apMiddleF => apMagnitudeNorm
  | .apMiddleH => apMagnitudeNorm
  | .allPairs => graphMagnitudeNorm admissible_completeKernel
      (by norm_num : (0:ℝ)≤21/125) (by norm_num : (21/125:ℝ)≤1/4)
  | .twoEdgesF => graphMagnitudeNorm admissible_starKernel
      (by norm_num : (0:ℝ)≤1/5) (by norm_num : (1/5:ℝ)≤1/4)
  | .twoEdgesG => graphMagnitudeNorm admissible_starKernel
      (by norm_num : (0:ℝ)≤1/5) (by norm_num : (1/5:ℝ)≤1/4)

def sampleBound : Model → (Fin 3 → GI) → ℤ
  | .euclidean => SurrogateComputedSamples.rootBound
  | .apMiddleF => SurrogateComputedSamples.apBound
  | .apMiddleH => SurrogateComputedSamples.apBound
  | .allPairs => SurrogateComputedSamples.graphBound mask 21 125
  | .twoEdgesF => SurrogateComputedSamples.graphBound starMask 1 5
  | .twoEdgesG => SurrogateComputedSamples.graphBound starMask 1 5

theorem sample_bound (m : Model) (z : Fin 3 → GI) :
    (sampleNorm m).complex (fun i => (z i).toC)≤(sampleBound m z:ℝ) := by
  cases m
  · exact ((sampleNorm .euclidean).complex_le_euclidean _).trans
      (SurrogateComputedSamples.euclidean_le_rootBound z)
  · exact SurrogateComputedSamples.apBound_sound z
  · exact SurrogateComputedSamples.apBound_sound z
  · have h := SurrogateComputedSamples.graphBound_sound mask 21 125 z
      (by rw [kernel_mask]; exact admissible_completeKernel) (by norm_num)
    rw [kernel_mask] at h
    simpa only [sampleNorm,sampleBound,graphMagnitudeNorm,MagnitudeNorm.complex,
      complexSurrogate,Int.cast_ofNat] using h
  · have h := SurrogateComputedSamples.graphBound_sound starMask 1 5 z
      (by rw [kernel_starMask]; exact admissible_starKernel) (by norm_num)
    rw [kernel_starMask] at h
    simpa only [sampleNorm,sampleBound,graphMagnitudeNorm,MagnitudeNorm.complex,
      complexSurrogate,Int.cast_one,Int.cast_ofNat] using h
  · have h := SurrogateComputedSamples.graphBound_sound starMask 1 5 z
      (by rw [kernel_starMask]; exact admissible_starKernel) (by norm_num)
    rw [kernel_starMask] at h
    simpa only [sampleNorm,sampleBound,graphMagnitudeNorm,MagnitudeNorm.complex,
      complexSurrogate,Int.cast_one,Int.cast_ofNat] using h

abbrev Index := Fin 3 × Fin 19
abbrev Raw := Fin 3 → Index → GI

/-- Scaled frequency `m = hn + offset`, `n = v.2.val - 9`. -/
def mode (m : Model) (v : Index) : ℤ :=
  (height m:ℤ)*((v.2.val:ℤ)-9)+offset m (cls m v.1)

/-- Anchors `F₀,F₁,H₀,G₀`; no column carries a phase. -/
def columns (m : Model) (v : Index) : Column where
  pivot := ThreeKnotTransport.pivot (height m) (mode m v)
  powers := SurrogateDModels.exponents (height m) (mode m v)
  known := decide ((cls m v.1=0 ∧ (v.2.val=9 ∨ v.2.val=10)) ∨ (cls m v.1≠0 ∧ v.2.val=9))
  phase := false

def rawPoints (raw : Raw) (k : Fin 3) (v : Index) : QPoint := point 30 (raw k v)
noncomputable def actualCoefficients (m : Model) (raw : Raw) (p : Fin 3 → ℝ)
    (k : Fin 3) : Coefficients (Fin 3) 19 :=
  coefficients (columns m) (p 0) (p 1) (p 2) (fun k v => pointValue (rawPoints raw k v)) k
noncomputable def actualNumerator (m : Model) (raw : Raw) (p : Fin 3 → ℝ) : ℝ :=
  SurrogateMonomialRows.numerator (columns m) (p 0) (p 1)
    (fun k v => pointValue (rawPoints raw k v))
/-- Margin of a Gaussian-integer raw row at parameters `p=(a,b,·)`; the third
coordinate of `p` is not used by these models. -/
noncomputable def margin (m : Model) (raw : Raw) (p : Fin 3 → ℝ) : ℝ :=
  coefficientMargin (sampleNorm m) (171/100) (actualNumerator m raw p)
    (actualCoefficients m raw p)

/-- Margin of an arbitrary complex raw row. For Gaussian-integer rows this is
`margin`. -/
noncomputable def complexMargin (m : Model) (raw : Fin 3 → Index → ℂ) (p : Fin 3 → ℝ) : ℝ :=
  SurrogateMonomialRows.numerator (columns m) (p 0) (p 1) raw-
    (171/100)*∑ k,value (sampleNorm m)
      (coefficients (columns m) (p 0) (p 1) (p 2) raw k)

theorem margin_eq_complexMargin (m : Model) (raw : Raw) (p : Fin 3 → ℝ) :
    margin m raw p=complexMargin m (fun k v => pointValue (rawPoints raw k v)) p := rfl

/-- The three-component models have no phase column: the third parameter is
irrelevant. -/
theorem complexMargin_congr (m : Model) (raw : Fin 3 → Index → ℂ) {p q : Fin 3 → ℝ}
    (h0 : p 0=q 0) (h1 : p 1=q 1) : complexMargin m raw p=complexMargin m raw q := by
  unfold complexMargin
  rw [h0,h1]
  rfl

theorem margin_congr (m : Model) (raw : Raw) {p q : Fin 3 → ℝ}
    (h0 : p 0=q 0) (h1 : p 1=q 1) : margin m raw p=margin m raw q := by
  rw [margin_eq_complexMargin,margin_eq_complexMargin]
  exact complexMargin_congr m _ h0 h1

end Three

/-! ### Coincident classes `F,J` (`d+D = E`), orders two and three -/

namespace Two

inductive Model where
  | order2 | order3
  deriving DecidableEq, Repr

/-- The model denominator `h`. -/
def height : Model → ℕ | .order2 => 2 | .order3 => 3
/-- `r = h·u` with `u = d/E = 1/2, 1/3`. -/
def ceiling : Model → ℕ | .order2 => 1 | .order3 => 1
/-- `s₁ = h(1-u) = h-r`. -/
def ceilingRight : Model → ℕ | .order2 => 1 | .order3 => 2

/-- The Table D model with the same two-component sample norm
(`η = 0` for order two, `η = 1/5` for order three). -/
def normModel : Model → SurrogateDModels.Model
  | .order2 => .order2 | .order3 => .orders3to5

noncomputable def sampleNorm (m : Model) : MagnitudeNorm (Fin 2) :=
  SurrogateDModels.sampleNorm (normModel m)

def sampleBound (m : Model) : (Fin 2 → GI) → ℤ := SurrogateDModels.sampleBound (normModel m)

theorem sample_bound (m : Model) (z : Fin 2 → GI) :
    (sampleNorm m).complex (fun i => (z i).toC)≤(sampleBound m z:ℝ) :=
  SurrogateDModels.sample_bound (normModel m) z

abbrev Index := Fin 2 × Fin 19
abbrev Raw := Fin 3 → Index → GI

/-- Scaled frequency: `hn` on `F` (coordinate 0), `hn-r` on `J` (coordinate 1),
`n = v.2.val - 9`. -/
def mode (m : Model) (v : Index) : ℤ :=
  (height m:ℤ)*((v.2.val:ℤ)-9)+(if v.1=0 then 0 else -(ceiling m:ℤ))

/-- Anchors `F₀,F₁,J₀,J₂`; only `J₂` carries the phase `exp(iπt)`. -/
def columns (m : Model) (v : Index) : Column where
  pivot := ThreeKnotTransport.pivot (height m) (mode m v)
  powers := SurrogateDModels.exponents (height m) (mode m v)
  known := decide ((v.1=0 ∧ (v.2.val=9 ∨ v.2.val=10)) ∨
    (v.1=1 ∧ (v.2.val=9 ∨ v.2.val=11)))
  phase := decide (v.1=1 ∧ v.2.val=11)

def rawPoints (raw : Raw) (k : Fin 3) (v : Index) : QPoint := point 30 (raw k v)
noncomputable def actualCoefficients (m : Model) (raw : Raw) (p : Fin 3 → ℝ)
    (k : Fin 3) : Coefficients (Fin 2) 19 :=
  coefficients (columns m) (p 0) (p 1) (p 2) (fun k v => pointValue (rawPoints raw k v)) k
noncomputable def actualNumerator (m : Model) (raw : Raw) (p : Fin 3 → ℝ) : ℝ :=
  SurrogateMonomialRows.numerator (columns m) (p 0) (p 1)
    (fun k v => pointValue (rawPoints raw k v))
/-- Margin of a Gaussian-integer raw row at parameters `p=(a,b,t)`. -/
noncomputable def margin (m : Model) (raw : Raw) (p : Fin 3 → ℝ) : ℝ :=
  coefficientMargin (sampleNorm m) (171/100) (actualNumerator m raw p)
    (actualCoefficients m raw p)

/-- Margin of an arbitrary complex raw row. For Gaussian-integer rows this is
`margin`. -/
noncomputable def complexMargin (m : Model) (raw : Fin 3 → Index → ℂ) (p : Fin 3 → ℝ) : ℝ :=
  SurrogateMonomialRows.numerator (columns m) (p 0) (p 1) raw-
    (171/100)*∑ k,value (sampleNorm m)
      (coefficients (columns m) (p 0) (p 1) (p 2) raw k)

theorem margin_eq_complexMargin (m : Model) (raw : Raw) (p : Fin 3 → ℝ) :
    margin m raw p=complexMargin m (fun k v => pointValue (rawPoints raw k v)) p := rfl

end Two

end Erdos513.SurrogateSModels
