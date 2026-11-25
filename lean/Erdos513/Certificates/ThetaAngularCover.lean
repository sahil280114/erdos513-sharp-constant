import Erdos513.Certificates.ThetaAngularData
import Erdos513.Certificates.IntervalBox

/-! Section 4 angular-sign certificate. These proposed integer enclosures and
graph equations are checked by Lean's kernel; the generator is untrusted.
Original formulas: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaAngular
open Erdos513.Certificates.IntervalKernel


def WithinLeaf (k : Fin 35) (y : ℝ) : Prop :=
  ((yRange k).1:ℝ) ≤ y ∧ y ≤ ((yRange k).2:ℝ)

theorem input_ranges_checked : ∀ k : Fin 35, ∀ i : Fin 11,
    (inputs k i).ratRangeCheck 60 (inputRange k i).1 (inputRange k i).2 = true := by
  decide +kernel

theorem cover (kind : Fin 7) (y : ℝ)
    (hy : ((regionRange kind).1:ℝ) ≤ y ∧ y ≤ ((regionRange kind).2:ℝ)) :
    ∃ k : Fin 35, leafKind k = kind ∧ WithinLeaf k y := by
  fin_cases kind
  · norm_num [regionRange,regionRanges] at hy
    by_cases h0 : y ≤ ((31 / 100):ℝ)
    ·
      refine ⟨⟨0,by decide⟩,by decide,?_⟩
      norm_num [WithinLeaf,yRange,yRanges]
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    ·
      by_cases h1 : y ≤ ((93 / 200):ℝ)
      ·
        refine ⟨⟨1,by decide⟩,by decide,?_⟩
        norm_num [WithinLeaf,yRange,yRanges]
        exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      ·
        by_cases h2 : y ≤ ((217 / 400):ℝ)
        ·
          by_cases h3 : y ≤ ((403 / 800):ℝ)
          ·
            refine ⟨⟨2,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            refine ⟨⟨3,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ·
          by_cases h3 : y ≤ ((93 / 160):ℝ)
          ·
            by_cases h4 : y ≤ ((899 / 1600):ℝ)
            ·
              refine ⟨⟨4,by decide⟩,by decide,?_⟩
              norm_num [WithinLeaf,yRange,yRanges]
              exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
            ·
              refine ⟨⟨5,by decide⟩,by decide,?_⟩
              norm_num [WithinLeaf,yRange,yRanges]
              exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            by_cases h4 : y ≤ ((961 / 1600):ℝ)
            ·
              refine ⟨⟨6,by decide⟩,by decide,?_⟩
              norm_num [WithinLeaf,yRange,yRanges]
              exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
            ·
              by_cases h5 : y ≤ ((1953 / 3200):ℝ)
              ·
                refine ⟨⟨7,by decide⟩,by decide,?_⟩
                norm_num [WithinLeaf,yRange,yRanges]
                exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
              ·
                by_cases h6 : y ≤ ((3937 / 6400):ℝ)
                ·
                  refine ⟨⟨8,by decide⟩,by decide,?_⟩
                  norm_num [WithinLeaf,yRange,yRanges]
                  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
                ·
                  refine ⟨⟨9,by decide⟩,by decide,?_⟩
                  norm_num [WithinLeaf,yRange,yRanges]
                  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · norm_num [regionRange,regionRanges] at hy
    refine ⟨⟨10,by decide⟩,by decide,?_⟩
    norm_num [WithinLeaf,yRange,yRanges]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · norm_num [regionRange,regionRanges] at hy
    by_cases h0 : y ≤ ((19 / 25):ℝ)
    ·
      by_cases h1 : y ≤ ((71 / 100):ℝ)
      ·
        by_cases h2 : y ≤ ((137 / 200):ℝ)
        ·
          by_cases h3 : y ≤ ((269 / 400):ℝ)
          ·
            by_cases h4 : y ≤ ((533 / 800):ℝ)
            ·
              refine ⟨⟨11,by decide⟩,by decide,?_⟩
              norm_num [WithinLeaf,yRange,yRanges]
              exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
            ·
              refine ⟨⟨12,by decide⟩,by decide,?_⟩
              norm_num [WithinLeaf,yRange,yRanges]
              exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            refine ⟨⟨13,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ·
          by_cases h3 : y ≤ ((279 / 400):ℝ)
          ·
            refine ⟨⟨14,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            refine ⟨⟨15,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      ·
        by_cases h2 : y ≤ ((147 / 200):ℝ)
        ·
          by_cases h3 : y ≤ ((289 / 400):ℝ)
          ·
            refine ⟨⟨16,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            refine ⟨⟨17,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ·
          refine ⟨⟨18,by decide⟩,by decide,?_⟩
          norm_num [WithinLeaf,yRange,yRanges]
          exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    ·
      by_cases h1 : y ≤ ((81 / 100):ℝ)
      ·
        by_cases h2 : y ≤ ((157 / 200):ℝ)
        ·
          refine ⟨⟨19,by decide⟩,by decide,?_⟩
          norm_num [WithinLeaf,yRange,yRanges]
          exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ·
          by_cases h3 : y ≤ ((319 / 400):ℝ)
          ·
            refine ⟨⟨20,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            refine ⟨⟨21,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      ·
        by_cases h2 : y ≤ ((167 / 200):ℝ)
        ·
          by_cases h3 : y ≤ ((329 / 400):ℝ)
          ·
            refine ⟨⟨22,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            refine ⟨⟨23,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ·
          by_cases h3 : y ≤ ((339 / 400):ℝ)
          ·
            refine ⟨⟨24,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            by_cases h4 : y ≤ ((683 / 800):ℝ)
            ·
              refine ⟨⟨25,by decide⟩,by decide,?_⟩
              norm_num [WithinLeaf,yRange,yRanges]
              exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
            ·
              refine ⟨⟨26,by decide⟩,by decide,?_⟩
              norm_num [WithinLeaf,yRange,yRanges]
              exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · norm_num [regionRange,regionRanges] at hy
    refine ⟨⟨27,by decide⟩,by decide,?_⟩
    norm_num [WithinLeaf,yRange,yRanges]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · norm_num [regionRange,regionRanges] at hy
    by_cases h0 : y ≤ ((19 / 20):ℝ)
    ·
      by_cases h1 : y ≤ ((37 / 40):ℝ)
      ·
        by_cases h2 : y ≤ ((73 / 80):ℝ)
        ·
          by_cases h3 : y ≤ ((29 / 32):ℝ)
          ·
            refine ⟨⟨28,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            refine ⟨⟨29,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ·
          refine ⟨⟨30,by decide⟩,by decide,?_⟩
          norm_num [WithinLeaf,yRange,yRanges]
          exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      ·
        refine ⟨⟨31,by decide⟩,by decide,?_⟩
        norm_num [WithinLeaf,yRange,yRanges]
        exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    ·
      refine ⟨⟨32,by decide⟩,by decide,?_⟩
      norm_num [WithinLeaf,yRange,yRanges]
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · norm_num [regionRange,regionRanges] at hy
    refine ⟨⟨33,by decide⟩,by decide,?_⟩
    norm_num [WithinLeaf,yRange,yRanges]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · norm_num [regionRange,regionRanges] at hy
    refine ⟨⟨34,by decide⟩,by decide,?_⟩
    norm_num [WithinLeaf,yRange,yRanges]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

end Erdos513.Certificates.ThetaAngular
