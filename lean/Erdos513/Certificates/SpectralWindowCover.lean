import Erdos513.Certificates.SpectralWindowData
import Erdos513.Certificates.IntervalBox

/-! Generated angular-window certificate data. The generator is untrusted;
all finite arithmetic and coverage claims are checked in Lean's kernel.
Source formulas: Section12 of Howe--Huffman--Kohlmeyer--Kruer. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.SpectralWindows
open Erdos513.Certificates.IntervalKernel


def WithinLeaf (k : Fin 11) (y : ℝ) : Prop :=
  ((yRange k).1:ℝ) ≤ y ∧ y ≤ ((yRange k).2:ℝ)

theorem input_ranges_checked : ∀ k : Fin 11, ∀ i : Fin 37,
    (inputs k i).ratRangeCheck 60 (inputRange k i).1 (inputRange k i).2 = true := by
  decide +kernel

theorem cover (kind : Window) (y : ℝ)
    (hy : ((windowRange kind).1:ℝ) ≤ y ∧ y ≤ ((windowRange kind).2:ℝ)) :
    ∃ k : Fin 11, leafKind k = kind ∧ WithinLeaf k y := by
  cases kind with
  | zero =>
      norm_num [windowRange] at hy
      by_cases h0 : y ≤ ((791 / 800):ℝ)
      ·
        by_cases h1 : y ≤ ((1573 / 1600):ℝ)
        ·
          refine ⟨⟨0,by decide⟩,by decide,?_⟩
          norm_num [WithinLeaf,yRange,yRanges]
          exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ·
          refine ⟨⟨1,by decide⟩,by decide,?_⟩
          norm_num [WithinLeaf,yRange,yRanges]
          exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      ·
        by_cases h1 : y ≤ ((1591 / 1600):ℝ)
        ·
          by_cases h2 : y ≤ ((3173 / 3200):ℝ)
          ·
            refine ⟨⟨2,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            refine ⟨⟨3,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ·
          by_cases h2 : y ≤ ((3191 / 3200):ℝ)
          ·
            refine ⟨⟨4,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            by_cases h3 : y ≤ ((6391 / 6400):ℝ)
            ·
              refine ⟨⟨5,by decide⟩,by decide,?_⟩
              norm_num [WithinLeaf,yRange,yRanges]
              exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
            ·
              refine ⟨⟨6,by decide⟩,by decide,?_⟩
              norm_num [WithinLeaf,yRange,yRanges]
              exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  | interior =>
      norm_num [windowRange] at hy
      by_cases h0 : y ≤ ((319 / 500):ℝ)
      ·
        by_cases h1 : y ≤ ((1201 / 2000):ℝ)
        ·
          by_cases h2 : y ≤ ((2327 / 4000):ℝ)
          ·
            refine ⟨⟨7,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
          ·
            refine ⟨⟨8,by decide⟩,by decide,?_⟩
            norm_num [WithinLeaf,yRange,yRanges]
            exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
        ·
          refine ⟨⟨9,by decide⟩,by decide,?_⟩
          norm_num [WithinLeaf,yRange,yRanges]
          exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      ·
        refine ⟨⟨10,by decide⟩,by decide,?_⟩
        norm_num [WithinLeaf,yRange,yRanges]
        exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

end Erdos513.Certificates.SpectralWindows
