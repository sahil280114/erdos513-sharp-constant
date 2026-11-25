import Erdos513.Certificates.SpectralData
import Erdos513.Certificates.IntervalBox

/-! Generated from the exact spectral graph and proposed interval witnesses.
Generator: scripts/certificates/emit_spectral_lean.py.  The generator is not
trusted; all finite acceptance claims below are checked by the Lean kernel.
The graph's connection with the manuscript's spectral formulas and analytic
tail quantities is a separate formalization obligation. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.Spectral
open Erdos513.Certificates.IntervalKernel


def xRange (k : Fin 42) : ℚ × ℚ := (xRanges[k.val]?).getD (0, 0)
def yRange (k : Fin 42) : ℚ × ℚ := (yRanges[k.val]?).getD (0, 0)

def WithinLeaf (k : Fin 42) (X y : ℝ) : Prop :=
  ((xRange k).1 : ℝ) ≤ X ∧ X ≤ ((xRange k).2 : ℝ) ∧
  ((yRange k).1 : ℝ) ≤ y ∧ y ≤ ((yRange k).2 : ℝ)

structure Domain (env : ℕ → ℝ) : Prop where
  qlo : 28010 / 100000 ≤ env 0
  qhi : env 0 ≤ 28040 / 100000
  tlo : 43450 / 100000 ≤ env 1
  thi : env 1 ≤ 43472 / 100000
  xlo : -1 ≤ env 2
  xhi : env 2 ≤ 1
  ylo : 633 / 1000 ≤ env 3
  yhi : env 3 ≤ 643 / 1000
  tails : ∀ i, 4 ≤ i → i < 32 → -(1 / 10^12 : ℝ) ≤ env i ∧ env i ≤ 1 / 10^12
  zero : ∀ i, 32 ≤ i → env i = 0

theorem q_range_checked : qBox.ratRangeCheck 60 (28010 / 100000) (28040 / 100000) = true := by
  decide +kernel

theorem t_range_checked : tBox.ratRangeCheck 60 (43450 / 100000) (43472 / 100000) = true := by
  decide +kernel

theorem noise_range_checked : noiseBox.ratRangeCheck 60 (-(1 / 10^12)) (1 / 10^12) = true := by
  decide +kernel

theorem leaf_ranges_checked : ∀ k : Fin 42,
    (intervalRead 60 xBoxes k.val).ratRangeCheck 60 (xRange k).1 (xRange k).2 = true ∧
    (intervalRead 60 yBoxes k.val).ratRangeCheck 60 (yRange k).1 (yRange k).2 = true := by
  decide +kernel

theorem leaf_input_enclosures (env : ℕ → ℝ) (hd : Domain env) (k : Fin 42)
    (hk : WithinLeaf k (env 2) (env 3)) : ∀ i, (inputs k i).Encl 60 (env i) := by
  intro i
  by_cases h0 : i = 0
  · subst i
    simpa [inputs, makeInputs] using
      RE.ratRangeCheck_sound 60 qBox _ _ q_range_checked (env 0)
        (by norm_num; linarith [hd.qlo]) (by norm_num; linarith [hd.qhi])
  by_cases h1 : i = 1
  · subst i
    simpa [inputs, makeInputs] using
      RE.ratRangeCheck_sound 60 tBox _ _ t_range_checked (env 1)
        (by norm_num; linarith [hd.tlo]) (by norm_num; linarith [hd.thi])
  by_cases h2 : i = 2
  · subst i
    simpa [inputs, makeInputs] using RE.ratRangeCheck_sound 60 _ _ _
      (leaf_ranges_checked k).1 (env 2) hk.1 hk.2.1
  by_cases h3 : i = 3
  · subst i
    simpa [inputs, makeInputs] using RE.ratRangeCheck_sound 60 _ _ _
      (leaf_ranges_checked k).2 (env 3) hk.2.2.1 hk.2.2.2
  by_cases hi : i < 32
  · have hh := hd.tails i (by omega) hi
    simpa [inputs, makeInputs, h0, h1, h2, h3, hi] using
      RE.ratRangeCheck_sound 60 noiseBox _ _ noise_range_checked (env i)
        (by norm_num; linarith [hh.1]) (by norm_num; linarith [hh.2])
  · have hz := hd.zero i (by omega)
    simpa [inputs, makeInputs, h0, h1, h2, h3, hi, hz] using RE.ofInt_encl 60 0

theorem cover (X y : ℝ) (hx : -1 ≤ X ∧ X ≤ 1)
    (hy : (633 / 1000 : ℝ) ≤ y ∧ y ≤ 643 / 1000) :
    ∃ k : Fin 42, WithinLeaf k X y := by
  by_cases h0 : X ≤ (0 : ℝ)
  ·
    by_cases h1 : X ≤ (((-1) / 2) : ℝ)
    ·
      by_cases h2 : X ≤ (((-3) / 4) : ℝ)
      ·
        by_cases h3 : X ≤ (((-7) / 8) : ℝ)
        ·
          by_cases h4 : X ≤ (((-15) / 16) : ℝ)
          ·
            refine ⟨⟨0, by decide⟩, ?_⟩
            norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
            exact ⟨by linarith [hx.1], by linarith [hx.2],
              by linarith [hy.1], by linarith [hy.2]⟩
          ·
            refine ⟨⟨1, by decide⟩, ?_⟩
            norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
            exact ⟨by linarith [hx.1], by linarith [hx.2],
              by linarith [hy.1], by linarith [hy.2]⟩
        ·
          refine ⟨⟨2, by decide⟩, ?_⟩
          norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
          exact ⟨by linarith [hx.1], by linarith [hx.2],
            by linarith [hy.1], by linarith [hy.2]⟩
      ·
        refine ⟨⟨3, by decide⟩, ?_⟩
        norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
        exact ⟨by linarith [hx.1], by linarith [hx.2],
          by linarith [hy.1], by linarith [hy.2]⟩
    ·
      by_cases h2 : X ≤ (((-1) / 4) : ℝ)
      ·
        refine ⟨⟨4, by decide⟩, ?_⟩
        norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
        exact ⟨by linarith [hx.1], by linarith [hx.2],
          by linarith [hy.1], by linarith [hy.2]⟩
      ·
        refine ⟨⟨5, by decide⟩, ?_⟩
        norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
        exact ⟨by linarith [hx.1], by linarith [hx.2],
          by linarith [hy.1], by linarith [hy.2]⟩
  ·
    by_cases h1 : X ≤ ((1 / 2) : ℝ)
    ·
      by_cases h2 : X ≤ ((1 / 4) : ℝ)
      ·
        by_cases h3 : X ≤ ((1 / 8) : ℝ)
        ·
          refine ⟨⟨6, by decide⟩, ?_⟩
          norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
          exact ⟨by linarith [hx.1], by linarith [hx.2],
            by linarith [hy.1], by linarith [hy.2]⟩
        ·
          refine ⟨⟨7, by decide⟩, ?_⟩
          norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
          exact ⟨by linarith [hx.1], by linarith [hx.2],
            by linarith [hy.1], by linarith [hy.2]⟩
      ·
        by_cases h3 : X ≤ ((3 / 8) : ℝ)
        ·
          refine ⟨⟨8, by decide⟩, ?_⟩
          norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
          exact ⟨by linarith [hx.1], by linarith [hx.2],
            by linarith [hy.1], by linarith [hy.2]⟩
        ·
          by_cases h4 : X ≤ ((7 / 16) : ℝ)
          ·
            refine ⟨⟨9, by decide⟩, ?_⟩
            norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
            exact ⟨by linarith [hx.1], by linarith [hx.2],
              by linarith [hy.1], by linarith [hy.2]⟩
          ·
            refine ⟨⟨10, by decide⟩, ?_⟩
            norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
            exact ⟨by linarith [hx.1], by linarith [hx.2],
              by linarith [hy.1], by linarith [hy.2]⟩
    ·
      by_cases h2 : X ≤ ((3 / 4) : ℝ)
      ·
        by_cases h3 : X ≤ ((5 / 8) : ℝ)
        ·
          by_cases h4 : X ≤ ((9 / 16) : ℝ)
          ·
            refine ⟨⟨11, by decide⟩, ?_⟩
            norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
            exact ⟨by linarith [hx.1], by linarith [hx.2],
              by linarith [hy.1], by linarith [hy.2]⟩
          ·
            refine ⟨⟨12, by decide⟩, ?_⟩
            norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
            exact ⟨by linarith [hx.1], by linarith [hx.2],
              by linarith [hy.1], by linarith [hy.2]⟩
        ·
          by_cases h4 : X ≤ ((11 / 16) : ℝ)
          ·
            refine ⟨⟨13, by decide⟩, ?_⟩
            norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
            exact ⟨by linarith [hx.1], by linarith [hx.2],
              by linarith [hy.1], by linarith [hy.2]⟩
          ·
            by_cases h5 : X ≤ ((23 / 32) : ℝ)
            ·
              refine ⟨⟨14, by decide⟩, ?_⟩
              norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
              exact ⟨by linarith [hx.1], by linarith [hx.2],
                by linarith [hy.1], by linarith [hy.2]⟩
            ·
              refine ⟨⟨15, by decide⟩, ?_⟩
              norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
              exact ⟨by linarith [hx.1], by linarith [hx.2],
                by linarith [hy.1], by linarith [hy.2]⟩
      ·
        by_cases h3 : X ≤ ((7 / 8) : ℝ)
        ·
          by_cases h4 : X ≤ ((13 / 16) : ℝ)
          ·
            by_cases h5 : X ≤ ((25 / 32) : ℝ)
            ·
              refine ⟨⟨16, by decide⟩, ?_⟩
              norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
              exact ⟨by linarith [hx.1], by linarith [hx.2],
                by linarith [hy.1], by linarith [hy.2]⟩
            ·
              by_cases h6 : X ≤ ((51 / 64) : ℝ)
              ·
                refine ⟨⟨17, by decide⟩, ?_⟩
                norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                exact ⟨by linarith [hx.1], by linarith [hx.2],
                  by linarith [hy.1], by linarith [hy.2]⟩
              ·
                refine ⟨⟨18, by decide⟩, ?_⟩
                norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                exact ⟨by linarith [hx.1], by linarith [hx.2],
                  by linarith [hy.1], by linarith [hy.2]⟩
          ·
            by_cases h5 : X ≤ ((27 / 32) : ℝ)
            ·
              by_cases h6 : X ≤ ((53 / 64) : ℝ)
              ·
                refine ⟨⟨19, by decide⟩, ?_⟩
                norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                exact ⟨by linarith [hx.1], by linarith [hx.2],
                  by linarith [hy.1], by linarith [hy.2]⟩
              ·
                refine ⟨⟨20, by decide⟩, ?_⟩
                norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                exact ⟨by linarith [hx.1], by linarith [hx.2],
                  by linarith [hy.1], by linarith [hy.2]⟩
            ·
              by_cases h6 : X ≤ ((55 / 64) : ℝ)
              ·
                refine ⟨⟨21, by decide⟩, ?_⟩
                norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                exact ⟨by linarith [hx.1], by linarith [hx.2],
                  by linarith [hy.1], by linarith [hy.2]⟩
              ·
                refine ⟨⟨22, by decide⟩, ?_⟩
                norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                exact ⟨by linarith [hx.1], by linarith [hx.2],
                  by linarith [hy.1], by linarith [hy.2]⟩
        ·
          by_cases h4 : X ≤ ((15 / 16) : ℝ)
          ·
            by_cases h5 : X ≤ ((29 / 32) : ℝ)
            ·
              by_cases h6 : X ≤ ((57 / 64) : ℝ)
              ·
                by_cases h7 : y ≤ ((319 / 500) : ℝ)
                ·
                  refine ⟨⟨23, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
                ·
                  refine ⟨⟨24, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
              ·
                by_cases h7 : y ≤ ((319 / 500) : ℝ)
                ·
                  refine ⟨⟨25, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
                ·
                  refine ⟨⟨26, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
            ·
              by_cases h6 : X ≤ ((59 / 64) : ℝ)
              ·
                by_cases h7 : y ≤ ((319 / 500) : ℝ)
                ·
                  refine ⟨⟨27, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
                ·
                  refine ⟨⟨28, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
              ·
                by_cases h7 : y ≤ ((319 / 500) : ℝ)
                ·
                  refine ⟨⟨29, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
                ·
                  refine ⟨⟨30, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
          ·
            by_cases h5 : X ≤ ((31 / 32) : ℝ)
            ·
              by_cases h6 : X ≤ ((61 / 64) : ℝ)
              ·
                by_cases h7 : y ≤ ((319 / 500) : ℝ)
                ·
                  refine ⟨⟨31, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
                ·
                  refine ⟨⟨32, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
              ·
                by_cases h7 : y ≤ ((319 / 500) : ℝ)
                ·
                  refine ⟨⟨33, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
                ·
                  by_cases h8 : X ≤ ((123 / 128) : ℝ)
                  ·
                    refine ⟨⟨34, by decide⟩, ?_⟩
                    norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                    exact ⟨by linarith [hx.1], by linarith [hx.2],
                      by linarith [hy.1], by linarith [hy.2]⟩
                  ·
                    refine ⟨⟨35, by decide⟩, ?_⟩
                    norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                    exact ⟨by linarith [hx.1], by linarith [hx.2],
                      by linarith [hy.1], by linarith [hy.2]⟩
            ·
              by_cases h6 : X ≤ ((63 / 64) : ℝ)
              ·
                by_cases h7 : y ≤ ((319 / 500) : ℝ)
                ·
                  refine ⟨⟨36, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
                ·
                  by_cases h8 : X ≤ ((125 / 128) : ℝ)
                  ·
                    refine ⟨⟨37, by decide⟩, ?_⟩
                    norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                    exact ⟨by linarith [hx.1], by linarith [hx.2],
                      by linarith [hy.1], by linarith [hy.2]⟩
                  ·
                    refine ⟨⟨38, by decide⟩, ?_⟩
                    norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                    exact ⟨by linarith [hx.1], by linarith [hx.2],
                      by linarith [hy.1], by linarith [hy.2]⟩
              ·
                by_cases h7 : y ≤ ((319 / 500) : ℝ)
                ·
                  refine ⟨⟨39, by decide⟩, ?_⟩
                  norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                  exact ⟨by linarith [hx.1], by linarith [hx.2],
                    by linarith [hy.1], by linarith [hy.2]⟩
                ·
                  by_cases h8 : X ≤ ((127 / 128) : ℝ)
                  ·
                    refine ⟨⟨40, by decide⟩, ?_⟩
                    norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                    exact ⟨by linarith [hx.1], by linarith [hx.2],
                      by linarith [hy.1], by linarith [hy.2]⟩
                  ·
                    refine ⟨⟨41, by decide⟩, ?_⟩
                    norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
                    exact ⟨by linarith [hx.1], by linarith [hx.2],
                      by linarith [hy.1], by linarith [hy.2]⟩

end Erdos513.Certificates.Spectral
