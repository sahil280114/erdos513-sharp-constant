import Erdos513.Certificates.SpectralWeightData
import Erdos513.Certificates.IntervalBox

/-! Generated from the exact spectral graph and proposed interval witnesses.
Generator: scripts/certificates/generate_spectral_weight.py.  The generator is not
trusted; all finite acceptance claims below are checked by the Lean kernel.
The graph's connection with the manuscript's spectral formulas and analytic
tail quantities is a separate formalization obligation. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.SpectralWeight
open Erdos513.Certificates.IntervalKernel


def xRange (k : Fin 5) : ℚ × ℚ := (xRanges[k.val]?).getD (0, 0)
def yRange (k : Fin 5) : ℚ × ℚ := (yRanges[k.val]?).getD (0, 0)

def WithinLeaf (k : Fin 5) (X y : ℝ) : Prop :=
  ((xRange k).1 : ℝ) ≤ X ∧ X ≤ ((xRange k).2 : ℝ) ∧
  ((yRange k).1 : ℝ) ≤ y ∧ y ≤ ((yRange k).2 : ℝ)

structure Domain (env : ℕ → ℝ) : Prop where
  qlo : 28010 / 100000 ≤ env 0
  qhi : env 0 ≤ 28040 / 100000
  tlo : 43450 / 100000 ≤ env 1
  thi : env 1 ≤ 43472 / 100000
  xlo : 1 ≤ env 2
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

theorem leaf_ranges_checked : ∀ k : Fin 5,
    (intervalRead 60 xBoxes k.val).ratRangeCheck 60 (xRange k).1 (xRange k).2 = true ∧
    (intervalRead 60 yBoxes k.val).ratRangeCheck 60 (yRange k).1 (yRange k).2 = true := by
  decide +kernel

theorem leaf_input_enclosures (env : ℕ → ℝ) (hd : Domain env) (k : Fin 5)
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

theorem cover (X y : ℝ) (hx : 1 ≤ X ∧ X ≤ 1)
    (hy : (633 / 1000 : ℝ) ≤ y ∧ y ≤ 643 / 1000) :
    ∃ k : Fin 5, WithinLeaf k X y := by
  by_cases h0 : y ≤ ((319 / 500) : ℝ)
  ·
    by_cases h1 : y ≤ ((1271 / 2000) : ℝ)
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
    by_cases h1 : y ≤ ((1281 / 2000) : ℝ)
    ·
      refine ⟨⟨2, by decide⟩, ?_⟩
      norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
      exact ⟨by linarith [hx.1], by linarith [hx.2],
        by linarith [hy.1], by linarith [hy.2]⟩
    ·
      by_cases h2 : y ≤ ((2567 / 4000) : ℝ)
      ·
        refine ⟨⟨3, by decide⟩, ?_⟩
        norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
        exact ⟨by linarith [hx.1], by linarith [hx.2],
          by linarith [hy.1], by linarith [hy.2]⟩
      ·
        refine ⟨⟨4, by decide⟩, ?_⟩
        norm_num [WithinLeaf, xRange, yRange, xRanges, yRanges]
        exact ⟨by linarith [hx.1], by linarith [hx.2],
          by linarith [hy.1], by linarith [hy.2]⟩

end Erdos513.Certificates.SpectralWeight
