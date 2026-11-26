/- The two radial parameters of three consecutive knots and their plateau
lower bounds (first lines of Section 9.1): `y=e^{-L}`, `β=e^{-R}` satisfy
`y>1/2500` (Theorem `thm:plateau` at the middle and right knots) and
`β>1/2500` (the same theorem after finite reversal).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 6 and 9.1. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.LocalKnotsDuality
import Erdos513.MixedPlateauLength

namespace Erdos513.PeakRadial
open LocalKnotsDuality
noncomputable section

variable {f : ℂ → ℂ}

/-- `y=e^{-L}=(r₀/r₁)^E`, where `E=K.gap 1` is the middle gap. -/
def y (K : LocalKnots f) : ℝ := (K.radius 0/K.radius 1)^(K.gap 1)

/-- `β=e^{-R}=(r₁/r₂)^E`, where `E=K.gap 1` is the middle gap. -/
def β (K : LocalKnots f) : ℝ := (K.radius 1/K.radius 2)^(K.gap 1)

theorem ratio_left_pos (K : LocalKnots f) : 0<K.radius 0/K.radius 1 :=
  div_pos (K.radius_pos 0) (K.radius_pos 1)

theorem ratio_left_lt_one (K : LocalKnots f) : K.radius 0/K.radius 1<1 :=
  (div_lt_one (K.radius_pos 1)).mpr (K.radius_mono (by decide))

theorem ratio_right_pos (K : LocalKnots f) : 0<K.radius 1/K.radius 2 :=
  div_pos (K.radius_pos 1) (K.radius_pos 2)

theorem ratio_right_lt_one (K : LocalKnots f) : K.radius 1/K.radius 2<1 :=
  (div_lt_one (K.radius_pos 2)).mpr (K.radius_mono (by decide))

theorem y_pos (K : LocalKnots f) : 0<y K := pow_pos (ratio_left_pos K) _

theorem y_lt_one (K : LocalKnots f) : y K<1 :=
  pow_lt_one₀ (ratio_left_pos K).le (ratio_left_lt_one K) (K.gap_pos 1).ne'

theorem β_pos (K : LocalKnots f) : 0<β K := pow_pos (ratio_right_pos K) _

theorem β_lt_one (K : LocalKnots f) : β K<1 :=
  pow_lt_one₀ (ratio_right_pos K).le (ratio_right_lt_one K) (K.gap_pos 1).ne'

theorem index_one (K : LocalKnots f) : K.index 1=K.index 0+K.gap 0 := K.index_succ 0
theorem index_two (K : LocalKnots f) : K.index 2=K.index 1+K.gap 1 := K.index_succ 1
theorem index_three (K : LocalKnots f) : K.index 3=K.index 2+K.gap 2 := K.index_succ 2

/-- Theorem `thm:plateau` applied to the middle and right knots: `y>1/2500`
whenever the last gap is smaller than the middle one. Only the caps at the
middle and right knots are used, and the cap `C₀` itself is allowed. -/
theorem y_gt (hf : Differentiable ℂ f) (K : LocalKnots f) (hright : K.gap 2<K.gap 1)
    {C : ℝ} (hC : C≤85459/50000) (hcap : K.Capped C) : 1/2500<y K := by
  have hcap' : K.Capped PlateauDeletion.originalCap := hcap.mono hf hC
  have hMr : Mt51a.IsMax f (K.radius 1) (K.index 1+K.gap 1) := by
    rw [←index_two K]
    exact isMax_one_two K
  have hMs : Mt51a.IsMax f (K.radius 2) (K.index 1+K.gap 1) := by
    rw [←index_two K]
    exact isMax_two_two K
  have hDs : Mt51a.IsMax f (K.radius 2) (K.index 1+K.gap 1+K.gap 2) := by
    rw [←index_two K,←index_three K]
    exact isMax_two_three K
  exact PlateauActualKnots.plateau_bound hf (K.radius_pos 0) (K.radius_mono (by decide))
    (K.radius_mono (by decide)) (K.gap_pos 2) hright (isMax_zero_one K) (isMax_one_one K)
    hMr hMs hDs (hcap' 1) (hcap' 2)

/-- The plateau theorem after finite Taylor reversal: `β>1/2500` whenever the
first gap is smaller than the middle one and the cap is strictly below `C₀`. -/
theorem β_gt (hf : Differentiable ℂ f) (K : LocalKnots f) (hleft : K.gap 0<K.gap 1)
    {C : ℝ} (hC : C<85459/50000) (hcap : K.Capped C) : 1/2500<β K := by
  have hMt : Mt51a.IsMax f (K.radius 0) (K.index 0+K.gap 0) := by
    rw [←index_one K]
    exact isMax_zero_one K
  have hMr : Mt51a.IsMax f (K.radius 1) (K.index 0+K.gap 0) := by
    rw [←index_one K]
    exact isMax_one_one K
  have hDr : Mt51a.IsMax f (K.radius 1) (K.index 0+K.gap 0+K.gap 1) := by
    rw [←index_one K,←index_two K]
    exact isMax_one_two K
  have hDs : Mt51a.IsMax f (K.radius 2) (K.index 0+K.gap 0+K.gap 1) := by
    rw [←index_one K,←index_two K]
    exact isMax_two_two K
  exact MixedPlateauLength.reversed_plateau_bound hf (K.radius_pos 0)
    (K.radius_mono (by decide)) (K.radius_mono (by decide)) hC (K.gap_pos 0) hleft
    (isMax_zero_zero K) hMt hMr hDr hDs (hcap 0) (hcap 1)

end
end Erdos513.PeakRadial
