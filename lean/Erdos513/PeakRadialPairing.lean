/- The middle-knot two-point inequality for three local knots (Section 9.1),
with both tails kept as explicit weighted sums of middle-knot coefficients:
`2cos(θ/2)+Re(lower tail)+Re(upper tail)≤C`. The weights have modulus
`|cos((j+1/2)θ)|` at displacement `j=m+1`; only the cap at the middle knot is
used and no inequality between the gaps. The ordinary bound `B` and the
weighted bound `B_w` are estimates of the two tails.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakRadialBasic
import Erdos513.PeakRadialTwoPoint

namespace Erdos513.PeakRadial
open Complex ThreeKnotProfiles LocalKnotsDuality
noncomputable section

variable {f : ℂ → ℂ}

/-- Complex weight of the middle-knot coefficient of index `n₁-(m+1)E`:
the cosine weight times the unit gauge factor. -/
def lowerWeight (K : LocalKnots f) (θ : ℝ) (m : ℕ) : ℂ :=
  (weight θ m:ℂ)*gauge (phase f (K.index 1)) (phase f (K.index 2)) (-((m:ℤ)+1))

/-- Complex weight of the middle-knot coefficient of index `n₂+(m+1)E`. -/
def upperWeight (K : LocalKnots f) (θ : ℝ) (m : ℕ) : ℂ :=
  (weight θ m:ℂ)*gauge (phase f (K.index 1)) (phase f (K.index 2)) ((m:ℤ)+2)

theorem norm_lowerWeight (K : LocalKnots f) (θ : ℝ) (m : ℕ) :
    ‖lowerWeight K θ m‖=|Real.cos (((m:ℝ)+1+1/2)*θ)| := by
  rw [lowerWeight,norm_mul,norm_gauge (norm_phase (isMax_one_one K).1)
    (norm_phase (isMax_one_two K).1),mul_one,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem norm_upperWeight (K : LocalKnots f) (θ : ℝ) (m : ℕ) :
    ‖upperWeight K θ m‖=|Real.cos (((m:ℝ)+1+1/2)*θ)| := by
  rw [upperWeight,norm_mul,norm_gauge (norm_phase (isMax_one_one K).1)
    (norm_phase (isMax_one_two K).1),mul_one,Complex.norm_real,Real.norm_eq_abs]
  rfl

/-- The tail below the lower tie of the middle knot (indices `n₁-jE`, `j≥1`). -/
def lowerTail (K : LocalKnots f) (θ : ℝ) : ℂ :=
  ∑' m : ℕ, lowerWeight K θ m*
    coefficient f (K.radius 1) (K.index 1) (-(((m:ℤ)+1)*(K.gap 1:ℤ)))

/-- The tail above the upper tie of the middle knot (indices `n₂+jE`, `j≥1`,
which are `n₁+(j+1)E`). -/
def upperTail (K : LocalKnots f) (θ : ℝ) : ℂ :=
  ∑' m : ℕ, upperWeight K θ m*
    coefficient f (K.radius 1) (K.index 1) (((m:ℤ)+2)*(K.gap 1:ℤ))

theorem lowerTerm_eq_weight (K : LocalKnots f) (θ : ℝ) (m : ℕ) :
    lowerTerm f (K.radius 1) (K.index 1) (K.gap 1) θ m=lowerWeight K θ m*
      coefficient f (K.radius 1) (K.index 1) (-(((m:ℤ)+1)*(K.gap 1:ℤ))) := by
  rw [lowerTerm_eq,←index_two K,
    show (K.gap 1:ℤ)*(-((m:ℤ)+1))=-(((m:ℤ)+1)*(K.gap 1:ℤ)) by ring]
  unfold lowerWeight
  ring

theorem upperTerm_eq_weight (K : LocalKnots f) (θ : ℝ) (m : ℕ) :
    upperTerm f (K.radius 1) (K.index 1) (K.gap 1) θ m=upperWeight K θ m*
      coefficient f (K.radius 1) (K.index 1) (((m:ℤ)+2)*(K.gap 1:ℤ)) := by
  rw [upperTerm_eq,←index_two K,
    show (K.gap 1:ℤ)*((m:ℤ)+2)=((m:ℤ)+2)*(K.gap 1:ℤ) by ring]
  unfold upperWeight
  ring

/-- The middle-knot two-point test with both tails, including summability.
Only the cap at the middle knot is used. -/
theorem two_point_middle (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ}
    (hcap : Mt51a.maxModulus f (K.radius 1)≤C*Mt51a.maxTerm f (K.radius 1)) (θ : ℝ) :
    Summable (fun m : ℕ => lowerWeight K θ m*
      coefficient f (K.radius 1) (K.index 1) (-(((m:ℤ)+1)*(K.gap 1:ℤ)))) ∧
    Summable (fun m : ℕ => upperWeight K θ m*
      coefficient f (K.radius 1) (K.index 1) (((m:ℤ)+2)*(K.gap 1:ℤ))) ∧
    2*Real.cos (θ/2)+(lowerTail K θ).re+(upperTail K θ).re≤C := by
  have hup : Mt51a.IsMax f (K.radius 1) (K.index 1+K.gap 1) := by
    rw [←index_two K]
    exact isMax_one_two K
  obtain ⟨hl,hu,h⟩ := two_point hf (K.radius_pos 1) (K.gap_pos 1) (isMax_one_one K) hup
    hcap θ
  refine ⟨hl.congr (lowerTerm_eq_weight K θ),hu.congr (upperTerm_eq_weight K θ),?_⟩
  have e1 : (∑' m, lowerTerm f (K.radius 1) (K.index 1) (K.gap 1) θ m)=lowerTail K θ :=
    tsum_congr (lowerTerm_eq_weight K θ)
  have e2 : (∑' m, upperTerm f (K.radius 1) (K.index 1) (K.gap 1) θ m)=upperTail K θ :=
    tsum_congr (upperTerm_eq_weight K θ)
  rw [e1,e2] at h
  exact h

theorem middle_ratio_cap (K : LocalKnots f) :
    Mt51a.maxModulus f (K.radius 1)≤
      Mt51a.maxModulus f (K.radius 1)/Mt51a.maxTerm f (K.radius 1)*
        Mt51a.maxTerm f (K.radius 1) :=
  (div_mul_cancel₀ _ (maxTerm_pos (K.radius_pos 1) (isMax_one_one K)).ne').ge

/-- The lower tail series is summable (no cap hypothesis). -/
theorem summable_lowerTail (hf : Differentiable ℂ f) (K : LocalKnots f) (θ : ℝ) :
    Summable (fun m : ℕ => lowerWeight K θ m*
      coefficient f (K.radius 1) (K.index 1) (-(((m:ℤ)+1)*(K.gap 1:ℤ)))) :=
  (two_point_middle hf K (middle_ratio_cap K) θ).1

/-- The upper tail series is summable (no cap hypothesis). -/
theorem summable_upperTail (hf : Differentiable ℂ f) (K : LocalKnots f) (θ : ℝ) :
    Summable (fun m : ℕ => upperWeight K θ m*
      coefficient f (K.radius 1) (K.index 1) (((m:ℤ)+2)*(K.gap 1:ℤ))) :=
  (two_point_middle hf K (middle_ratio_cap K) θ).2.1

/-- **Middle-knot two-point inequality** (Section 9.1): for every `θ`,
`2cos(θ/2)+Re(lower tail)+Re(upper tail)≤C` when the three knots have
normalized norms at most `C`. -/
theorem two_point_le (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ}
    (hcap : K.Capped C) (θ : ℝ) :
    2*Real.cos (θ/2)+(lowerTail K θ).re+(upperTail K θ).re≤C :=
  (two_point_middle hf K (hcap 1) θ).2.2

/-- The same inequality with the two tails estimated in modulus. -/
theorem two_point_le_norm (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ}
    (hcap : K.Capped C) (θ : ℝ) :
    2*Real.cos (θ/2)≤C+‖lowerTail K θ‖+‖upperTail K θ‖ := by
  have h := two_point_le hf K hcap θ
  have h1 := (abs_le.mp (Complex.abs_re_le_norm (lowerTail K θ))).1
  have h2 := (abs_le.mp (Complex.abs_re_le_norm (upperTail K θ))).1
  linarith

/-- A bound on all partial sums of a summable complex series bounds its sum. -/
theorem norm_tsum_le_of_partial {a : ℕ → ℂ} {b : ℝ} (ha : Summable a)
    (h : ∀ N, ‖∑ m ∈ Finset.range N, a m‖≤b) : ‖∑' m, a m‖≤b :=
  le_of_tendsto' ha.hasSum.tendsto_sum_nat.norm h

end
end Erdos513.PeakRadial
