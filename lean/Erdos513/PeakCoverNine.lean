/- The facts about a peak configuration of the ninth class that Table S does
not contain, all from the weighted tail bound of Section 9.1: the parameters
lie in the ambient box (`3/8≤a,b≤199/200` from the plateau bounds `y,β>1/2500`
and the middle Parseval inequality at the cap `C_0`; `u≥1/46` from the
bootstrap), and the weighted two-point exclusion used by four boxes.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 9.1-9.3. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakCoverModels
import Erdos513.PeakWeightedBootstrap
import Erdos513.PeakPruneTests

namespace Erdos513.PeakCover
open PeakModelParameters
noncomputable section

variable {f : ℂ → ℂ}

/-- The weighted two-point exclusion for a peak configuration of the ninth class. -/
theorem weightedExclusion (hW : PeakWeighted.WeightedTailBound) (hf : Differentiable ℂ f)
    (K : LocalKnots f) (hP : Peak K) (hC : Class9 K) : PeakPrune.WeightedExclusion K := by
  intro hy hβ hu
  exact PeakWeighted.weighted_box_exclusion hW hf K hC.1 le_rfl (hP.capped1 hf) (by omega)
    ⟨hy,hβ⟩

/-- Lower radial bound: a nonnegative `x` with `x^8>1/2500` is at least `3/8`. -/
theorem three_eighths_le {x : ℝ} (hx : 0≤x) (h : 1/2500<x^8) : (3/8:ℝ)≤x := by
  by_contra hlt
  have h8 : x^8<(3/8:ℝ)^8 := pow_lt_pow_left₀ (not_le.mp hlt) hx (by norm_num)
  have hnum : (3/8:ℝ)^8<1/2500 := by norm_num
  linarith

/-- The parameters of the ninth model lie in its ambient box. -/
theorem nineAmbient (hW : PeakWeighted.WeightedTailBound) : NineAmbient := by
  intro g hg K hP hC
  obtain ⟨C,hC0,hcap⟩ := hP.cap
  obtain ⟨hsum,h2,-⟩ := hC
  have ha8 := PeakPrune.a_pow_eight K
  have hb8 := PeakPrune.b_pow_eight K
  have hy : 1/2500<PeakRadial.y K := PeakRadial.y_gt hg K hP.right hC0.le hcap
  have hβ : 1/2500<PeakRadial.β K := PeakRadial.β_gt hg K hP.left hC0 hcap
  have hmid := PeakPrune.middle_energy hg K (hP.capped0 hg)
  have hσ : 0≤((K.radius 0/K.radius 1)^K.gap 0)^2 := sq_nonneg _
  have hρ : 0≤((K.radius 1/K.radius 2)^K.gap 2)^2 := sq_nonneg _
  have hau : a K 8≤199/200 := by
    by_contra hlt
    have h8 : (199/200:ℝ)^8<PeakRadial.y K := by
      rw [← ha8]
      exact pow_lt_pow_left₀ (not_le.mp hlt) (by norm_num) (by norm_num)
    have hyd : PeakRadial.y K≤((K.radius 0/K.radius 1)^K.gap 0)^2 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (PeakRadial.ratio_left_pos K).le
        (PeakRadial.ratio_left_lt_one K).le (by omega)
    have hnum : (85459/50000:ℝ)^2-2<(199/200:ℝ)^8 := by norm_num
    linarith
  have hbu : b K 8≤199/200 := by
    by_contra hlt
    have h8 : (199/200:ℝ)^8<PeakRadial.β K := by
      rw [← hb8]
      exact pow_lt_pow_left₀ (not_le.mp hlt) (by norm_num) (by norm_num)
    have hβD : PeakRadial.β K≤(K.radius 1/K.radius 2)^K.gap 2 :=
      pow_le_pow_of_le_one (PeakRadial.ratio_right_pos K).le
        (PeakRadial.ratio_right_lt_one K).le hP.right.le
    have hsq : ((199/200:ℝ)^8)^2<((K.radius 1/K.radius 2)^K.gap 2)^2 :=
      pow_lt_pow_left₀ (lt_of_lt_of_le h8 hβD) (by norm_num) (by norm_num)
    have hnum : (85459/50000:ℝ)^2-2<((199/200:ℝ)^8)^2 := by norm_num
    linarith
  have hu : (1/46:ℝ)≤PeakModelNine.u K := by
    have hb := (PeakWeighted.bootstrap hW hg K hsum hC0 hcap).1
    have hE : (0:ℝ)<(K.gap 1:ℝ) := Nat.cast_pos.mpr (K.gap_pos 1)
    have hb' : (K.gap 1:ℝ)<46*(K.gap 0:ℝ) := by exact_mod_cast hb
    unfold PeakModelNine.u
    rw [le_div_iff₀ hE]
    linarith
  exact ⟨⟨three_eighths_le (a_pos K 8).le (ha8 ▸ hy),hau⟩,
    ⟨three_eighths_le (b_pos K 8).le (hb8 ▸ hβ),hbu⟩,hu⟩

end
end Erdos513.PeakCover
