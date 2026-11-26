/- The energy prune of Section 10: four-coefficient Parseval at the middle
knot gives `a^{2h}+b^{2r}≤C₀²-2` for every capped equal-gap/drop configuration.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10 (tex 570). Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropPruneMiddle

namespace Erdos513.DropPrune
open SurrogateDModels DropParameters SurrogateCoefficientMean
noncomputable section

variable {f : ℂ → ℂ}

/-- Parseval at the middle knot for the four tied coefficients, for any cap
`C`: `(r₀/r₁)^{2d}+2+(r₁/r₂)^{2E}≤C²`. -/
theorem middle_energy (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) {C : ℝ} (hC : 0≤C) (hcap : K.Capped C) :
    ((K.radius 0/K.radius 1)^K.gap 1)^2+2+((K.radius 1/K.radius 2)^K.gap 2)^2≤C^2 := by
  haveI : NeZero (K.gap 1) := ⟨(K.gap_pos 1).ne'⟩
  generalize hA : (K.radius 0/K.radius 1)^K.gap 1=A
  generalize hB : (K.radius 1/K.radius 2)^K.gap 2=B
  have hp := pairing_le hf K hd (sampleNorm (model K)) (cyclicCap_residues K hE) hcap A B
  rw [hA,hB] at hp
  have hv := value_le_norm (sampleNorm (model K)) (testVector K A B)
  have hn := norm_testVector_sq K A B
  have hn0 := norm_nonneg (testVector K A B)
  generalize ‖testVector K A B‖=n at hv hn hn0
  have h1 : A*A+2+B*B≤C*n := hp.trans (mul_le_mul_of_nonneg_left hv hC)
  have hn2 : n*n≤C*n := by nlinarith
  have hnpos : 0<n := by
    rcases eq_or_lt_of_le hn0 with h|h
    · rw [←h] at hn
      nlinarith [sq_nonneg A,sq_nonneg B]
    · exact h
  have hnC : n≤C := le_of_mul_le_mul_right hn2 hnpos
  have h2 := pow_le_pow_left₀ hn0 hnC 2
  linarith

/-- Energy prune (deliverable 1): `a^{2h}+b^{2r}≤C₀²-2`. -/
theorem energy (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) :
    (a K)^(2*height (model K))+(b K)^(2*ceiling (model K))≤(85459/50000)^2-2 := by
  have h := middle_energy hf K hd hE (by norm_num) hcap
  have ha : (a K)^(2*height (model K))=((K.radius 0/K.radius 1)^K.gap 1)^2 := by
    rw [pow_mul',a_pow_height]
  have hb : (b K)^(2*ceiling (model K))≤((K.radius 1/K.radius 2)^K.gap 2)^2 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ (pow_nonneg (b_pos K).le _) (b_pow_ceiling_le K hE) 2
  linarith

end
end Erdos513.DropPrune
