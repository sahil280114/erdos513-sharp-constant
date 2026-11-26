/- The known-test prune of Section 10: the single-knot inequality at the
middle knot for the test vector `X+z+ξz², Yz³`, valid for every capped
equal-gap/drop configuration and all `0≤X≤a^h`, `0≤Y≤b^r`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10 (tex 570-575). Reused Lean foundations:
Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropPruneMean
import Erdos513.DropPruneEnergy

namespace Erdos513.DropPrune
open SurrogateDModels DropParameters SurrogateCoefficientMean
noncomputable section

variable {f : ℂ → ℂ}

/-- Known test with the phase written as `Re ξ`, for an arbitrary cap `C`. -/
theorem known_test_xi (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) {C : ℝ} (hC : 0≤C) (hcap : K.Capped C) {X Y : ℝ}
    (hX0 : 0≤X) (hX : X≤(a K)^height (model K)) (hY0 : 0≤Y)
    (hY : Y≤(b K)^ceiling (model K)) :
    knownN X Y≤C*knownBound (eta (model K)) X Y (xi K).re := by
  haveI : NeZero (K.gap 1) := ⟨(K.gap_pos 1).ne'⟩
  have hp := pairing_le hf K hd (sampleNorm (model K)) (cyclicCap_residues K hE) hcap X Y
  have hv := value_testVector_le K (model K) hX0 hY0
  have hA : X≤(K.radius 0/K.radius 1)^K.gap 1 := by
    rw [←a_pow_height]
    exact hX
  have hB : Y≤(K.radius 1/K.radius 2)^K.gap 2 := hY.trans (b_pow_ceiling_le K hE)
  have h1 : knownN X Y≤
      X*(K.radius 0/K.radius 1)^K.gap 1+2+Y*(K.radius 1/K.radius 2)^K.gap 2 := by
    unfold knownN
    nlinarith [mul_le_mul_of_nonneg_left hA hX0,mul_le_mul_of_nonneg_left hB hY0]
  exact h1.trans (hp.trans (mul_le_mul_of_nonneg_left hv hC))

/-- Known test (deliverable 2): for `0≤X≤a^h`, `0≤Y≤b^r`, with `N=2+X²+Y²`,
`M=(2+X)²+Y²`, `V=2(1+2X²+2X cos(πt))` and `η=0,1/5,1/4`,
`N≤C₀(√N-V/(2√N(√M+√N)²)-η(2+X²)Y²/M^{3/2})`. -/
theorem known_test (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) {X Y : ℝ}
    (hX0 : 0≤X) (hX : X≤(a K)^height (model K)) (hY0 : 0≤Y)
    (hY : Y≤(b K)^ceiling (model K)) :
    knownN X Y≤(85459/50000)*knownBound (eta (model K)) X Y (Real.cos (Real.pi*t K)) := by
  rw [cos_t]
  exact known_test_xi hf K hd hE (by norm_num) hcap hX0 hX hY0 hY

/-- The same statement with every abbreviation unfolded. -/
theorem known_test_explicit (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hd : K.gap 0=K.gap 1) (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000))
    {X Y : ℝ} (hX0 : 0≤X) (hX : X≤(a K)^height (model K)) (hY0 : 0≤Y)
    (hY : Y≤(b K)^ceiling (model K)) :
    2+X^2+Y^2≤(85459/50000)*(Real.sqrt (2+X^2+Y^2)-
      2*(1+2*X^2+2*X*Real.cos (Real.pi*t K))/
        (2*Real.sqrt (2+X^2+Y^2)*(Real.sqrt ((2+X)^2+Y^2)+Real.sqrt (2+X^2+Y^2))^2)-
      (eta (model K):ℝ)*(2+X^2)*Y^2/(((2+X)^2+Y^2)*Real.sqrt ((2+X)^2+Y^2))) :=
  known_test hf K hd hE hcap hX0 hX hY0 hY

end
end Erdos513.DropPrune
