/- Adapters from the per-box prune theorems of `PeakPrune` (energy boxes of
the eight integer tables; central-energy, radial and two-point boxes of the
ninth table) to the leaf statements of `PeakCover`. The hypotheses are stated
in exactly the generated shapes of `PeakPrune.Box.prune_<model>_<NNNNN>`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.3. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakCover

namespace Erdos513.PeakCover
open PeakModelParameters SurrogateSModels Certificates.RationalBoxCover
noncomputable section

/-- An energy box of a three-component model. -/
theorem excluded3_of_energy (μ : Three.Model) (lo hi : Fin 2 → ℚ)
    (h : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,
      K.gap 0*Three.height μ≤Three.ceilingH μ*K.gap 1 →
      K.gap 2*Three.height μ≤Three.ceilingG μ*K.gap 1 → K.Capped (171/100) →
      ¬(((lo 0:ℚ):ℝ)≤pointThree μ K 0 ∧ pointThree μ K 0≤((hi 0:ℚ):ℝ) ∧
        ((lo 1:ℚ):ℝ)≤pointThree μ K 1 ∧ pointThree μ K 1≤((hi 1:ℚ):ℝ))) :
    ∀ x,(box lo hi).Contains x → Excluded3 μ x := by
  intro x hx g hg K hP hC he
  subst he
  exact h hg K hC.ceilH hC.ceilG (hP.capped1 hg)
    (And.intro (hx 0).1 (And.intro (hx 0).2 (And.intro (hx 1).1 (hx 1).2)))

/-- An energy box of a coincident integer model. -/
theorem excluded2_of_energy (μ : Two.Model) (lo hi : Fin 3 → ℚ)
    (h : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,
      K.gap 0*Two.height μ=Two.ceiling μ*K.gap 1 → K.gap 0+K.gap 2=K.gap 1 →
      K.Capped (171/100) →
      ¬(∀ i,((lo i:ℚ):ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤((hi i:ℚ):ℝ))) :
    ∀ x,(box lo hi).Contains x → Excluded2 μ x := by
  intro x hx g hg K hP hC he
  subst he
  have hord : K.gap 0*Two.height μ=Two.ceiling μ*K.gap 1 := by
    have h1 : Two.ceiling μ=1 := by cases μ <;> rfl
    rw [h1,one_mul]
    exact hC.2
  exact h hg K hord hC.1 (hP.capped1 hg) hx

/-- A central-energy, radial or two-point box of the ninth model. -/
theorem excluded9_of_test (lo hi : Fin 4 → ℚ)
    (h : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,
      K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) →
      ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))) :
    ∀ x,(box lo hi).Contains x → Excluded9 x := by
  intro x hx g hg K hP hC he
  subst he
  exact h hg K hC.1 (hP.capped1 hg) hx

/-- A weighted two-point box of the ninth model: the per-box theorem needs a
statement `W K` about the configuration (the weighted exclusion), available
for every peak configuration of the ninth class. -/
theorem excluded9_of_weighted (W : ∀ {f : ℂ → ℂ},LocalKnots f → Prop) (lo hi : Fin 4 → ℚ)
    (hW : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K → W K)
    (h : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,
      K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) → W K →
      ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))) :
    ∀ x,(box lo hi).Contains x → Excluded9 x := by
  intro x hx g hg K hP hC he
  subst he
  exact h hg K hC.1 (hP.capped1 hg) (hW hg K hP hC) hx

end
end Erdos513.PeakCover
