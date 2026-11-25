/- Reversal symmetry of the local gap patterns.
The peak pattern `gap 0 < gap 1 > gap 2` is invariant under finite Taylor
reversal, so it may be excluded under either ordering of the two outer
gaps; the strict cap leaves room for the truncation.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Sections 5 and 9.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.LocalKnotsReversal

namespace Erdos513

namespace LocalKnotsReversal

theorem rev_zero : (0:Fin 3).rev=2 := by decide
theorem rev_one : (1:Fin 3).rev=1 := by decide
theorem rev_two : (2:Fin 3).rev=0 := by decide

end LocalKnotsReversal

/-- Reversal at a strict cap, with the three gaps and radii written out. -/
theorem LocalKnots.exists_reversed_gaps {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (K : LocalKnots f) {C D : ℝ} (hCD : C<D) (hK : K.Capped C) :
    ∃ (g : ℂ → ℂ) (_ : Differentiable ℂ g) (K' : LocalKnots g), K'.Capped D ∧
      (K'.gap 0=K.gap 2 ∧ K'.gap 1=K.gap 1 ∧ K'.gap 2=K.gap 0) ∧
      (K'.radius 0=(K.radius 2)⁻¹ ∧ K'.radius 1=(K.radius 1)⁻¹ ∧
        K'.radius 2=(K.radius 0)⁻¹) := by
  obtain ⟨g,hg,K',hcap,hgaps,hradii⟩ := K.exists_reversed hf hCD hK
  have e0 := hgaps 0
  have e1 := hgaps 1
  have e2 := hgaps 2
  have r0 := hradii 0
  have r1 := hradii 1
  have r2 := hradii 2
  rw [LocalKnotsReversal.rev_zero] at e0 r0
  rw [LocalKnotsReversal.rev_one] at e1 r1
  rw [LocalKnotsReversal.rev_two] at e2 r2
  exact ⟨g,hg,K',hcap,⟨e0,e1,e2⟩,r0,r1,r2⟩

/-- Reversal exchanges the two radial ratios `radius 0/radius 1` and
`radius 1/radius 2` together with the two outer gaps. -/
theorem LocalKnots.exists_reversed_ratios {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (K : LocalKnots f) {C D : ℝ} (hCD : C<D) (hK : K.Capped C) :
    ∃ (g : ℂ → ℂ) (_ : Differentiable ℂ g) (K' : LocalKnots g), K'.Capped D ∧
      (K'.gap 0=K.gap 2 ∧ K'.gap 1=K.gap 1 ∧ K'.gap 2=K.gap 0) ∧
      K'.radius 0/K'.radius 1=K.radius 1/K.radius 2 ∧
      K'.radius 1/K'.radius 2=K.radius 0/K.radius 1 := by
  obtain ⟨g,hg,K',hcap,hgaps,r0,r1,r2⟩ := K.exists_reversed_gaps hf hCD hK
  refine ⟨g,hg,K',hcap,hgaps,?_,?_⟩
  · rw [r0,r1,inv_div_inv]
  · rw [r1,r2,inv_div_inv]

/-- Generic transfer: a gap pattern excluded at the cap `D` is excluded in the
reversed order at every strictly smaller cap. -/
theorem LocalKnots.not_reversed_pattern {P : ℕ → ℕ → ℕ → Prop} {D : ℝ}
    (h : ∀ (g : ℂ → ℂ), Differentiable ℂ g → ∀ K' : LocalKnots g, K'.Capped D →
      ¬P (K'.gap 0) (K'.gap 1) (K'.gap 2))
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ} (hCD : C<D)
    (hK : K.Capped C) : ¬P (K.gap 2) (K.gap 1) (K.gap 0) := by
  obtain ⟨g,hg,K',hcap,⟨e0,e1,e2⟩,-⟩ := K.exists_reversed_gaps hf hCD hK
  have h' := h g hg K' hcap
  rwa [e0,e1,e2] at h'

/-- The same transfer when the pattern is excluded at all caps strictly below
`D`: the reversed pattern is then excluded under the same strict caps. -/
theorem LocalKnots.not_reversed_pattern_of_strict {P : ℕ → ℕ → ℕ → Prop} {D : ℝ}
    (h : ∀ (g : ℂ → ℂ), Differentiable ℂ g → ∀ (K' : LocalKnots g) (C' : ℝ), C'<D →
      K'.Capped C' → ¬P (K'.gap 0) (K'.gap 1) (K'.gap 2))
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ} (hCD : C<D)
    (hK : K.Capped C) : ¬P (K.gap 2) (K.gap 1) (K.gap 0) :=
  LocalKnots.not_reversed_pattern (D:=(C+D)/2)
    (fun g hg K' hcap => h g hg K' ((C+D)/2) (by linarith) hcap) hf K (by linarith) hK

/-- The peak exclusion may be proved under the ordering `gap 0 ≤ gap 2`. -/
theorem peakExclusion_of_first_le_last
    (h : ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ (K : LocalKnots f) (C : ℝ),
      C<85459/50000 → K.Capped C → K.gap 0≤K.gap 2 →
        ¬(K.gap 0<K.gap 1 ∧ K.gap 2<K.gap 1)) : PeakExclusion := by
  intro f hf K C hC hK hgap
  rcases le_or_gt (K.gap 0) (K.gap 2) with hle | hlt
  · exact h f hf K C hC hK hle hgap
  · obtain ⟨g,hg,K',hcap,⟨e0,e1,e2⟩,-⟩ :=
      K.exists_reversed_gaps hf (show C<(C+85459/50000)/2 by linarith) hK
    refine h g hg K' ((C+85459/50000)/2) (by linarith) hcap ?_ ?_
    · rw [e0,e2]
      exact hlt.le
    · rw [e0,e1,e2]
      exact ⟨hgap.2,hgap.1⟩

/-- The peak exclusion may be proved under the ordering `gap 2 ≤ gap 0`. -/
theorem peakExclusion_of_last_le_first
    (h : ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ (K : LocalKnots f) (C : ℝ),
      C<85459/50000 → K.Capped C → K.gap 2≤K.gap 0 →
        ¬(K.gap 0<K.gap 1 ∧ K.gap 2<K.gap 1)) : PeakExclusion := by
  intro f hf K C hC hK hgap
  rcases le_or_gt (K.gap 2) (K.gap 0) with hle | hlt
  · exact h f hf K C hC hK hle hgap
  · obtain ⟨g,hg,K',hcap,⟨e0,e1,e2⟩,-⟩ :=
      K.exists_reversed_gaps hf (show C<(C+85459/50000)/2 by linarith) hK
    refine h g hg K' ((C+85459/50000)/2) (by linarith) hcap ?_ ?_
    · rw [e0,e2]
      exact hlt.le
    · rw [e0,e1,e2]
      exact ⟨hgap.2,hgap.1⟩

end Erdos513
