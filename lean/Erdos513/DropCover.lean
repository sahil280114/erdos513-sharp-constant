/- Assembly of the Section 10 exclusion from box-by-box facts.
A parameter point is "excluded" for a model if no equal-gap drop configuration
of that model has it as its parameter point. Comparison boxes exclude their
points by the model inequality, prune boxes by the single-knot tests, and a
recursive binary partition of the unit cube propagates exclusion to its root.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 10.
Prepared with AI assistance. -/
import Erdos513.DropModelExclusion
import Erdos513.Certificates.RationalBoxCover

namespace Erdos513.DropCover
open DropParameters SurrogateDModels Certificates.RationalBoxCover
noncomputable section

/-- No capped equal-gap drop configuration of model `m` has parameter point `x`. -/
def Excluded (m : Model) (x : Fin 3 → ℝ) : Prop :=
  ∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f, K.gap 0=K.gap 1 →
    K.gap 2<K.gap 1 → K.Capped (85459/50000) → model K=m → point K≠x

/-- The box with the given rational corners. -/
def box (lo hi : Fin 3 → ℚ) : Box 3 := ⟨lo,hi⟩

/-- A comparison box: some raw row has positive margin at each of its points. -/
theorem excluded_of_margin (m : Model) (lo hi : Fin 3 → ℚ)
    (h : ∀ p : Fin 3 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
      ∃ raw : Fin 3 → Index → ℂ,0<complexMargin m raw p) :
    ∀ x,(box lo hi).Contains x → Excluded m x := by
  intro x hx f hf K h01 h21 hcap hm he
  have hmem := DropModelMargin.margin_excludes m {p | ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)}
    (fun p hp => h p hp) hf K h01 h21 hcap hm
  exact hmem (he ▸ hx)

/-- A prune box: the single-knot tests rule out every configuration in it. -/
theorem excluded_of_prune (m : Model) (lo hi : Fin 3 → ℚ)
    (h : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,K.gap 0=K.gap 1 →
      K.gap 2<K.gap 1 → K.Capped (85459/50000) → model K=m →
      ¬(∀ i,(lo i:ℝ)≤point K i ∧ point K i≤(hi i:ℝ))) :
    ∀ x,(box lo hi).Contains x → Excluded m x := by
  intro x hx f hf K h01 h21 hcap hm he
  exact h hf K h01 h21 hcap hm (he ▸ hx)

/-- A split node of the partition tree. -/
theorem excluded_split (m : Model) (b bl bu : Box 3) (i : Fin 3) (cut : ℚ)
    (hl : subsetCheck (lowerBox b i cut) bl=true) (hu : subsetCheck (upperBox b i cut) bu=true)
    (el : ∀ x,bl.Contains x → Excluded m x) (eu : ∀ x,bu.Contains x → Excluded m x) :
    ∀ x,b.Contains x → Excluded m x := by
  intro x hx
  rcases split_cover hx i cut with h|h
  · exact el x (subset_check_sound hl h)
  · exact eu x (subset_check_sound hu h)

/-- The closed unit cube. -/
def unitBox : Box 3 := ⟨fun _ => 0,fun _ => 1⟩

/-- The root box of a generated cover is the unit cube. -/
theorem excluded_unit (m : Model)
    (h : ∀ x,(box ![0,0,0] ![1,1,1]).Contains x → Excluded m x) :
    ∀ x,unitBox.Contains x → Excluded m x := by
  intro x hx
  apply h x
  intro i
  have hi := hx i
  fin_cases i <;> simpa [unitBox,box] using hi

/-- If the whole unit cube is excluded for `m`, no drop configuration has model `m`. -/
theorem no_configuration (m : Model) (h : ∀ x,unitBox.Contains x → Excluded m x)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f) (h01 : K.gap 0=K.gap 1)
    (h21 : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (hm : model K=m) : False := by
  have hx : unitBox.Contains (point K) := by
    intro i
    have hp := DropModelParameters.point_mem K i
    simpa [unitBox] using hp
  exact h (point K) hx hf K h01 h21 hcap hm rfl

/-- The Section 10 exclusion from the three model covers. -/
theorem dropExclusion_of_covers
    (h2 : ∀ x,unitBox.Contains x → Excluded .order2 x)
    (h3 : ∀ x,unitBox.Contains x → Excluded .orders3to5 x)
    (h6 : ∀ x,unitBox.Contains x → Excluded .order6up x) : DropExclusion := by
  intro f hf K hcap hgap
  cases hm : model K
  · exact no_configuration .order2 h2 hf K hgap.1 hgap.2 hcap hm
  · exact no_configuration .orders3to5 h3 hf K hgap.1 hgap.2 hcap hm
  · exact no_configuration .order6up h6 hf K hgap.1 hgap.2 hcap hm

end
end Erdos513.DropCover
