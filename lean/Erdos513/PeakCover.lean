/- Assembly of the Section 9 exclusion from box-by-box facts.
For each Table S model a parameter point is "excluded" if no strict peak
configuration in the class of that model has it as its parameter point.
Comparison boxes exclude their points by the model inequality, prune boxes by
the single-knot tests; reflection boxes are kept as the alternative "first
radial parameter greater than the second" and removed later by finite
reversal. A recursive binary partition of the ambient box propagates the
resulting statement to its root.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakModelExclusion
import Erdos513.LocalKnotsReversalSymmetry
import Erdos513.Certificates.RationalBoxCover

namespace Erdos513.PeakCover
open SurrogateFourierDuality PeakModelParameters SurrogateSModels Certificates.RationalBoxCover
noncomputable section

/-! ### Peak configurations and the classes of the nine models -/

/-- A strict peak of the three gaps under a cap strictly below `C_0`. -/
structure Peak {f : ℂ → ℂ} (K : LocalKnots f) : Prop where
  cap : ∃ C : ℝ,C<85459/50000 ∧ K.Capped C
  left : K.gap 0<K.gap 1
  right : K.gap 2<K.gap 1

theorem Peak.capped0 {f : ℂ → ℂ} {K : LocalKnots f} (h : Peak K) (hf : Differentiable ℂ f) :
    K.Capped (85459/50000) := by
  obtain ⟨C,hC,hcap⟩ := h.cap
  exact hcap.mono hf hC.le

theorem Peak.capped1 {f : ℂ → ℂ} {K : LocalKnots f} (h : Peak K) (hf : Differentiable ℂ f) :
    K.Capped (171/100) := by
  obtain ⟨C,hC,hcap⟩ := h.cap
  exact hcap.mono hf (hC.le.trans (by norm_num))

/-- Base frequencies of the classes in the coordinate order of `μ`, for gaps
`d,E,D`: `F ↦ -9E`, `H ↦ -9E-d`, `G ↦ -9E+E+D`. For a configuration this is
`PeakModelThree.residues`. -/
def gapResidues (μ : Three.Model) (E d D : ℕ) (i : Fin 3) : ℤ :=
  if Three.cls μ i=0 then -9*(E:ℤ) else if Three.cls μ i=1 then -9*(E:ℤ)-(d:ℤ)
  else -9*(E:ℤ)+(E:ℤ)+(D:ℤ)

theorem residues_eq {f : ℂ → ℂ} (μ : Three.Model) (K : LocalKnots f) :
    PeakModelThree.residues μ K=gapResidues μ (K.gap 1) (K.gap 0) (K.gap 2) := rfl

/-- The hypotheses of the inequality of the three-component model `μ` for the
gaps `d,E,D` (left, middle, right): not coincident, the cyclic cap of the
model's norm on its residue classes modulo `E`, and the two ceilings. -/
structure GapClass3 (μ : Three.Model) (E d D : ℕ) [NeZero E] : Prop where
  ne : d+D≠E
  cyc : CyclicCap (D:=E) (Three.sampleNorm μ) (gapResidues μ E d D)
  ceilH : d*Three.height μ≤Three.ceilingH μ*E
  ceilG : D*Three.height μ≤Three.ceilingG μ*E

/-- The class of a three-component model. -/
def Class3 {f : ℂ → ℂ} (μ : Three.Model) (K : LocalKnots f) : Prop :=
  GapClass3 μ (K.gap 1) (K.gap 0) (K.gap 2)

/-- The class of a coincident integer model: `d+D=E` and `2d=E` resp. `3d=E`. -/
def Class2 {f : ℂ → ℂ} (μ : Two.Model) (K : LocalKnots f) : Prop :=
  K.gap 0+K.gap 2=K.gap 1 ∧ K.gap 0*Two.height μ=K.gap 1

/-- The class of the ninth model: `d+D=E`, oriented so that `2d<E`, order at least four. -/
def Class9 {f : ℂ → ℂ} (K : LocalKnots f) : Prop :=
  K.gap 0+K.gap 2=K.gap 1 ∧ 2*K.gap 0<K.gap 1 ∧ 3*K.gap 0≠K.gap 1

/-! ### Excluded parameter points -/

/-- Parameter point `(a,b)` of a three-component model. -/
def point3 {f : ℂ → ℂ} (μ : Three.Model) (K : LocalKnots f) : Fin 2 → ℝ :=
  ![a K (Three.height μ),b K (Three.height μ)]

/-- No peak configuration in the class of `μ` has parameter point `x`. -/
def Excluded3 (μ : Three.Model) (x : Fin 2 → ℝ) : Prop :=
  ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class3 μ K → point3 μ K≠x

def Excluded2 (μ : Two.Model) (x : Fin 3 → ℝ) : Prop :=
  ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class2 μ K → pointTwo μ K≠x

def Excluded9 (x : Fin 4 → ℝ) : Prop :=
  ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
    PeakModelNine.point K≠x

/-- The three-component models whose class is invariant under reversal; only
their tables contain reflection boxes. -/
def symmetric : Three.Model → Bool
  | .euclidean => true | .apMiddleF => true | .allPairs => true | .twoEdgesF => true
  | .apMiddleH => false | .twoEdgesG => false

/-- Statement carried by the partition tree of a three-component model. -/
def Tree3 (μ : Three.Model) (x : Fin 2 → ℝ) : Prop :=
  Excluded3 μ x ∨ (symmetric μ=true ∧ x 1<x 0)

/-- Statement carried by the partition tree of a coincident integer model. -/
def Tree2 (μ : Two.Model) (x : Fin 3 → ℝ) : Prop :=
  Excluded2 μ x ∨ (μ=.order2 ∧ x 1<x 0)

/-- The box with the given rational corners. -/
def box {n : ℕ} (lo hi : Fin n → ℚ) : Box n := ⟨lo,hi⟩

/-- The closed unit cube. -/
def unitBox (n : ℕ) : Box n := ⟨fun _ => 0,fun _ => 1⟩

/-- The ambient box of the ninth model in `(a,b,u,t)`. -/
def nineBox : Box 4 := ⟨![3/8,3/8,1/46,0],![199/200,199/200,1/2,1]⟩

/-! ### Leaves: three-component models -/

/-- A comparison box: some raw row has positive margin at each of its points. -/
theorem tree3_of_margin (μ : Three.Model) (lo hi : Fin 2 → ℚ)
    (h : ∀ p : Fin 3 → ℝ,(lo 0:ℝ)≤p 0 → p 0≤(hi 0:ℝ) → (lo 1:ℝ)≤p 1 → p 1≤(hi 1:ℝ) →
      ∃ raw : Fin 3 → Three.Index → ℂ,0<Three.complexMargin μ raw p) :
    ∀ x,(box lo hi).Contains x → Tree3 μ x := by
  intro x hx
  refine Or.inl ?_
  intro g hg K hP hC he
  subst he
  have h0 := hx 0
  have h1 := hx 1
  exact PeakModelExclusion.three_excludes μ
    {p | (lo 0:ℝ)≤p 0 ∧ p 0≤(hi 0:ℝ) ∧ (lo 1:ℝ)≤p 1 ∧ p 1≤(hi 1:ℝ)}
    (fun p hp => h p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2) hg K hC.cyc hC.ceilH hC.ceilG
    (hP.capped1 hg) (And.intro h0.1 (And.intro h0.2 (And.intro h1.1 h1.2)))

/-- A prune box: a single-knot test rules out every configuration in it. -/
theorem excluded3_of_prune (μ : Three.Model) (lo hi : Fin 2 → ℚ)
    (h : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class3 μ K →
      ¬(∀ i,(lo i:ℝ)≤point3 μ K i ∧ point3 μ K i≤(hi i:ℝ))) :
    ∀ x,(box lo hi).Contains x → Excluded3 μ x := by
  intro x hx g hg K hP hC he
  exact h hg K hP hC (he ▸ hx)

theorem tree3_of_excluded (μ : Three.Model) (lo hi : Fin 2 → ℚ)
    (h : ∀ x,(box lo hi).Contains x → Excluded3 μ x) : ∀ x,(box lo hi).Contains x → Tree3 μ x :=
  fun x hx => Or.inl (h x hx)

/-- A reflection box of a symmetric model: `b_hi<a_lo`. -/
theorem tree3_of_reflection (μ : Three.Model) (lo hi : Fin 2 → ℚ) (hs : symmetric μ=true)
    (h : hi 1<lo 0) : ∀ x,(box lo hi).Contains x → Tree3 μ x := by
  intro x hx
  have h' : ((hi 1:ℚ):ℝ)<((lo 0:ℚ):ℝ) := by exact_mod_cast h
  exact Or.inr ⟨hs,lt_of_le_of_lt (hx 1).2 (lt_of_lt_of_le h' (hx 0).1)⟩

/-! ### Leaves: coincident orders two and three -/

theorem tree2_of_margin (μ : Two.Model) (lo hi : Fin 3 → ℚ)
    (h : ∀ p : Fin 3 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
      ∃ raw : Fin 3 → Two.Index → ℂ,0<Two.complexMargin μ raw p) :
    ∀ x,(box lo hi).Contains x → Tree2 μ x := by
  intro x hx
  refine Or.inl ?_
  intro g hg K hP hC he
  subst he
  cases μ
  · exact PeakModelExclusion.order2_excludes {p | ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)}
      (fun p hp => h p hp) hg K hC.2 hC.1 (hP.capped1 hg) hx
  · exact PeakModelExclusion.order3_excludes {p | ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)}
      (fun p hp => h p hp) hg K hC.2 hC.1 (hP.capped1 hg) hx

theorem excluded2_of_prune (μ : Two.Model) (lo hi : Fin 3 → ℚ)
    (h : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class2 μ K →
      ¬(∀ i,(lo i:ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤(hi i:ℝ))) :
    ∀ x,(box lo hi).Contains x → Excluded2 μ x := by
  intro x hx g hg K hP hC he
  exact h hg K hP hC (he ▸ hx)

theorem tree2_of_excluded (μ : Two.Model) (lo hi : Fin 3 → ℚ)
    (h : ∀ x,(box lo hi).Contains x → Excluded2 μ x) : ∀ x,(box lo hi).Contains x → Tree2 μ x :=
  fun x hx => Or.inl (h x hx)

/-- A reflection box of coincident order two: `b_hi<a_lo`. -/
theorem tree2_of_reflection (lo hi : Fin 3 → ℚ) (h : hi 1<lo 0) :
    ∀ x,(box lo hi).Contains x → Tree2 .order2 x := by
  intro x hx
  have h' : ((hi 1:ℚ):ℝ)<((lo 0:ℚ):ℝ) := by exact_mod_cast h
  exact Or.inr ⟨rfl,lt_of_le_of_lt (hx 1).2 (lt_of_lt_of_le h' (hx 0).1)⟩

/-! ### Leaves: the ninth model -/

theorem excluded9_of_margin (lo hi : Fin 4 → ℚ)
    (h : ∀ p : Fin 4 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
      ∃ raw : Fin 3 → SurrogateS9Model.Index → ℂ,0<SurrogateS9Model.complexMargin9 raw p) :
    ∀ x,(box lo hi).Contains x → Excluded9 x := by
  intro x hx g hg K hP hC he
  subst he
  exact PeakModelExclusion.order4up_excludes {p | ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)}
    (fun p hp => h p hp) hg K (PeakModelCaps.four_le_order K hC.2.1 hC.2.2) hC.1
    (hP.capped1 hg) hx

theorem excluded9_of_prune (lo hi : Fin 4 → ℚ)
    (h : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
      ¬(∀ i,(lo i:ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤(hi i:ℝ))) :
    ∀ x,(box lo hi).Contains x → Excluded9 x := by
  intro x hx g hg K hP hC he
  exact h hg K hP hC (he ▸ hx)

/-! ### Nodes of the partition tree, in any dimension and for any statement -/

/-- A split node. -/
theorem split {n : ℕ} {P : (Fin n → ℝ) → Prop} (b bl bu : Box n) (i : Fin n) (cut : ℚ)
    (hl : subsetCheck (lowerBox b i cut) bl=true) (hu : subsetCheck (upperBox b i cut) bu=true)
    (el : ∀ x,bl.Contains x → P x) (eu : ∀ x,bu.Contains x → P x) :
    ∀ x,b.Contains x → P x := by
  intro x hx
  rcases split_cover hx i cut with h|h
  · exact el x (subset_check_sound hl h)
  · exact eu x (subset_check_sound hu h)

/-- Passing to a box contained in a covered one (used at the root). -/
theorem of_subset {n : ℕ} {P : (Fin n → ℝ) → Prop} (a b : Box n) (h : subsetCheck a b=true)
    (hb : ∀ x,b.Contains x → P x) : ∀ x,a.Contains x → P x :=
  fun x hx => hb x (subset_check_sound h hx)

end
end Erdos513.PeakCover
