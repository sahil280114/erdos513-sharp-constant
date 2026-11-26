/- Per-model form of the Section 9 exclusion: once the table of a model is
covered (statement `Tree3`, `Tree2` or `Excluded9` at every point of the
ambient box), no strict peak configuration lies in the class of that model.
The alternative "first radial parameter greater than the second" left by the
reflection boxes of the symmetric models is removed here by finite reversal,
which exchanges the two radial parameters and the two outer gaps.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakCover

namespace Erdos513.PeakCover
open SurrogateFourierDuality PeakModelParameters SurrogateSModels Certificates.RationalBoxCover
noncomputable section

variable {f : ℂ → ℂ}

/-! ### Reversal -/

/-- Finite reversal of a peak configuration is a peak configuration with the
outer gaps and the two radial parameters exchanged. -/
theorem Peak.reversed (hf : Differentiable ℂ f) {K : LocalKnots f} (hP : Peak K) :
    ∃ (g : ℂ → ℂ) (_ : Differentiable ℂ g) (K' : LocalKnots g),Peak K' ∧
      (K'.gap 0=K.gap 2 ∧ K'.gap 1=K.gap 1 ∧ K'.gap 2=K.gap 0) ∧
      ∀ h : ℕ,a K' h=b K h ∧ b K' h=a K h := by
  obtain ⟨C,hC,hcap⟩ := hP.cap
  obtain ⟨g,hg,K',hcap',⟨e0,e1,e2⟩,r0,r1⟩ :=
    K.exists_reversed_ratios hf (show C<(C+85459/50000)/2 by linarith) hcap
  refine ⟨g,hg,K',⟨⟨_,by linarith,hcap'⟩,?_,?_⟩,⟨e0,e1,e2⟩,fun h => ⟨?_,?_⟩⟩
  · rw [e0,e1]
    exact hP.right
  · rw [e2,e1]
    exact hP.left
  · show (K'.radius 0/K'.radius 1)^((K'.gap 1:ℝ)/(h:ℝ))=
      (K.radius 1/K.radius 2)^((K.gap 1:ℝ)/(h:ℝ))
    rw [r0,e1]
  · show (K'.radius 1/K'.radius 2)^((K'.gap 1:ℝ)/(h:ℝ))=
      (K.radius 0/K.radius 1)^((K.gap 1:ℝ)/(h:ℝ))
    rw [r1,e1]

theorem GapClass3.congr {μ : Three.Model} {E d D E' d' D' : ℕ} [NeZero E] [NeZero E']
    (h : GapClass3 μ E d D) (hE : E'=E) (hd : d'=d) (hD : D'=D) : GapClass3 μ E' d' D' := by
  subst hE hd hD
  exact h

/-! ### The three-component models -/

theorem point3_mem (μ : Three.Model) (K : LocalKnots f) : (unitBox 2).Contains (point3 μ K) := by
  have h : ∀ i : Fin 2,
      ![a K (Three.height μ),b K (Three.height μ)] i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨(a_pos K _).le,a_le_one K _⟩
    · exact ⟨(b_pos K _).le,b_le_one K _⟩
  intro i
  have hi : point3 μ K i ∈ Set.Icc (0:ℝ) 1 := h i
  simpa [unitBox] using hi

/-- No peak configuration lies in the class of a three-component model whose
table is covered. For a symmetric model the reflection boxes are removed by
reversal, which needs the class in the reversed orientation as well. -/
theorem no_peak3 (μ : Three.Model) (hc : ∀ x,(unitBox 2).Contains x → Tree3 μ x)
    (hf : Differentiable ℂ f) (K : LocalKnots f) (hP : Peak K) (hC : Class3 μ K)
    (hrev : symmetric μ=true → GapClass3 μ (K.gap 1) (K.gap 2) (K.gap 0)) : False := by
  rcases hc _ (point3_mem μ K) with h|⟨hs,hlt⟩
  · exact h hf K hP hC rfl
  · obtain ⟨g,hg,K',hP',⟨e0,e1,e2⟩,hab⟩ := hP.reversed hf
    have hC' : Class3 μ K' := (hrev hs).congr e1 e0 e2
    rcases hc _ (point3_mem μ K') with h|⟨-,hlt'⟩
    · exact h hg K' hP' hC' rfl
    · have h1 : point3 μ K' 1=point3 μ K 0 := (hab _).2
      have h0 : point3 μ K' 0=point3 μ K 1 := (hab _).1
      rw [h1,h0] at hlt'
      exact lt_asymm hlt hlt'

/-! ### Coincident orders two and three -/

theorem pointTwo_contains (μ : Two.Model) (K : LocalKnots f) :
    (unitBox 3).Contains (pointTwo μ K) := by
  intro i
  have hi := pointTwo_mem μ K i
  simpa [unitBox] using hi

/-- No peak configuration lies in the class of a coincident integer model whose
table is covered. -/
theorem no_peak2 (μ : Two.Model) (hc : ∀ x,(unitBox 3).Contains x → Tree2 μ x)
    (hf : Differentiable ℂ f) (K : LocalKnots f) (hP : Peak K) (hC : Class2 μ K) : False := by
  rcases hc _ (pointTwo_contains μ K) with h|⟨hμ,hlt⟩
  · exact h hf K hP hC rfl
  · subst hμ
    obtain ⟨g,hg,K',hP',⟨e0,e1,e2⟩,hab⟩ := hP.reversed hf
    obtain ⟨hsum,hord⟩ := hC
    have hord' : K.gap 0*2=K.gap 1 := hord
    have hC' : Class2 .order2 K' := by
      show K'.gap 0+K'.gap 2=K'.gap 1 ∧ K'.gap 0*2=K'.gap 1
      constructor <;> omega
    rcases hc _ (pointTwo_contains .order2 K') with h|⟨-,hlt'⟩
    · exact h hg K' hP' hC' rfl
    · have h1 : pointTwo .order2 K' 1=pointTwo .order2 K 0 := (hab _).2
      have h0 : pointTwo .order2 K' 0=pointTwo .order2 K 1 := (hab _).1
      rw [h1,h0] at hlt'
      exact lt_asymm hlt hlt'

/-! ### The ninth model -/

/-- The facts that place the parameters of the ninth model in its ambient box,
beyond `u≤1/2` and `0≤t≤1`: the radial bounds `3/8≤a,b≤199/200` (plateau
bounds and outer Parseval) and the bootstrap `u≥1/46`. -/
def NineAmbient : Prop :=
  ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
    ((3/8:ℝ)≤a K 8 ∧ a K 8≤199/200) ∧ ((3/8:ℝ)≤b K 8 ∧ b K 8≤199/200) ∧
      (1/46:ℝ)≤PeakModelNine.u K

theorem contains4 (lo hi : Fin 4 → ℚ) (x : Fin 4 → ℝ)
    (h0 : (lo 0:ℝ)≤x 0 ∧ x 0≤(hi 0:ℝ)) (h1 : (lo 1:ℝ)≤x 1 ∧ x 1≤(hi 1:ℝ))
    (h2 : (lo 2:ℝ)≤x 2 ∧ x 2≤(hi 2:ℝ)) (h3 : (lo 3:ℝ)≤x 3 ∧ x 3≤(hi 3:ℝ)) :
    (box lo hi).Contains x := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- No peak configuration lies in the class of the ninth model once its table
is covered and its parameters are known to lie in the ambient box. -/
theorem no_peak9 (hc : ∀ x,nineBox.Contains x → Excluded9 x) (hamb : NineAmbient)
    (hf : Differentiable ℂ f) (K : LocalKnots f) (hP : Peak K) (hC : Class9 K) : False := by
  obtain ⟨⟨ha0,ha1⟩,⟨hb0,hb1⟩,hu⟩ := hamb hf K hP hC
  have hu' := PeakModelNine.u_le_half K hC.2.1.le
  have ht := t_mem K
  have e38 : ((3/8:ℚ):ℝ)=3/8 := by norm_num
  have e199 : ((199/200:ℚ):ℝ)=199/200 := by norm_num
  have e46 : ((1/46:ℚ):ℝ)=1/46 := by norm_num
  have e12 : ((1/2:ℚ):ℝ)=1/2 := by norm_num
  have c0 : ((3/8:ℚ):ℝ)≤a K 8 ∧ a K 8≤((199/200:ℚ):ℝ) := by
    rw [e38,e199]
    exact ⟨ha0,ha1⟩
  have c1 : ((3/8:ℚ):ℝ)≤b K 8 ∧ b K 8≤((199/200:ℚ):ℝ) := by
    rw [e38,e199]
    exact ⟨hb0,hb1⟩
  have c2 : ((1/46:ℚ):ℝ)≤PeakModelNine.u K ∧ PeakModelNine.u K≤((1/2:ℚ):ℝ) := by
    rw [e46,e12]
    exact ⟨hu,hu'⟩
  have c3 : ((0:ℚ):ℝ)≤t K ∧ t K≤((1:ℚ):ℝ) := ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩
  have hx : nineBox.Contains (PeakModelNine.point K) :=
    contains4 ![3/8,3/8,1/46,0] ![199/200,199/200,1/2,1] (PeakModelNine.point K) c0 c1 c2 c3
  exact hc _ hx hf K hP hC rfl

/-! ### The coincident case `d+D=E` -/

/-- A coincident strict peak is impossible once the two integer tables and
the ninth table are covered. The classification is elementary: after
orienting `2d≤E` by reversal, `2d=E`, `3d=E`, or the order is at least four. -/
theorem no_coincident_peak (h2 : ∀ μ : Two.Model,∀ x,(unitBox 3).Contains x → Tree2 μ x)
    (h9 : ∀ x,nineBox.Contains x → Excluded9 x) (hamb : NineAmbient)
    (hf : Differentiable ℂ f) (K : LocalKnots f) (hP : Peak K)
    (hsum : K.gap 0+K.gap 2=K.gap 1) : False := by
  have key : ∀ {g : ℂ → ℂ},Differentiable ℂ g → ∀ K' : LocalKnots g,Peak K' →
      K'.gap 0+K'.gap 2=K'.gap 1 → 2*K'.gap 0≤K'.gap 1 → False := by
    intro g hg K' hP' hs hle
    by_cases h2' : K'.gap 0*2=K'.gap 1
    · exact no_peak2 .order2 (h2 _) hg K' hP' ⟨hs,h2'⟩
    · by_cases h3' : K'.gap 0*3=K'.gap 1
      · exact no_peak2 .order3 (h2 _) hg K' hP' ⟨hs,h3'⟩
      · exact no_peak9 h9 hamb hg K' hP' ⟨hs,by omega,by omega⟩
  rcases le_total (2*K.gap 0) (K.gap 1) with h|h
  · exact key hf K hP hsum h
  · obtain ⟨g,hg,K',hP',⟨e0,e1,e2⟩,-⟩ := hP.reversed hf
    exact key hg K' hP' (by omega) (by omega)

end
end Erdos513.PeakCover
