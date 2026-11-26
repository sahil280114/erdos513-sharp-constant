/-
The residue classification of Section 9.2 for a peak configuration: in the
non-coincident case `d+D≠E` one of the six three-component Table S models
applies, possibly to the reversed configuration, and the conclusion supplies
exactly the cyclic cap and ceiling hypotheses of its model inequality
(`PeakModelThree.peak_margin_nonpos`, `PeakModelExclusion.three_excludes`).
In the coincident case `d+D=E` the order of the common exterior residue is
two, three or at least four. The relation-free all-pairs estimate and the
two-edge estimate of Section 8.1 are explicit hypotheses
(`CyclicPeakEstimates.RelationFreeEstimate`, `TwoEdgeEstimate`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.2. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.ResidueClassCaps
import Erdos513.PeakModelCycBridge
import Erdos513.PeakModelExclusion

namespace Erdos513.ResidueClassPeak

open SurrogateNorms SurrogateFourierDuality CyclicPeakCaps CyclicPeakEstimates
open SurrogateSModels ResidueClass

noncomputable section

variable {f : ℂ → ℂ}

/-! ### Gaps `d,E,D` as natural numbers -/

/-- Residue modulo `E` of each class: `F ↦ 0`, `H ↦ -d`, `G ↦ D`
(`PeakModelCycBridge.classZ` on a triple of gaps). -/
def cz (d E D : ℕ) (c : Fin 3) : ZMod E :=
  if c=0 then 0 else if c=1 then -((d:ℕ):ZMod E) else ((D:ℕ):ZMod E)

theorem cz_F (d E D : ℕ) : cz d E D 0 = 0 := if_pos rfl

theorem cz_H (d E D : ℕ) : cz d E D 1 = -((d:ℕ):ZMod E) := by
  unfold cz
  rw [if_neg (by decide),if_pos rfl]

theorem cz_G (d E D : ℕ) : cz d E D 2 = ((D:ℕ):ZMod E) := by
  unfold cz
  rw [if_neg (by decide),if_neg (by decide)]

/-- The model `μ` applies to the gap triple `d,E,D`: the cap of its sample
norm on the class residues in its coordinate order, and its two ceilings. -/
structure Holds (μ : Three.Model) (d E D : ℕ) [NeZero E] : Prop where
  cap : Cap3 (Three.sampleNorm μ) (cz d E D (Three.cls μ 0)) (cz d E D (Three.cls μ 1))
    (cz d E D (Three.cls μ 2))
  ceilH : d*Three.height μ≤Three.ceilingH μ*E
  ceilG : D*Three.height μ≤Three.ceilingG μ*E

/-- Section 9.2 on a gap triple `0<d<E`, `0<D<E`, `d+D≠E`. The last two
disjuncts are for the reversed triple `D,E,d`. -/
theorem classification (hrf : RelationFreeEstimate) (hte : TwoEdgeEstimate) {d E D : ℕ}
    [NeZero E] (hd : 0<d) (hdE : d<E) (hD : 0<D) (hDE : D<E) (hne : d+D≠E) :
    Holds .euclidean d E D ∨ Holds .apMiddleF d E D ∨ Holds .apMiddleH d E D ∨
    Holds .allPairs d E D ∨ Holds .twoEdgesF d E D ∨ Holds .twoEdgesG d E D ∨
    Holds .apMiddleH D E d ∨ Holds .twoEdgesG D E d := by
  have hx0 : ((d:ℕ):ZMod E) ≠ 0 := natCast_ne_zero hd hdE
  have hy0 : ((D:ℕ):ZMod E) ≠ 0 := natCast_ne_zero hD hDE
  have hxy : ((d:ℕ):ZMod E)+((D:ℕ):ZMod E) ≠ 0 := natCast_add_ne_zero hd hdE hDE hne
  by_cases h9 : addOrderOf ((d:ℕ):ZMod E) ≤ 9 ∧ addOrderOf ((D:ℕ):ZMod E) ≤ 9
  · -- both orders at most nine: Euclidean, ceilings 8/9
    refine Or.inl ⟨(cap_euclidean (by norm_num) (by norm_num) _ _ hx0 hy0 hxy).of_eq
      (cz_F d E D) (cz_H d E D) (cz_G d E D),?_,?_⟩
    · have h := ceiling_of_order (k:=8) hdE h9.1
      show d*9≤8*E
      omega
    · have h := ceiling_of_order (k:=8) hDE h9.2
      show D*9≤8*E
      omega
  by_cases ha3 : addOrderOf ((d:ℕ):ZMod E) ≤ 3
  · -- left order two or three, right order at least ten: two edges at G
    have hb10 : 10 ≤ addOrderOf ((D:ℕ):ZMod E) := by
      by_contra hcon
      exact h9 ⟨by omega,by omega⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(cap_twoEdgesG hte (by norm_num) (by norm_num) _ _ hx0 ha3 hb10).of_eq
        (cz_G d E D) (cz_H d E D) (cz_F d E D),?_,?_⟩)))))
    · have h := ceiling_of_order (k:=2) hdE ha3
      show d*3≤2*E
      omega
    · show D*3≤3*E
      omega
  by_cases hb3 : addOrderOf ((D:ℕ):ZMod E) ≤ 3
  · -- the same after reversal
    have ha10 : 10 ≤ addOrderOf ((d:ℕ):ZMod E) := by
      by_contra hcon
      exact h9 ⟨by omega,by omega⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨(cap_twoEdgesG hte (by norm_num) (by norm_num) _ _ hy0 hb3 ha10).of_eq
        (cz_G D E d) (cz_H D E d) (cz_F D E d),?_,?_⟩))))))
    · have h := ceiling_of_order (k:=2) hDE hb3
      show D*3≤2*E
      omega
    · show d*3≤3*E
      omega
  -- both orders at least four, one at least ten: unit ceilings
  have ha4 : 4 ≤ addOrderOf ((d:ℕ):ZMod E) := by omega
  have hb4 : 4 ≤ addOrderOf ((D:ℕ):ZMod E) := by omega
  have hmax : 10 ≤ addOrderOf ((d:ℕ):ZMod E) ∨ 10 ≤ addOrderOf ((D:ℕ):ZMod E) := by
    by_contra hcon
    exact h9 ⟨by omega,by omega⟩
  by_cases hs3 : addOrderOf (((d:ℕ):ZMod E)+((D:ℕ):ZMod E)) ≤ 3
  · -- the difference of the exterior residues has order two or three
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(cap_twoEdgesF hte (by norm_num) (by norm_num) _ _ hxy hs3 hmax).of_eq
        (cz_F d E D) (cz_H d E D) (cz_G d E D),?_,?_⟩))))
    · show d*1≤1*E
      omega
    · show D*1≤1*E
      omega
  by_cases hF : ((d:ℕ):ZMod E) = ((D:ℕ):ZMod E)
  · -- midpoint F
    have ha7 : 7 ≤ addOrderOf ((d:ℕ):ZMod E) := by
      rcases hmax with h | h
      · omega
      · rw [← hF] at h
        omega
    refine Or.inr (Or.inl ⟨(cap_apMiddleF _ ha7).of_eq (cz_F d E D) (cz_H d E D)
      ((cz_G d E D).trans hF.symm),?_,?_⟩)
    · show d*1≤1*E
      omega
    · show D*1≤1*E
      omega
  by_cases hH : 2*((d:ℕ):ZMod E)+((D:ℕ):ZMod E) = 0
  · -- midpoint H
    have e : ((D:ℕ):ZMod E) = 2 • (-((d:ℕ):ZMod E)) := by
      rw [two_nsmul_eq_mul]
      linear_combination hH
    have hle : addOrderOf ((D:ℕ):ZMod E) ≤ addOrderOf ((d:ℕ):ZMod E) := by
      have h := addOrderOf_le_of_eq_nsmul 2 e
      rwa [addOrderOf_neg] at h
    have ha7 : 7 ≤ addOrderOf ((d:ℕ):ZMod E) := by rcases hmax with h | h <;> omega
    refine Or.inr (Or.inr (Or.inl ⟨(cap_apMiddleH _ _ hH ha7).of_eq (cz_H d E D)
      (cz_F d E D) (cz_G d E D),?_,?_⟩))
    · show d*1≤1*E
      omega
    · show D*1≤1*E
      omega
  by_cases hG : ((d:ℕ):ZMod E)+2*((D:ℕ):ZMod E) = 0
  · -- midpoint G: midpoint H after reversal
    have hG' : 2*((D:ℕ):ZMod E)+((d:ℕ):ZMod E) = 0 := by rw [add_comm]; exact hG
    have e : ((d:ℕ):ZMod E) = 2 • (-((D:ℕ):ZMod E)) := by
      rw [two_nsmul_eq_mul]
      linear_combination hG'
    have hle : addOrderOf ((d:ℕ):ZMod E) ≤ addOrderOf ((D:ℕ):ZMod E) := by
      have h := addOrderOf_le_of_eq_nsmul 2 e
      rwa [addOrderOf_neg] at h
    have hb7 : 7 ≤ addOrderOf ((D:ℕ):ZMod E) := by rcases hmax with h | h <;> omega
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(cap_apMiddleH _ _ hG' hb7).of_eq (cz_H D E d) (cz_F D E d) (cz_G D E d),?_,?_⟩))))))
    · show D*1≤1*E
      omega
    · show d*1≤1*E
      omega
  · -- every other relation, and the relation-free case: all pairs
    have hs4 : 4 ≤ addOrderOf (((d:ℕ):ZMod E)+((D:ℕ):ZMod E)) := by omega
    refine Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(cap_allPairs hrf (by norm_num) (by norm_num) _ _ ha4 hb4 hmax hs4 hF hH hG).of_eq
        (cz_F d E D) (cz_H d E D) (cz_G d E D),?_,?_⟩)))
    · show d*1≤1*E
      omega
    · show D*1≤1*E
      omega

/-! ### Peak configurations -/

/-- Exactly the arithmetic hypotheses `hcyc`, `hH`, `hG` of the model inequality
of `μ` at `K` (`PeakModelThree.peak_margin_nonpos`,
`PeakModelExclusion.three_excludes`). -/
structure Fits (μ : Three.Model) (K : LocalKnots f) : Prop where
  cyc : CyclicCap (D:=K.gap 1) (Three.sampleNorm μ) (PeakModelThree.residues μ K)
  ceilH : K.gap 0*Three.height μ≤Three.ceilingH μ*K.gap 1
  ceilG : K.gap 2*Three.height μ≤Three.ceilingG μ*K.gap 1

theorem fits_of_holds (μ : Three.Model) (K : LocalKnots f) {d E D : ℕ} [NeZero E]
    (h0 : K.gap 0=d) (h1 : K.gap 1=E) (h2 : K.gap 2=D) (h : Holds μ d E D) : Fits μ K := by
  subst h0 h1 h2
  exact ⟨PeakModelCycBridge.cyclicCap_three μ K h.cap,h.ceilH,h.ceilG⟩

/-- The model inequality of a fitting model, box by box. -/
theorem Fits.excludes {μ : Three.Model} {K : LocalKnots f} (h : Fits μ K)
    (S : Set (Fin 3 → ℝ))
    (hS : ∀ p ∈ S, ∃ raw : Fin 3 → Three.Index → ℂ, 0<Three.complexMargin μ raw p)
    (hf : Differentiable ℂ f) (hcap : K.Capped (171/100)) :
    PeakModelParameters.pointThree μ K∉S :=
  PeakModelExclusion.three_excludes μ S hS hf K h.cyc h.ceilH h.ceilG hcap

/-- Section 9.2, non-coincident case, for a peak configuration. The first six
disjuncts are the six three-component models at `K`. The last two are the
reversed orientation ("reverse if needed"): they hold for every configuration
`K'` whose gaps are those of `K` in reverse order, in particular for the one
given by `LocalKnots.exists_reversed_gaps`. -/
theorem peak_classification (hrf : RelationFreeEstimate) (hte : TwoEdgeEstimate)
    (K : LocalKnots f) (h0 : K.gap 0<K.gap 1) (h2 : K.gap 2<K.gap 1)
    (hne : K.gap 0+K.gap 2≠K.gap 1) :
    Fits .euclidean K ∨ Fits .apMiddleF K ∨ Fits .apMiddleH K ∨ Fits .allPairs K ∨
    Fits .twoEdgesF K ∨ Fits .twoEdgesG K ∨
    (∀ (g : ℂ → ℂ) (K' : LocalKnots g), K'.gap 0=K.gap 2 → K'.gap 1=K.gap 1 →
      K'.gap 2=K.gap 0 → Fits .apMiddleH K') ∨
    (∀ (g : ℂ → ℂ) (K' : LocalKnots g), K'.gap 0=K.gap 2 → K'.gap 1=K.gap 1 →
      K'.gap 2=K.gap 0 → Fits .twoEdgesG K') := by
  rcases classification hrf hte (K.gap_pos 0) h0 (K.gap_pos 2) h2 hne with
    h | h | h | h | h | h | h | h
  · exact Or.inl (fits_of_holds _ K rfl rfl rfl h)
  · exact Or.inr (Or.inl (fits_of_holds _ K rfl rfl rfl h))
  · exact Or.inr (Or.inr (Or.inl (fits_of_holds _ K rfl rfl rfl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (fits_of_holds _ K rfl rfl rfl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fits_of_holds _ K rfl rfl rfl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (fits_of_holds _ K rfl rfl rfl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (fun g K' e0 e1 e2 => fits_of_holds _ K' e0 e1 e2 h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (fun g K' e0 e1 e2 => fits_of_holds _ K' e0 e1 e2 h)))))))

/-- Section 9.2, coincident case: the order split in the shape of the
hypotheses of `PeakModelExclusion.order2_excludes`, `order3_excludes` and
`order4up_excludes`. The third and fifth disjuncts are for the reversed
configuration (order three with `3D=E`; order at least four with `2D<E`). -/
theorem coincident_classification (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1) :
    K.gap 0*2=K.gap 1 ∨ K.gap 0*3=K.gap 1 ∨ K.gap 2*3=K.gap 1 ∨
    (2*K.gap 0<K.gap 1 ∧ 4≤addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1))) ∨
    (2*K.gap 2<K.gap 1 ∧ ∀ (g : ℂ → ℂ) (K' : LocalKnots g), K'.gap 0=K.gap 2 →
      K'.gap 1=K.gap 1 → 4≤addOrderOf ((K'.gap 0:ℕ):ZMod (K'.gap 1))) := by
  have hd := K.gap_pos 0
  have hD := K.gap_pos 2
  by_cases h2 : K.gap 0*2=K.gap 1
  · exact Or.inl h2
  by_cases h3 : K.gap 0*3=K.gap 1
  · exact Or.inr (Or.inl h3)
  by_cases h3' : K.gap 2*3=K.gap 1
  · exact Or.inr (Or.inr (Or.inl h3'))
  rcases Nat.lt_or_ge (2*K.gap 0) (K.gap 1) with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h,PeakModelCaps.four_le_order K h (by omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,fun g K' e0 e1 =>
      PeakModelCaps.four_le_order K' (by omega) (by omega)⟩)))

end
end Erdos513.ResidueClassPeak

#print axioms Erdos513.ResidueClassPeak.peak_classification
#print axioms Erdos513.ResidueClassPeak.coincident_classification
