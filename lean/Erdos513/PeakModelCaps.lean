/- Cyclic caps of the three coincident Table S models at an actual local
configuration, and the resulting model inequalities without a cyclic-cap
hypothesis. Modulo `E=K.gap 1` the classes `F,J` are the residues `0,-d`, so
the cap depends only on the additive order of `d`: any order (Euclidean norm,
order-two model), at least three (weight `1/5`, order-three model), at least
four (weight `1/4`, ninth model). The Section 8.1 estimates used are the
existing `SurrogateCyclicCaps.euclidean_cap`, `two_fifth_cap`, `two_quarter_cap`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8.1 and 9.2-9.3. Reused Lean foundations:
Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakModelNine

namespace Erdos513.PeakModelCaps
open SurrogateNorms SurrogateFourierDuality PeakModelParameters PeakModelTwo
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

/-! ### The two residues modulo `E` -/

theorem residue_zero (K : LocalKnots f) : ((residues K 0:ℤ):ZMod (K.gap 1))=0 := by
  simp [residues]

theorem residue_one (K : LocalKnots f) :
    ((residues K 1:ℤ):ZMod (K.gap 1))=-((K.gap 0:ℕ):ZMod (K.gap 1)) := by
  have h10 : (1:Fin 2)≠0 := by decide
  simp [residues,h10]

theorem residue_ne (K : LocalKnots f) (hlt : K.gap 0<K.gap 1) :
    ((K.gap 0:ℕ):ZMod (K.gap 1))≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (K.gap_pos 0) hlt

/-- The relative order of the two classes is the additive order of `d` modulo `E`. -/
theorem addOrderOf_residue (K : LocalKnots f) :
    addOrderOf (((residues K 1:ℤ):ZMod (K.gap 1))-((residues K 0:ℤ):ZMod (K.gap 1)))=
      addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1)) := by
  rw [residue_zero,residue_one,sub_zero,addOrderOf_neg]

theorem residues_injective (K : LocalKnots f) (hlt : K.gap 0<K.gap 1) :
    Function.Injective (fun i : Fin 2 => ((residues K i:ℤ):ZMod (K.gap 1))) := by
  have hne : -((K.gap 0:ℕ):ZMod (K.gap 1))≠0 := neg_ne_zero.mpr (residue_ne K hlt)
  intro i j hij
  have hij' : ((residues K i:ℤ):ZMod (K.gap 1))=((residues K j:ℤ):ZMod (K.gap 1)) := hij
  by_cases hi : i=0
  · by_cases hj : j=0
    · rw [hi,hj]
    · rw [hi,Fin.eq_one_of_ne_zero j hj,residue_zero,residue_one] at hij'
      exact absurd hij'.symm hne
  · by_cases hj : j=0
    · rw [Fin.eq_one_of_ne_zero i hi,hj,residue_zero,residue_one] at hij'
      exact absurd hij' hne
    · rw [Fin.eq_one_of_ne_zero i hi,Fin.eq_one_of_ne_zero j hj]

theorem discrete_two (K : LocalKnots f) (z : Fin 2 → ℂ) (j : ZMod (K.gap 1)) :
    SurrogateGrid.discretePolynomial z (fun i => ((residues K i:ℤ):ZMod (K.gap 1))) j=
      z 0*ZMod.stdAddChar (((residues K 0:ℤ):ZMod (K.gap 1))*j)+
        z 1*ZMod.stdAddChar (((residues K 1:ℤ):ZMod (K.gap 1))*j) := by
  simp only [SurrogateGrid.discretePolynomial,Fin.sum_univ_two]

/-! ### Cyclic caps -/

/-- Euclidean cap of the order-two model; it only needs `0<d<E`. -/
theorem cyclicCap_order2 (K : LocalKnots f) (hlt : K.gap 0<K.gap 1) :
    CyclicCap (D:=K.gap 1) (SurrogateSModels.Two.sampleNorm .order2) (residues K) := by
  intro z
  refine (SurrogateCyclicCaps.euclidean_cap z _ (residues_injective K hlt)).trans (le_of_eq ?_)
  change euclidean z=complexSurrogate completeKernel 0 z
  rw [completeGraph_two_formula]
  ring

/-- Cap of the order-three model (weight `1/5`) for order at least three. -/
theorem cyclicCap_order3 (K : LocalKnots f)
    (h : 3≤addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1))) :
    CyclicCap (D:=K.gap 1) (SurrogateSModels.Two.sampleNorm .order3) (residues K) := by
  intro z
  have h5 := SurrogateCyclicCaps.two_fifth_cap ((residues K 0:ℤ):ZMod (K.gap 1))
    ((residues K 1:ℤ):ZMod (K.gap 1)) (by rw [addOrderOf_residue]; exact h) z
  simp only [discrete_two]
  exact h5

/-- Cap of the ninth model (weight `1/4`) for order at least four. -/
theorem cyclicCap_nine (K : LocalKnots f)
    (h : 4≤addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1))) :
    CyclicCap (D:=K.gap 1) SurrogateS9Model.sampleNorm (residues K) := by
  intro z
  have h4 := SurrogateCyclicCaps.two_quarter_cap ((residues K 0:ℤ):ZMod (K.gap 1))
    ((residues K 1:ℤ):ZMod (K.gap 1)) (by rw [addOrderOf_residue]; exact h) z
  simp only [discrete_two]
  exact h4

/-! ### Orders from the gap ratio -/

/-- `3d=E` gives order (at least) three. -/
theorem three_le_order (K : LocalKnots f) (hord : K.gap 0*3=K.gap 1) :
    3≤addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1)) := by
  have hd := K.gap_pos 0
  rw [ZMod.addOrderOf_coe _ (K.gap_pos 1).ne']
  calc 3=K.gap 1/K.gap 0 := by rw [← hord,Nat.mul_div_cancel_left _ hd]
    _ ≤ K.gap 1/Nat.gcd (K.gap 1) (K.gap 0) :=
      Nat.div_le_div_left (Nat.gcd_le_right _ hd) (Nat.gcd_pos_of_pos_right _ hd)

/-- With the orientation `2d<E`, order at least four means `3d≠E`. -/
theorem four_le_order (K : LocalKnots f) (h2 : 2*K.gap 0<K.gap 1) (h3 : 3*K.gap 0≠K.gap 1) :
    4≤addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1)) := by
  have hd := K.gap_pos 0
  have hpos : 0<addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1)) := addOrderOf_pos _
  have hz : ((addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1))*K.gap 0:ℕ):ZMod (K.gap 1))=0 := by
    rw [Nat.cast_mul,← nsmul_eq_mul]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  generalize addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1))=o at hpos hc ⊢
  by_contra hlt
  have hc1 : K.gap 1*1≤K.gap 1*c ∨ c=0 := by
    rcases Nat.eq_zero_or_pos c with h|h
    · exact Or.inr h
    · exact Or.inl (Nat.mul_le_mul_left _ h)
  have hc2 : K.gap 1*2≤K.gap 1*c ∨ c=0 ∨ c=1 := by
    rcases Nat.lt_or_ge c 2 with h|h
    · exact Or.inr (by omega)
    · exact Or.inl (Nat.mul_le_mul_left _ h)
  have ho : o=1 ∨ o=2 ∨ o=3 := by omega
  rcases ho with rfl|rfl|rfl
  · rcases hc1 with h|rfl <;> omega
  · rcases hc1 with h|rfl <;> omega
  · rcases hc2 with h|rfl|rfl <;> omega

/-! ### The coincident model inequalities without cyclic-cap hypotheses -/

/-- Coincident order two (`2d=E`, hence `d=D`). -/
theorem order2_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hord : K.gap 0*2=K.gap 1) (hsum : K.gap 0+K.gap 2=K.gap 1)
    (hcap : K.Capped (171/100)) :
    ∀ raw : Fin 3 → SurrogateSModels.Two.Index → ℂ,
      SurrogateSModels.Two.complexMargin .order2 raw (pointTwo .order2 K)≤0 :=
  peak_margin_nonpos hf K .order2
    (cyclicCap_order2 K (by have hd := K.gap_pos 0; omega))
    (by show K.gap 0*2=1*K.gap 1; omega) hsum hcap

/-- Coincident order three in the orientation `3d=E` (`u=1/3`). -/
theorem order3_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hord : K.gap 0*3=K.gap 1) (hsum : K.gap 0+K.gap 2=K.gap 1)
    (hcap : K.Capped (171/100)) :
    ∀ raw : Fin 3 → SurrogateSModels.Two.Index → ℂ,
      SurrogateSModels.Two.complexMargin .order3 raw (pointTwo .order3 K)≤0 :=
  peak_margin_nonpos hf K .order3 (cyclicCap_order3 K (three_le_order K hord))
    (by show K.gap 0*3=1*K.gap 1; omega) hsum hcap

/-- Coincident order at least four: the ninth model. -/
theorem order4up_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hord : 4≤addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1))) (hsum : K.gap 0+K.gap 2=K.gap 1)
    (hcap : K.Capped (171/100)) :
    ∀ raw : Fin 3 → SurrogateS9Model.Index → ℂ,
      SurrogateS9Model.complexMargin9 raw (PeakModelNine.point K)≤0 :=
  PeakModelNine.peak_margin_nonpos hf K (cyclicCap_nine K hord) hsum hcap

end
end Erdos513.PeakModelCaps
