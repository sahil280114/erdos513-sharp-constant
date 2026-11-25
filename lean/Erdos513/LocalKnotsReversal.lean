/- Finite Taylor reversal of three consecutive double transitions.
A long Taylor polynomial retains the four tied maximum terms at the three
radii and keeps every strictly larger cap; its reflection `z^m p(1/z)`
reverses the exponents and inverts the radii. The equal-pair drop exclusion
therefore gives the reversed (rise-flat) exclusion.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 5.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.LocalKnots
import Erdos513.MixedTaylorTruncation

namespace Erdos513
open Filter MixedPolynomialReflection MixedTaylorTruncation

namespace LocalKnots
variable {f : ℂ → ℂ}

theorem index_le_last (K : LocalKnots f) (j : Fin 4) : K.index j≤K.index (Fin.last 3) :=
  K.index_mono.monotone (Fin.le_last j)

/-- The three transitions of `f` read in the reverse order on the reflected
Taylor polynomial `z^m p(1/z)`, where `p` is the Taylor polynomial of `f` of
degree less than `m` and `m` exceeds all four tied indices. -/
noncomputable def reversed (K : LocalKnots f) (m : ℕ) (hm : K.index (Fin.last 3)<m) :
    LocalKnots (fun z => ((taylor f m).reflect m).eval z) where
  radius l := (K.radius l.rev)⁻¹
  index j := m-K.index j.rev
  radius_pos l := inv_pos.mpr (K.radius_pos l.rev)
  radius_mono := fun i j h =>
    (inv_lt_inv₀ (K.radius_pos i.rev) (K.radius_pos j.rev)).mpr
      (K.radius_mono (Fin.rev_lt_rev.mpr h))
  index_mono := fun i j h => by
    have h1 : K.index j.rev<K.index i.rev := K.index_mono (Fin.rev_lt_rev.mpr h)
    have h2 := K.index_le_last i.rev
    show m-K.index i.rev<m-K.index j.rev
    omega
  lower_active l := by
    have hlt : K.index l.rev.succ<m := lt_of_le_of_lt (K.index_le_last _) hm
    have h := reflected_isMax (taylor f m) m (natDegree_taylor_le f m) (K.radius_pos l.rev)
      (K.index l.rev.succ) (isMax_taylor (K.radius_pos l.rev).le (K.upper_active l.rev) hlt)
    rw [Polynomial.revAt_le hlt.le] at h
    show Mt51a.IsMax _ (K.radius l.rev)⁻¹ (m-K.index l.castSucc.rev)
    rw [Fin.rev_castSucc]
    exact h
  upper_active l := by
    have hlt : K.index l.rev.castSucc<m := lt_of_le_of_lt (K.index_le_last _) hm
    have h := reflected_isMax (taylor f m) m (natDegree_taylor_le f m) (K.radius_pos l.rev)
      (K.index l.rev.castSucc)
      (isMax_taylor (K.radius_pos l.rev).le (K.lower_active l.rev) hlt)
    rw [Polynomial.revAt_le hlt.le] at h
    show Mt51a.IsMax _ (K.radius l.rev)⁻¹ (m-K.index l.succ.rev)
    rw [Fin.rev_succ]
    exact h

theorem reversed_radius (K : LocalKnots f) (m : ℕ) (hm : K.index (Fin.last 3)<m)
    (l : Fin 3) : (K.reversed m hm).radius l=(K.radius l.rev)⁻¹ := rfl

theorem reversed_index (K : LocalKnots f) (m : ℕ) (hm : K.index (Fin.last 3)<m)
    (j : Fin 4) : (K.reversed m hm).index j=m-K.index j.rev := rfl

theorem reversed_gap (K : LocalKnots f) (m : ℕ) (hm : K.index (Fin.last 3)<m)
    (l : Fin 3) : (K.reversed m hm).gap l=K.gap l.rev := by
  have h1 := K.index_le_last l.rev.succ
  have h2 := K.index_mono (Fin.castSucc_lt_succ (i:=l.rev))
  show (m-K.index l.succ.rev)-(m-K.index l.castSucc.rev)=
    K.index l.rev.succ-K.index l.rev.castSucc
  rw [Fin.rev_succ,Fin.rev_castSucc]
  omega

/-- Every strictly larger cap survives the truncation and the reflection. -/
theorem eventually_reversed_capped (hf : Differentiable ℂ f) (K : LocalKnots f)
    {C D : ℝ} (hCD : C<D) (hK : K.Capped C) :
    ∀ᶠ m in atTop, ∃ hm : K.index (Fin.last 3)<m, (K.reversed m hm).Capped D := by
  have hcap : ∀ l : Fin 3, ∀ᶠ m in atTop, K.index l.castSucc<m ∧
      Mt51a.maxModulus (fun z => (taylor f m).eval z) (K.radius l)≤
        D*Mt51a.maxTerm (fun z => (taylor f m).eval z) (K.radius l) := fun l =>
    eventually_strict_cap hf (K.radius_pos l) hCD (K.lower_active l) (hK l)
  filter_upwards [eventually_all.mpr hcap,eventually_gt_atTop (K.index (Fin.last 3))]
    with m hm hlast
  refine ⟨hlast,fun l => ?_⟩
  exact reflected_cap (taylor f m) m (natDegree_taylor_le f m) (K.radius_pos l.rev)
    (K.index l.rev.castSucc)
    (isMax_taylor (K.radius_pos l.rev).le (K.lower_active l.rev) (hm l.rev).1) (hm l.rev).2

/-- Finite Taylor reversal: three capped transitions of `f` are the three
transitions, in the reverse order and at the inverse radii, of an entire
function with any strictly larger cap. -/
theorem exists_reversed {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (K : LocalKnots f) {C D : ℝ} (hCD : C<D) (hK : K.Capped C) :
    ∃ (g : ℂ → ℂ) (_ : Differentiable ℂ g) (K' : LocalKnots g), K'.Capped D ∧
      (∀ l : Fin 3, K'.gap l=K.gap l.rev) ∧
      (∀ l : Fin 3, K'.radius l=(K.radius l.rev)⁻¹) := by
  obtain ⟨m,hm,hcap⟩ := (K.eventually_reversed_capped hf hCD hK).exists
  exact ⟨fun z => ((taylor f m).reflect m).eval z,differentiable_eval _,K.reversed m hm,
    hcap,K.reversed_gap m hm,fun _ => rfl⟩

end LocalKnots

/-- The reversed equal-pair exclusion follows from the drop exclusion. -/
theorem riseFlat_of_drop (h : DropExclusion) : RiseFlatExclusion := by
  intro f hf K C hC hK hgap
  obtain ⟨g,hg,K',hcap,hgaps,-⟩ := K.exists_reversed hf hC hK
  have h0 : (0:Fin 3).rev=2 := by decide
  have h1 : (1:Fin 3).rev=1 := by decide
  have h2 : (2:Fin 3).rev=0 := by decide
  refine h g hg K' hcap ⟨?_,?_⟩
  · rw [hgaps 0,hgaps 1,h0,h1]
    exact hgap.2.symm
  · rw [hgaps 2,hgaps 1,h2,h1]
    exact hgap.1

end Erdos513
