/- Three consecutive double transitions as a local structure.
The Section 9/10 exclusions are local: they use three radii and four tied
indices only. Stating them for this structure, rather than for an infinite
knot sequence, lets them apply verbatim to reversed Taylor polynomials.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Sections 5 and 8--10.
Prepared with AI assistance. -/
import Erdos513.MixedTransport

namespace Erdos513
open MixedTransport

/-- Radii `radius 0 < radius 1 < radius 2` and indices
`index 0 < index 1 < index 2 < index 3` such that `index l` and `index (l+1)`
are both maximum-term indices of `f` at `radius l`. -/
structure LocalKnots (f : ℂ → ℂ) where
  radius : Fin 3 → ℝ
  index : Fin 4 → ℕ
  radius_pos : ∀ l, 0<radius l
  radius_mono : StrictMono radius
  index_mono : StrictMono index
  lower_active : ∀ l : Fin 3, Mt51a.IsMax f (radius l) (index l.castSucc)
  upper_active : ∀ l : Fin 3, Mt51a.IsMax f (radius l) (index l.succ)

namespace LocalKnots
variable {f : ℂ → ℂ}

/-- The three consecutive gaps `index (l+1) - index l`. -/
def gap (K : LocalKnots f) (l : Fin 3) : ℕ := K.index l.succ-K.index l.castSucc

theorem gap_pos (K : LocalKnots f) (l : Fin 3) : 0<K.gap l :=
  Nat.sub_pos_of_lt (K.index_mono (Fin.castSucc_lt_succ (i:=l)))

theorem index_succ (K : LocalKnots f) (l : Fin 3) :
    K.index l.succ=K.index l.castSucc+K.gap l :=
  (Nat.add_sub_of_le (K.index_mono (Fin.castSucc_lt_succ (i:=l))).le).symm

theorem gap_cast (K : LocalKnots f) (l : Fin 3) :
    (K.gap l:ℤ)=(K.index l.succ:ℤ)-(K.index l.castSucc:ℤ) := by
  unfold gap
  exact Nat.cast_sub (K.index_mono (Fin.castSucc_lt_succ (i:=l))).le

/-- All three normalized norms are at most `C`. -/
def Capped (K : LocalKnots f) (C : ℝ) : Prop :=
  ∀ l, Mt51a.maxModulus f (K.radius l)≤C*Mt51a.maxTerm f (K.radius l)

theorem Capped.mono {K : LocalKnots f} {C D : ℝ} (h : K.Capped C) (hf : Differentiable ℂ f)
    (hCD : C≤D) : K.Capped D := fun l =>
  (h l).trans (mul_le_mul_of_nonneg_right hCD (Mt51a.maxTerm_nonneg hf (K.radius_pos l)))

end LocalKnots

namespace MixedTransport.Knots
variable {f : ℂ → ℂ}

/-- Three consecutive knots `k,k+1,k+2` of a global sequence. -/
def toLocal (a : Knots f) (k : ℕ) : LocalKnots f where
  radius l := a.radius (k+l.val)
  index l := a.index (k+l.val)
  radius_pos l := a.radius_pos _
  radius_mono := fun i j h => a.radius_mono (Nat.add_lt_add_left h k)
  index_mono := fun i j h => a.index_mono (Nat.add_lt_add_left h k)
  lower_active l := by simpa using a.lower_active (k+l.val)
  upper_active l := by simpa [Nat.add_assoc] using a.upper_active (k+l.val)

theorem toLocal_gap (a : Knots f) (k : ℕ) (l : Fin 3) :
    (a.toLocal k).gap l=a.gap (k+l.val) := by
  simp [LocalKnots.gap,toLocal,Knots.gap,Nat.add_assoc]

theorem toLocal_capped (a : Knots f) (k : ℕ) {C : ℝ}
    (hcap : ∀ j,Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j)) :
    (a.toLocal k).Capped C := fun l => hcap (k+l.val)

end MixedTransport.Knots

/-- Section 9 (Theorem `thm:peak`): under a strict cap below `C_0`, the middle
gap of three consecutive transitions is not a strict local maximum. -/
def PeakExclusion : Prop :=
  ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ (K : LocalKnots f) (C : ℝ), C<85459/50000 →
    K.Capped C → ¬(K.gap 0<K.gap 1 ∧ K.gap 2<K.gap 1)

/-- Section 10 (Theorem `thm:drop`): at cap `C_0`, two equal gaps are not
followed by a strictly smaller one. -/
def DropExclusion : Prop :=
  ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ K : LocalKnots f, K.Capped (85459/50000) →
    ¬(K.gap 0=K.gap 1 ∧ K.gap 2<K.gap 1)

/-- The reversed equal-pair exclusion: a strict increase is not followed by
an equal gap. It follows from `DropExclusion` by finite Taylor reversal. -/
def RiseFlatExclusion : Prop :=
  ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ (K : LocalKnots f) (C : ℝ), C<85459/50000 →
    K.Capped C → ¬(K.gap 0<K.gap 1 ∧ K.gap 1=K.gap 2)

end Erdos513
