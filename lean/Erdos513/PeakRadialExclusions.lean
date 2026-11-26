/- The two-point exclusions used by Table S (Section 9.3, radial and ordinary
two-point boxes). With `T=C₁²-2`, `C₁=171/100`:
* radial boxes: `B(U,.91;T)` at the ceilings `(.19,.19)` and `(.15,.23)` gives a
  two-point value exceeding `C₁` by `0.001076624` and `0.000286547`;
* ordinary boxes: `a=y^{1/8}≤.65`, `b=β^{1/8}≤.87`, `c=.935`; the two adverse
  bounds are at most `3/200` and `143/1000`.
Each contradicts the two-point inequality of a peak configuration whose
normalized norms are at most `C₁` (in particular below `C₀`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 9.1 and 9.3. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakRadialBound

namespace Erdos513.PeakRadial
open PeakTailDefs
noncomputable section

variable {f : ℂ → ℂ}

/-- `B(.19,.91;T)≤0.054461688`. -/
theorem B_radial_19 :
    B (19/100) (91/100) ((171/100)^2-2)≤54461688/1000000000 :=
  B_le_of_sq_le (by norm_num) (by norm_num [S])

/-- `B(.15,.91;T)≤0.042204436`. -/
theorem B_radial_15 :
    B (3/20) (91/100) ((171/100)^2-2)≤42204436/1000000000 :=
  B_le_of_sq_le (by norm_num) (by norm_num [S])

/-- `B(.23,.91;T)≤0.067509017`. -/
theorem B_radial_23 :
    B (23/100) (91/100) ((171/100)^2-2)≤67509017/1000000000 :=
  B_le_of_sq_le (by norm_num) (by norm_num [S])

/-- The first radial two-point value exceeds `C₁` by `0.001076624`. -/
theorem radial_margin_max :
    171/100+1076624/1000000000≤
      2*(91/100)-B (19/100) (91/100) ((171/100)^2-2)-B (19/100) (91/100) ((171/100)^2-2) := by
  have h := B_radial_19
  linarith

/-- The second radial two-point value exceeds `C₁` by `0.000286547`. -/
theorem radial_margin_min_max :
    171/100+286547/1000000000≤
      2*(91/100)-B (3/20) (91/100) ((171/100)^2-2)-B (23/100) (91/100) ((171/100)^2-2) := by
  have h1 := B_radial_15
  have h2 := B_radial_23
  linarith

/-- Ordinary two-point boxes: the left adverse bound is at most `3/200`. -/
theorem B_ordinary_left : B ((65/100)^8) (187/200) ((171/100)^2-2)≤3/200 :=
  B_le_of_sq_le (by norm_num) (by norm_num [S])

/-- Ordinary two-point boxes: the right adverse bound is at most `143/1000`. -/
theorem B_ordinary_right : B ((87/100)^8) (187/200) ((171/100)^2-2)≤143/1000 :=
  B_le_of_sq_le (by norm_num) (by norm_num [S])

theorem budget_le (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) : C^2-2≤(171/100)^2-2 := by
  have h := pow_le_pow_left₀ (cap_nonneg hf K hcap) hC 2
  linarith

/-- Radial exclusion with ceilings `y≤.19`, `β≤.19`. -/
theorem radial_exclusion_19 (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) (hy : y K≤19/100) (hβ : β K≤19/100) : False := by
  have h := two_point_bound_ceil hf K hleft hright hcap (c:=91/100) (Y:=19/100) (Z:=19/100)
    ⟨by norm_num,by norm_num⟩ (budget_le hf K hC hcap) hy hβ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hm := radial_margin_max
  linarith

/-- Radial exclusion with ceilings `y≤.15`, `β≤.23`. -/
theorem radial_exclusion_15_23 (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) (hy : y K≤3/20) (hβ : β K≤23/100) : False := by
  have h := two_point_bound_ceil hf K hleft hright hcap (c:=91/100) (Y:=3/20) (Z:=23/100)
    ⟨by norm_num,by norm_num⟩ (budget_le hf K hC hcap) hy hβ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hm := radial_margin_min_max
  linarith

/-- Radial exclusion with ceilings `y≤.23`, `β≤.15`. -/
theorem radial_exclusion_23_15 (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) (hy : y K≤23/100) (hβ : β K≤3/20) : False := by
  have h := two_point_bound_ceil hf K hleft hright hcap (c:=91/100) (Y:=23/100) (Z:=3/20)
    ⟨by norm_num,by norm_num⟩ (budget_le hf K hC hcap) hy hβ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hm := radial_margin_min_max
  linarith

/-- **First radial exclusion** (Table S): `max(y,β)≤.19` is impossible. -/
theorem radial_exclusion_max (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) : ¬(max (y K) (β K)≤19/100) := fun h =>
  radial_exclusion_19 hf K hleft hright hC hcap ((le_max_left _ _).trans h)
    ((le_max_right _ _).trans h)

/-- **Second radial exclusion** (Table S): `min(y,β)≤.15` together with
`max(y,β)≤.23` is impossible. -/
theorem radial_exclusion_min_max (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) : ¬(min (y K) (β K)≤3/20 ∧ max (y K) (β K)≤23/100) := by
  rintro ⟨hmin,hmax⟩
  have hy : y K≤23/100 := (le_max_left _ _).trans hmax
  have hβ : β K≤23/100 := (le_max_right _ _).trans hmax
  rcases min_le_iff.mp hmin with h|h
  · exact radial_exclusion_15_23 hf K hleft hright hC hcap h hβ
  · exact radial_exclusion_23_15 hf K hleft hright hC hcap hy h

/-- **Ordinary two-point exclusion** (Table S, `c=.935`): `y≤.65⁸` together
with `β≤.87⁸` is impossible; the lower two-point value is at least
`1.87-3/200-143/1000=1.712>C₁`. -/
theorem ordinary_exclusion (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) : ¬(y K≤(65/100)^8 ∧ β K≤(87/100)^8) := by
  rintro ⟨hy,hβ⟩
  have h := two_point_bound_ceil hf K hleft hright hcap (c:=187/200) (Y:=(65/100)^8)
    (Z:=(87/100)^8) ⟨by norm_num,by norm_num⟩ (budget_le hf K hC hcap) hy hβ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := B_ordinary_left
  have h2 := B_ordinary_right
  linarith

/-- The ordinary two-point exclusion with the two ceilings exchanged. -/
theorem ordinary_exclusion_symm (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) : ¬(y K≤(87/100)^8 ∧ β K≤(65/100)^8) := by
  rintro ⟨hy,hβ⟩
  have h := two_point_bound_ceil hf K hleft hright hcap (c:=187/200) (Y:=(87/100)^8)
    (Z:=(65/100)^8) ⟨by norm_num,by norm_num⟩ (budget_le hf K hC hcap) hy hβ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := B_ordinary_left
  have h2 := B_ordinary_right
  linarith

/-- The ordinary two-point exclusion in the box parameters `a=y^{1/8}`,
`b=β^{1/8}`: `a≤.65` and `b≤.87` are incompatible. -/
theorem ordinary_exclusion_roots (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) {a b : ℝ} (ha0 : 0≤a) (hb0 : 0≤b) (hay : a^8=y K) (hbβ : b^8=β K) :
    ¬(a≤65/100 ∧ b≤87/100) := by
  rintro ⟨ha,hb⟩
  refine ordinary_exclusion hf K hleft hright hC hcap ⟨?_,?_⟩
  · rw [←hay]
    exact pow_le_pow_left₀ ha0 ha 8
  · rw [←hbβ]
    exact pow_le_pow_left₀ hb0 hb 8

end
end Erdos513.PeakRadial
