/- Rational, kernel-checkable prune tests for the boxes of Table S and their
soundness, in the box shapes of the Section 9 model exclusions
(`PeakModelExclusion`): an accepted box does not contain the parameter point
of a capped configuration of the model. The tests mirror tex 529-531 and the
independent audit `audit/arithmetic_gaps/verify_sd_geometry_prunes.py`
(`check_s_prune`). Kinds: `energy` (models 1-8), `central-energy`, `radial`,
`two-point`, `weighted-two-point` (ninth model), `reflection`.
The weighted two-point exclusion of stream `w2` is NOT proved here: it enters
the four weighted boxes as the explicit hypothesis `WeightedExclusion K`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.3. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakPruneEnergy
import Erdos513.SurrogateS9Powers

namespace Erdos513.PeakPrune
open PeakModelParameters SurrogateSModels
noncomputable section

theorem cast_le_cast {q r : ℚ} (h : q≤r) : (q:ℝ)≤(r:ℝ) := (Rat.cast_le (K:=ℝ)).mpr h

/-! ### Energy boxes of the eight integer models -/

/-- Energy test (tex 530): `a_lo^{2r}+b_lo^{2s}>T`, `T=C₁²-2`. -/
def energyTest (r s : ℕ) (alo blo : ℚ) : Bool :=
  decide (0≤alo ∧ 0≤blo ∧ (171/100:ℚ)^2-2<alo^(2*r)+blo^(2*s))

theorem energyTest_sound {r s : ℕ} {alo blo : ℚ} (h : energyTest r s alo blo=true) {x z : ℝ}
    (hx : (alo:ℝ)≤x) (hz : (blo:ℝ)≤z) : (171/100:ℝ)^2-2<x^(2*r)+z^(2*s) := by
  obtain ⟨ha0,hb0,hlt⟩ := of_decide_eq_true h
  have ha0' : (0:ℝ)≤(alo:ℝ) := by exact_mod_cast ha0
  have hb0' : (0:ℝ)≤(blo:ℝ) := by exact_mod_cast hb0
  have h1 := pow_le_pow_left₀ ha0' hx (2*r)
  have h2 := pow_le_pow_left₀ hb0' hz (2*s)
  have h0 := (Rat.cast_lt (K:=ℝ)).mpr hlt
  push_cast at h0
  linarith

/-- Energy box of a three-component model: box `[alo,ahi]×[blo,bhi]` in `(a,b)`. -/
theorem three_energy (μ : Three.Model) (alo ahi blo bhi : ℚ)
    (h : energyTest (Three.ceilingH μ) (Three.ceilingG μ) alo blo=true) :
    ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
      K.gap 0*Three.height μ≤Three.ceilingH μ*K.gap 1 →
      K.gap 2*Three.height μ≤Three.ceilingG μ*K.gap 1 → K.Capped (171/100) →
      ¬((alo:ℝ)≤pointThree μ K 0 ∧ pointThree μ K 0≤(ahi:ℝ) ∧
        (blo:ℝ)≤pointThree μ K 1 ∧ pointThree μ K 1≤(bhi:ℝ)) := by
  intro f hf K hH hG hcap hbox
  have hh : 0<Three.height μ := by cases μ <;> decide
  have he := energy_of_ceilings hf K hh hH hG le_rfl hcap
  have hs := energyTest_sound h (x:=a K (Three.height μ)) (z:=b K (Three.height μ))
    hbox.1 hbox.2.2.1
  linarith

/-- Energy box of a coincident integer model: box in `(a,b,t)`. -/
theorem two_energy (μ : Two.Model) (lo hi : Fin 3 → ℚ)
    (h : energyTest (Two.ceiling μ) (Two.ceilingRight μ) (lo 0) (lo 1)=true) :
    ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
      K.gap 0*Two.height μ=Two.ceiling μ*K.gap 1 → K.gap 0+K.gap 2=K.gap 1 →
      K.Capped (171/100) →
      ¬(∀ i,((lo i:ℚ):ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤((hi i:ℚ):ℝ)) := by
  intro f hf K hord hsum hcap hbox
  have hh : 0<Two.height μ := by cases μ <;> decide
  have hG : K.gap 2*Two.height μ≤Two.ceilingRight μ*K.gap 1 := by
    cases μ <;> simp only [Two.height,Two.ceiling,Two.ceilingRight] at hord ⊢ <;> omega
  have he := energy_of_ceilings hf K hh hord.le hG le_rfl hcap
  have hs := energyTest_sound h (x:=a K (Two.height μ)) (z:=b K (Two.height μ))
    (hbox 0).1 (hbox 1).1
  linarith

/-! ### Ninth model -/

/-- Central-energy test (tex 530): certified rational lower bounds
`va≤a_lo^{16u_hi}`, `vb≤b_lo^{16(1-u_lo)}` of the real powers (checked through
exact integer powers) with `va+vb>T`. -/
def centralTest (lo hi : Fin 4 → ℚ) (va vb : ℚ) : Bool :=
  decide (SurrogateS9Powers.powerCheck (lo 0) (16*hi 2) va 1=true ∧
    SurrogateS9Powers.powerCheck (lo 1) (16*(1-lo 2)) vb 1=true ∧
    0<lo 0 ∧ 0<lo 1 ∧ 0≤hi 2 ∧ lo 2≤1 ∧ (171/100:ℚ)^2-2<va+vb)

/-- Central-energy box of the ninth model: box in `(a,b,u,t)`. -/
theorem central (lo hi : Fin 4 → ℚ) (va vb : ℚ) (h : centralTest lo hi va vb=true) :
    ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
      K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) →
      ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧
        PeakModelNine.point K i≤((hi i:ℚ):ℝ)) := by
  intro f hf K hsum hcap hbox
  obtain ⟨h1,h2,ha0,hb0,hu0,hu1,hlt⟩ := of_decide_eq_true h
  have ha0' : (0:ℝ)<(lo 0:ℝ) := by exact_mod_cast ha0
  have hb0' : (0:ℝ)<(lo 1:ℝ) := by exact_mod_cast hb0
  have hu0' : (0:ℝ)≤(hi 2:ℝ) := by exact_mod_cast hu0
  have hu1' : (lo 2:ℝ)≤1 := by exact_mod_cast hu1
  have p1 := (SurrogateS9Powers.powerCheck_sound ha0 h1).1
  have p2 := (SurrogateS9Powers.powerCheck_sound hb0 h2).1
  have hal : (lo 0:ℝ)≤a K 8 := (hbox 0).1
  have hbl : (lo 1:ℝ)≤b K 8 := (hbox 1).1
  have hul : (lo 2:ℝ)≤PeakModelNine.u K := (hbox 2).1
  have huh : PeakModelNine.u K≤(hi 2:ℝ) := (hbox 2).2
  have he := central_energy hf K hsum le_rfl hcap
  have e1 : (lo 0:ℝ)^((16*hi 2:ℚ):ℝ)≤(a K 8)^(16*PeakModelNine.u K) := by
    have s1 : (lo 0:ℝ)^((16*hi 2:ℚ):ℝ)≤(a K 8)^((16*hi 2:ℚ):ℝ) :=
      Real.rpow_le_rpow ha0'.le hal (by push_cast; linarith)
    have s2 : (a K 8)^((16*hi 2:ℚ):ℝ)≤(a K 8)^(16*PeakModelNine.u K) :=
      Real.rpow_le_rpow_of_exponent_ge (a_pos K 8) (a_le_one K 8) (by push_cast; linarith)
    exact s1.trans s2
  have e2 : (lo 1:ℝ)^((16*(1-lo 2):ℚ):ℝ)≤(b K 8)^(16*(1-PeakModelNine.u K)) := by
    have s1 : (lo 1:ℝ)^((16*(1-lo 2):ℚ):ℝ)≤(b K 8)^((16*(1-lo 2):ℚ):ℝ) :=
      Real.rpow_le_rpow hb0'.le hbl (by push_cast; linarith)
    have s2 : (b K 8)^((16*(1-lo 2):ℚ):ℝ)≤(b K 8)^(16*(1-PeakModelNine.u K)) :=
      Real.rpow_le_rpow_of_exponent_ge (b_pos K 8) (b_le_one K 8) (by push_cast; linarith)
    exact s1.trans s2
  have h0 := (Rat.cast_lt (K:=ℝ)).mpr hlt
  push_cast at h0
  linarith

/-- Radial test (tex 531): the ceilings `y≤a_hi⁸`, `β≤b_hi⁸` satisfy
`max(y,β)≤.19`, or `min(y,β)≤.15` and `max(y,β)≤.23`. -/
def radialTest (hi : Fin 4 → ℚ) : Bool :=
  decide ((hi 0^8≤19/100 ∧ hi 1^8≤19/100) ∨ (hi 0^8≤3/20 ∧ hi 1^8≤23/100) ∨
    (hi 0^8≤23/100 ∧ hi 1^8≤3/20))

/-- Radial box of the ninth model (two-point exclusion of stream `w1`, `c=.91`). -/
theorem radial (lo hi : Fin 4 → ℚ) (h : radialTest hi=true) :
    ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
      K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) →
      ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧
        PeakModelNine.point K i≤((hi i:ℚ):ℝ)) := by
  intro f hf K hsum hcap hbox
  have g0 := K.gap_pos 0
  have g2 := K.gap_pos 2
  have hleft : K.gap 0<K.gap 1 := by omega
  have hright : K.gap 2<K.gap 1 := by omega
  have hy : PeakRadial.y K≤(hi 0:ℝ)^8 := by
    rw [←a_pow_eight K]
    exact pow_le_pow_left₀ (a_pos K 8).le (hbox 0).2 8
  have hβ : PeakRadial.β K≤(hi 1:ℝ)^8 := by
    rw [←b_pow_eight K]
    exact pow_le_pow_left₀ (b_pos K 8).le (hbox 1).2 8
  rcases of_decide_eq_true h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · have c1 := cast_le_cast h1
    have c2 := cast_le_cast h2
    push_cast at c1 c2
    exact PeakRadial.radial_exclusion_19 hf K hleft hright le_rfl hcap (hy.trans c1)
      (hβ.trans c2)
  · have c1 := cast_le_cast h1
    have c2 := cast_le_cast h2
    push_cast at c1 c2
    exact PeakRadial.radial_exclusion_15_23 hf K hleft hright le_rfl hcap (hy.trans c1)
      (hβ.trans c2)
  · have c1 := cast_le_cast h1
    have c2 := cast_le_cast h2
    push_cast at c1 c2
    exact PeakRadial.radial_exclusion_23_15 hf K hleft hright le_rfl hcap (hy.trans c1)
      (hβ.trans c2)

/-- Ordinary two-point test (tex 531): `a_hi≤.65`, `b_hi≤.87`. -/
def twoPointTest (hi : Fin 4 → ℚ) : Bool := decide (hi 0≤65/100 ∧ hi 1≤87/100)

/-- Ordinary two-point box of the ninth model (stream `w1`, `c=.935`). -/
theorem twoPoint (lo hi : Fin 4 → ℚ) (h : twoPointTest hi=true) :
    ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
      K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) →
      ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧
        PeakModelNine.point K i≤((hi i:ℚ):ℝ)) := by
  intro f hf K hsum hcap hbox
  have g0 := K.gap_pos 0
  have g2 := K.gap_pos 2
  have hleft : K.gap 0<K.gap 1 := by omega
  have hright : K.gap 2<K.gap 1 := by omega
  obtain ⟨h1,h2⟩ := of_decide_eq_true h
  have c1 := cast_le_cast h1
  have c2 := cast_le_cast h2
  push_cast at c1 c2
  have ha : a K 8≤65/100 := (hbox 0).2.trans c1
  have hb : b K 8≤87/100 := (hbox 1).2.trans c2
  exact PeakRadial.ordinary_exclusion_roots hf K hleft hright le_rfl hcap (a_pos K 8).le
    (b_pos K 8).le (a_pow_eight K) (b_pow_eight K) ⟨ha,hb⟩

/-- NAMED HYPOTHESIS, not proved in this stream: the weighted two-point
exclusion of Section 9.1/9.3 (stream `w2`; tex 531: `a≤.72`, `b≤.87`, `u≤.08`,
`c=.94`, left bound `B(.72⁸,.94;T)≤7/200`, right bound `B_w(.87⁸,.94)≤16/125`)
for the configuration `K`, in the variables `y=a⁸`, `β=b⁸`, `u=d/E≤2/25`. -/
def WeightedExclusion {f : ℂ → ℂ} (K : LocalKnots f) : Prop :=
  PeakRadial.y K≤(72/100)^8 → PeakRadial.β K≤(87/100)^8 → 25*K.gap 0≤2*K.gap 1 → False

/-- Weighted two-point test (tex 531): `a_hi≤.72`, `b_hi≤.87`, `u_hi≤.08`. -/
def weightedTest (hi : Fin 4 → ℚ) : Bool := decide (hi 0≤72/100 ∧ hi 1≤87/100 ∧ hi 2≤2/25)

/-- Weighted two-point box of the ninth model, CONDITIONAL on the named
hypothesis `WeightedExclusion K`. -/
theorem weighted (lo hi : Fin 4 → ℚ) (h : weightedTest hi=true) :
    ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
      K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) → WeightedExclusion K →
      ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧
        PeakModelNine.point K i≤((hi i:ℚ):ℝ)) := by
  intro f hf K hsum hcap hw hbox
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true h
  have c1 := cast_le_cast h1
  have c2 := cast_le_cast h2
  have c3 := cast_le_cast h3
  push_cast at c1 c2 c3
  have ha : a K 8≤72/100 := (hbox 0).2.trans c1
  have hb : b K 8≤87/100 := (hbox 1).2.trans c2
  have hu : PeakModelNine.u K≤2/25 := (hbox 2).2.trans c3
  refine hw ?_ ?_ ?_
  · rw [←a_pow_eight K]
    exact pow_le_pow_left₀ (a_pos K 8).le ha 8
  · rw [←b_pow_eight K]
    exact pow_le_pow_left₀ (b_pos K 8).le hb 8
  · have hE : (0:ℝ)≤(K.gap 1:ℝ) := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_left hu hE
    rw [PeakModelNine.gap_mul_u K] at h5
    have h6 : (25:ℝ)*(K.gap 0:ℝ)≤2*(K.gap 1:ℝ) := by linarith
    exact_mod_cast h6

/-! ### Reflection boxes: only `b<a` on the box (no analytic content) -/

/-- Reflection box in `(a,b)`: `b_hi<a_lo`, so the first coordinate exceeds the second. -/
theorem reflection2 (alo ahi blo bhi : ℚ) (h : decide (bhi<alo)=true) :
    ∀ p : Fin 3 → ℝ,(alo:ℝ)≤p 0 → p 0≤(ahi:ℝ) → (blo:ℝ)≤p 1 → p 1≤(bhi:ℝ) → p 1<p 0 := by
  intro p h1 _ _ h4
  have h0 : (bhi:ℝ)<(alo:ℝ) := by exact_mod_cast of_decide_eq_true h
  linarith

/-- Reflection box in `(a,b,t)`. -/
theorem reflection3 (lo hi : Fin 3 → ℚ) (h : decide (hi 1<lo 0)=true) :
    ∀ p : Fin 3 → ℝ,(∀ i,((lo i:ℚ):ℝ)≤p i ∧ p i≤((hi i:ℚ):ℝ)) → p 1<p 0 := by
  intro p hp
  have h0 : (hi 1:ℝ)<(lo 0:ℝ) := by exact_mod_cast of_decide_eq_true h
  linarith [(hp 0).1,(hp 1).2]

end
end Erdos513.PeakPrune
