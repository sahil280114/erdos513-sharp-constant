/- Corollaries of the weighted tail bound `B_w` (Section 9.1 and 9.3), proved
from the named proposition `WeightedTailBound`:
* the weighted boxes of Table S (`a≤.72`, `b≤.87`, `u≤.08`, `c=.94`);
* the bootstrap: in the coincident case `d+D=E`, `u=d/E≤1/46` is impossible
  for a configuration capped below `C₀`, and by finite reversal `v=D/E≤1/46`.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Sections 9.1 and 9.3.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedBound
import Erdos513.PeakRadialBound
import Erdos513.LocalKnotsReversal

namespace Erdos513.PeakWeighted
open Complex ThreeKnotProfiles LocalKnotsDuality PeakTailDefs PeakRadial
noncomputable section

variable {f : ℂ → ℂ}

/-- Rational certificate for `B_w`: upward square roots `s₁,…,s₄`. -/
theorem Bw_le {Y c s1 s2 s3 s4 : ℝ} (hY0 : 0≤Y) (hY : Y^2≤B0*G0)
    (h1 : 0≤s1) (h2 : 0≤s2) (h3 : 0≤s3) (h4 : 0≤s4)
    (e1 : S Y c*L2 Y≤s1^2) (e2 : (B0*G0-Y^2)*(S Y c+2/21*(2*s1+L2 Y)/G0)≤s2^2)
    (e3 : L5 Y≤s3^2) (e4 : L2 Y≤s4^2) : Bw Y c≤s2+25*Y/280*s3+s4/40 := by
  have hG : (0:ℝ)<G0 := by norm_num [G0]
  have r1 : Real.sqrt (S Y c*L2 Y)≤s1 := Real.sqrt_le_iff.mpr ⟨h1,e1⟩
  have hJ : J0 Y c≤2/21*(2*s1+L2 Y) := by
    unfold J0
    linarith
  have r2 : Real.sqrt ((B0*G0-Y^2)*(S Y c+J0 Y c/G0))≤s2 := by
    refine Real.sqrt_le_iff.mpr ⟨h2,le_trans ?_ e2⟩
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have h := div_le_div_of_nonneg_right hJ hG.le
    linarith
  have r3 : Real.sqrt (L5 Y)≤s3 := Real.sqrt_le_iff.mpr ⟨h3,e3⟩
  have r4 : Real.sqrt (L2 Y)≤s4 := Real.sqrt_le_iff.mpr ⟨h4,e4⟩
  have hc : 0≤25*Y/280 := by positivity
  have h5 := mul_le_mul_of_nonneg_left r3 hc
  unfold Bw
  linarith

/-- **Weighted two-point exclusion.** With the ordinary bound on the left
tail and the weighted bound on the right tail, rational ceilings `bl`, `bw`
with `M+bl+bw<2c` exclude `y≤Y`, `β≤b` for a configuration capped by `C≤M`. -/
theorem weighted_exclusion (hW : WeightedTailBound) (hf : Differentiable ℂ f)
    (K : LocalKnots f) (hleft : K.gap 0<K.gap 1) {C M : ℝ} (hCM : C≤M) (hM : M≤171/100)
    (hcap : K.Capped C) (h6 : 6≤K.gap 2/Nat.gcd (K.gap 2) (K.gap 1))
    (h7 : 7≤K.gap 1/Nat.gcd (K.gap 2) (K.gap 1)) {Y b c bl bw : ℝ}
    (hc : c∈Set.Icc (-1:ℝ) 1) (hY1 : Y<1) (hb1 : b<1) (h2Y : 2*Y^2≤M^2-2)
    (h2b : 2*b^2≤B0*G0) (hbl : B Y c (M^2-2)≤bl) (hbw : Bw b c≤bw) (hgap : M+bl+bw<2*c)
    (hy : y K≤Y) (hβ : β K≤b) : False := by
  have hT : C^2-2≤M^2-2 := by
    have h := pow_le_pow_left₀ (cap_nonneg hf K hcap) hCM 2
    linarith
  obtain ⟨θ,rfl⟩ := exists_angle hc
  have h := two_point_le_norm hf K hcap θ
  have h1 := norm_lowerTail_le hf K hleft hcap θ
  have h1' := B_mono (y_pos K).le hy hY1 hT h2Y hc
  have h2 := hW f hf K C (hCM.trans hM) hcap h6 h7 b θ hβ hb1 h2b
  linarith

/-- In the coincident case `d+D=E`, a ratio `(n+1)d≤E` gives reduced orders
`D/g≥n`, `E/g≥n+1` for `g=gcd(D,E)`. -/
theorem reduced_orders {d D E n : ℕ} (hd : 0<d) (hsum : d+D=E) (hn : (n+1)*d≤E) :
    n≤D/Nat.gcd D E ∧ n+1≤E/Nat.gcd D E := by
  have hgD : Nat.gcd D E∣D := Nat.gcd_dvd_left D E
  have hgE : Nat.gcd D E∣E := Nat.gcd_dvd_right D E
  have hDd : D+d=E := by omega
  have hgd : Nat.gcd D E∣d := (Nat.dvd_add_right hgD).mp (hDd ▸ hgE)
  have hle : Nat.gcd D E≤d := Nat.le_of_dvd hd hgd
  have hg0 : 0<Nat.gcd D E := Nat.gcd_pos_of_pos_right D (by omega)
  constructor
  · rw [Nat.le_div_iff_mul_le hg0]
    have h1 : n*Nat.gcd D E≤n*d := Nat.mul_le_mul_left n hle
    have h2 : (n+1)*d=n*d+d := by ring
    omega
  · rw [Nat.le_div_iff_mul_le hg0]
    exact (Nat.mul_le_mul_left (n+1) hle).trans hn

/-- Four-coefficient Parseval at the middle knot (no gap inequality):
`(r₀/r₁)^{2d}+2+(r₁/r₂)^{2D}≤C²`, i.e. `y^{2u}+β^{2v}≤C²-2`. -/
theorem middle_energy (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ}
    (hcap : K.Capped C) :
    ((K.radius 0/K.radius 1)^K.gap 0)^2+2+((K.radius 1/K.radius 2)^K.gap 2)^2≤C^2 := by
  have hd0 : (0:ℤ)<K.gap 0 := by exact_mod_cast K.gap_pos 0
  have hE0 : (0:ℤ)<K.gap 1 := by exact_mod_cast K.gap_pos 1
  have hD0 : (0:ℤ)<K.gap 2 := by exact_mod_cast K.gap_pos 2
  have v1 : ‖coefficient f (K.radius 1) (K.index 1) (-(K.gap 0:ℤ))‖=
      (K.radius 0/K.radius 1)^K.gap 0 := by
    have h := ThreeKnotProfiles.same_anchor_transport (K.radius_pos 0) (K.radius_pos 1)
      (isMax_zero_one K) (isMax_one_one K) (-(K.gap 0:ℤ))
    have ht := tied_lower K
    unfold knotCoefficients at ht
    rw [h,ht,norm_mul,norm_phase (isMax_zero_zero K).1,mul_one,Complex.norm_real,
      Real.norm_eq_abs,neg_neg,zpow_natCast,abs_of_nonneg (pow_nonneg (ratio_left_pos K).le _)]
  have v2 : ‖coefficient f (K.radius 1) (K.index 1) 0‖=1 := by
    have h := tied_zero_one K
    unfold knotCoefficients at h
    rw [h]
    exact norm_phase (isMax_one_one K).1
  have v3 : ‖coefficient f (K.radius 1) (K.index 1) (K.gap 1:ℤ)‖=1 := by
    have h := tied_gap_one K
    unfold knotCoefficients at h
    rw [h]
    exact norm_phase (isMax_one_two K).1
  have v4 : ‖coefficient f (K.radius 1) (K.index 1) ((K.gap 1:ℤ)+(K.gap 2:ℤ))‖=
      (K.radius 1/K.radius 2)^K.gap 2 := by
    have hidx : (K.index 1:ℤ)+((K.gap 1:ℤ)+(K.gap 2:ℤ))-(K.index 2:ℤ)=(K.gap 2:ℤ) := by
      rw [gap_one_cast K]
      ring
    have ht := anchor_unit (K.radius_pos 2) (isMax_two_three K) (K.index 2)
    rw [←gap_two_cast K] at ht
    rw [change_index f (K.radius 1) (K.index 1) (K.index 2),hidx,
      ThreeKnotProfiles.same_anchor_transport (K.radius_pos 2) (K.radius_pos 1)
        (isMax_two_two K) (isMax_one_two K),ht,norm_mul,norm_phase (isMax_two_three K).1,
      mul_one,Complex.norm_real,Real.norm_eq_abs,zpow_neg,←inv_zpow,inv_div,zpow_natCast,
      abs_of_nonneg (pow_nonneg (ratio_right_pos K).le _)]
  have n1 : -(K.gap 0:ℤ)∉({0,(K.gap 1:ℤ),(K.gap 1:ℤ)+(K.gap 2:ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have n2 : (0:ℤ)∉({(K.gap 1:ℤ),(K.gap 1:ℤ)+(K.gap 2:ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have n3 : (K.gap 1:ℤ)∉({(K.gap 1:ℤ)+(K.gap 2:ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  have h := coefficient_energy hf (K.radius_pos 1) (isMax_one_one K) (hcap 1) (K.index 1)
    ({-(K.gap 0:ℤ),0,(K.gap 1:ℤ),(K.gap 1:ℤ)+(K.gap 2:ℤ)} : Finset ℤ)
  rw [Finset.sum_insert n1,Finset.sum_insert n2,Finset.sum_insert n3,Finset.sum_singleton,
    v1,v2,v3,v4] at h
  simp only [one_pow] at h
  linarith

/-- `B(.72⁸,.94;T)≤7/200` (left bound of the weighted boxes). -/
theorem B_box_left : B ((72/100)^8) (94/100) ((171/100)^2-2)≤7/200 :=
  B_le_of_sq_le (by norm_num) (by norm_num [S])

/-- `B_w(.87⁸,.94)≤16/125` (right bound of the weighted boxes). -/
theorem Bw_box_right : Bw ((87/100)^8) (94/100)≤16/125 := by
  have h := Bw_le (Y:=(87/100)^8) (c:=94/100) (s1:=223/1000000) (s2:=63037/500000)
    (s3:=63/15625) (s4:=331/250000) (by norm_num) (by norm_num [B0,G0]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [S,L2])
    (by norm_num [S,L2,B0,G0]) (by norm_num [L5]) (by norm_num [L2])
  refine h.trans ?_
  norm_num

/-- **Weighted boxes of Table S** (tex 531): in the coincident case with
`u=d/E≤.08`, the ceilings `y≤.72⁸`, `β≤.87⁸` are impossible; the lower
two-point value at `c=.94` is at least `1.88-7/200-16/125=1.717>C₁`. -/
theorem weighted_box_exclusion (hW : WeightedTailBound) (hf : Differentiable ℂ f)
    (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) (hu : 100*K.gap 0≤8*K.gap 1) :
    ¬(y K≤(72/100)^8 ∧ β K≤(87/100)^8) := by
  rintro ⟨hy,hβ⟩
  have hd := K.gap_pos 0
  have hD := K.gap_pos 2
  obtain ⟨h11,h12⟩ := reduced_orders (n:=11) hd hsum (by omega)
  exact weighted_exclusion hW hf K (by omega) hC le_rfl hcap (le_trans (by norm_num) h11)
    (le_trans (by norm_num) h12) (c:=94/100) ⟨by norm_num,by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [B0,G0]) B_box_left Bw_box_right (by norm_num)
    hy hβ

/-- The weighted boxes in the box parameters `a=y^{1/8}`, `b=β^{1/8}`. -/
theorem weighted_box_exclusion_roots (hW : WeightedTailBound) (hf : Differentiable ℂ f)
    (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ} (hC : C≤171/100)
    (hcap : K.Capped C) (hu : 100*K.gap 0≤8*K.gap 1) {a b : ℝ} (ha0 : 0≤a) (hb0 : 0≤b)
    (hay : a^8=y K) (hbβ : b^8=β K) : ¬(a≤72/100 ∧ b≤87/100) := by
  rintro ⟨ha,hb⟩
  refine weighted_box_exclusion hW hf K hsum hC hcap hu ⟨?_,?_⟩
  · rw [←hay]
    exact pow_le_pow_left₀ ha0 ha 8
  · rw [←hbβ]
    exact pow_le_pow_left₀ hb0 hb 8

/-- The ratio bound `u≤.08` for real `u=d/E` in natural-number form. -/
theorem gap_ratio_nat {d E : ℕ} (h : (d:ℝ)≤8/100*(E:ℝ)) : 100*d≤8*E := by
  have h2 : (100:ℝ)*d≤8*E := by linarith
  exact_mod_cast h2

/-! ### The bootstrap of tex 499-508 -/

theorem B_boot1 :
    B (15177/100000) (915/1000) ((85459/50000)^2-2)≤94468947/2000000000 :=
  B_le_of_sq_le (by norm_num) (by norm_num [S])

theorem Bw_boot1 : Bw (27/100) (915/1000)≤
    733774007/10000000000+25*(27/100)/280*(14902377/10000000000)+2011821/5000000000/40 :=
  Bw_le (s1:=1197/31250000) (by norm_num) (by norm_num [B0,G0]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [S,L2]) (by norm_num [S,L2,B0,G0])
    (by norm_num [L5]) (by norm_num [L2])

theorem B_boot2 :
    B (228/10000) (95/100) ((85459/50000)^2-2)≤126784321/10000000000 :=
  B_le_of_sq_le (by norm_num) (by norm_num [S])

theorem Bw_boot2 : Bw (425/1000) (95/100)≤
    1770880197/10000000000+25*(425/1000)/280*(30636087/2000000000)+13020337/2000000000/40 :=
  Bw_le (s1:=8234731/5000000000) (by norm_num) (by norm_num [B0,G0]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [S,L2])
    (by norm_num [S,L2,B0,G0]) (by norm_num [L5]) (by norm_num [L2])

theorem B_boot3 :
    B (101/100000) (955/1000) ((85459/50000)^2-2)≤6000207/10000000000 :=
  B_le_of_sq_le (by norm_num) (by norm_num [S])

theorem Bw_boot3 : Bw (46/100) (955/1000)≤
    497078641/2500000000+25*(46/100)/280*(23196147/1000000000)+26675569/2500000000/40 :=
  Bw_le (s1:=31262967/10000000000) (by norm_num) (by norm_num [B0,G0]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [S,L2])
    (by norm_num [S,L2,B0,G0]) (by norm_num [L5]) (by norm_num [L2])

/-- Real-number core of the bootstrap: with `A=y^{2u}`, `Q=β^{2v}`,
`A+Q≤T₀`, `y≤A²³`, `β²≤Q`, the three tests of the table force `y≤.00038`. -/
theorem bootstrap_core {A Q yv bv Cc : ℝ} (hA0 : 0≤A) (hme : A+2+Q≤Cc^2)
    (hC2 : Cc^2≤(85459/50000)^2) (hyA : yv≤A^23) (hbQ : bv^2≤Q) (hb0 : 0≤bv)
    (t1 : yv≤15177/100000 → ¬(bv≤27/100)) (t2 : yv≤228/10000 → ¬(bv≤425/1000))
    (t3 : yv≤101/100000 → ¬(bv≤46/100)) : yv≤38/100000 := by
  have step : ∀ b : ℝ, 0≤b → b≤bv → A≤(85459/50000)^2-2-b^2 := by
    intro b hb0' hb
    have h := pow_le_pow_left₀ hb0' hb 2
    linarith
  have pw : ∀ t : ℝ, A≤t → yv≤t^23 := fun t ht => hyA.trans (pow_le_pow_left₀ hA0 ht 23)
  have y1 : yv≤15177/100000 := by
    have h := pw _ (step 0 le_rfl hb0)
    have hn : (((85459/50000:ℝ))^2-2-0^2)^23≤15177/100000 := by norm_num
    exact h.trans hn
  have b1 : (27/100:ℝ)≤bv := le_of_lt (not_le.mp (t1 y1))
  have y2 : yv≤228/10000 := by
    have h := pw _ (step _ (by norm_num) b1)
    have hn : (((85459/50000:ℝ))^2-2-(27/100)^2)^23≤228/10000 := by norm_num
    exact h.trans hn
  have b2 : (425/1000:ℝ)≤bv := le_of_lt (not_le.mp (t2 y2))
  have y3 : yv≤101/100000 := by
    have h := pw _ (step _ (by norm_num) b2)
    have hn : (((85459/50000:ℝ))^2-2-(425/1000)^2)^23≤101/100000 := by norm_num
    exact h.trans hn
  have b3 : (46/100:ℝ)≤bv := le_of_lt (not_le.mp (t3 y3))
  have h := pw _ (step _ (by norm_num) b3)
  have hn : (((85459/50000:ℝ))^2-2-(46/100)^2)^23≤38/100000 := by norm_num
  exact h.trans hn

/-- **Bootstrap** (tex 499-508): in the coincident case `d+D=E`, a
configuration capped below `C₀` cannot have `u=d/E≤1/46`. -/
theorem bootstrap_left (hW : WeightedTailBound) (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ} (hC : C<85459/50000) (hcap : K.Capped C) :
    ¬(46*K.gap 0≤K.gap 1) := by
  intro hu
  have hd := K.gap_pos 0
  have hD := K.gap_pos 2
  have hleft : K.gap 0<K.gap 1 := by omega
  have hright : K.gap 2<K.gap 1 := by omega
  obtain ⟨h45,h46⟩ := reduced_orders (n:=45) hd hsum (by omega)
  have h6 : 6≤K.gap 2/Nat.gcd (K.gap 2) (K.gap 1) := le_trans (by norm_num) h45
  have h7 : 7≤K.gap 1/Nat.gcd (K.gap 2) (K.gap 1) := le_trans (by norm_num) h46
  have hC0 := cap_nonneg hf K hcap
  have hme := middle_energy hf K hcap
  have hp0 := ratio_left_pos K
  have hp1 := ratio_left_lt_one K
  have hq0 := ratio_right_pos K
  have hq1 := ratio_right_lt_one K
  have hexp : K.gap 0*(2*23)≤K.gap 1 := by omega
  have hyA : y K≤(((K.radius 0/K.radius 1)^K.gap 0)^2)^23 := by
    rw [←pow_mul,←pow_mul]
    exact pow_le_pow_of_le_one hp0.le hp1.le hexp
  have hbQ : (β K)^2≤((K.radius 1/K.radius 2)^K.gap 2)^2 :=
    pow_le_pow_left₀ (β_pos K).le (pow_le_pow_of_le_one hq0.le hq1.le hright.le) 2
  have hC2 : C^2≤(85459/50000)^2 := pow_le_pow_left₀ hC0 hC.le 2
  have hM : (85459/50000:ℝ)≤171/100 := by norm_num
  have hc1 : (915/1000:ℝ)∈Set.Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hc2 : (95/100:ℝ)∈Set.Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hc3 : (955/1000:ℝ)∈Set.Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hy := bootstrap_core (sq_nonneg _) hme hC2 hyA hbQ (β_pos K).le
    (fun hy hb => weighted_exclusion hW hf K hleft hC.le hM hcap h6 h7 hc1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [B0,G0]) B_boot1 Bw_boot1 (by norm_num) hy hb)
    (fun hy hb => weighted_exclusion hW hf K hleft hC.le hM hcap h6 h7 hc2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [B0,G0]) B_boot2 Bw_boot2 (by norm_num) hy hb)
    (fun hy hb => weighted_exclusion hW hf K hleft hC.le hM hcap h6 h7 hc3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [B0,G0]) B_boot3 Bw_boot3 (by norm_num) hy hb)
  have hlow := y_gt hf K hright hC.le hcap
  linarith

/-- **Bootstrap, reversed** (finite Taylor reversal): `v=D/E≤1/46` is
impossible as well. -/
theorem bootstrap_right (hW : WeightedTailBound) (hf : Differentiable ℂ f)
    (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ} (hC : C<85459/50000)
    (hcap : K.Capped C) : ¬(46*K.gap 2≤K.gap 1) := by
  intro hv
  obtain ⟨M,hCM,hM⟩ := exists_between hC
  obtain ⟨g,hg,K',hcap',hgaps,-⟩ := K.exists_reversed hf hCM hcap
  have h0 : (0:Fin 3).rev=2 := by decide
  have h1 : (1:Fin 3).rev=1 := by decide
  have h2 : (2:Fin 3).rev=0 := by decide
  refine bootstrap_left hW hg K' ?_ hM hcap' ?_
  · rw [hgaps 0,hgaps 1,hgaps 2,h0,h1,h2]
    omega
  · rw [hgaps 0,hgaps 1,h0,h1]
    exact hv

/-- **Bootstrap, both sides**: in the coincident case under a cap below
`C₀`, `u>1/46` and `v>1/46`. -/
theorem bootstrap (hW : WeightedTailBound) (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ} (hC : C<85459/50000) (hcap : K.Capped C) :
    K.gap 1<46*K.gap 0 ∧ K.gap 1<46*K.gap 2 :=
  ⟨not_le.mp (bootstrap_left hW hf K hsum hC hcap),
    not_le.mp (bootstrap_right hW hf K hsum hC hcap)⟩

end
end Erdos513.PeakWeighted
