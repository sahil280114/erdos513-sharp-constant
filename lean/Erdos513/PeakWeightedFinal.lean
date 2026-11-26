/- The weighted tail bound `B_w` of equation `eq:weighted` (Section 9.1),
final step (tex 494-497): for weights of size at most `β^j|cos((j+1/2)θ)|`
with `β≤Y<1`, `2Y²≤B₀G₀`, the general estimate of `PeakWeightedTail` is at
most `B_w(Y,cos(θ/2))`, by the geometric tails `L₂`, `L₅`, monotonicity in
`g₀≤G₀`, and monotonicity of `β²(B₀G₀-β²)` for `β²≤Y²`. This proves
`ProfileTailBound` and hence `WeightedTailBound` with no hypothesis.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedTail
import Erdos513.PeakWeightedKnot
import Erdos513.PeakRadialSeries

namespace Erdos513.PeakWeighted
open Complex PlateauFourier
open scoped Real
noncomputable section

theorem Bw_nonneg {Y : ℝ} (hY0 : 0≤Y) (c : ℝ) : 0≤Bw Y c := by
  unfold Bw
  have h1 := Real.sqrt_nonneg ((B0*G0-Y^2)*(PeakTailDefs.S Y c+J0 Y c/G0))
  have h2 : 0≤25*Y/280*Real.sqrt (L5 Y) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h3 : 0≤Real.sqrt (L2 Y)/40 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  linarith

theorem sum_trunc_le {v : ℕ → ℝ} (hv : ∀ j, 0≤v j) (s N : ℕ) :
    ∑ j ∈ Finset.range N, trunc s v j≤∑ i ∈ Finset.range N, v (s+i) := by
  rcases le_total N s with h|h
  · have h0 : ∑ j ∈ Finset.range N, trunc s v j=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      unfold trunc
      rw [if_neg (by omega)]
    rw [h0]
    exact Finset.sum_nonneg (fun i _ => hv _)
  · obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range s, trunc s v x=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      unfold trunc
      rw [if_neg (by omega)]
    have h2 : ∑ x ∈ Finset.range M, trunc s v (s+x)=∑ x ∈ Finset.range M, v (s+x) := by
      apply Finset.sum_congr rfl
      intro x _
      exact trunc_of_le v (by omega)
    rw [h1,h2,zero_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => hv _)

/-- Geometric tails: if `u_j≤tY^{j+1}` then `Σ_{j≥s}u_j²≤t²Y^{2(s+1)}/(1-Y²)`. -/
theorem trunc_sq_sum_le {u : ℕ → ℝ} {t Y : ℝ} (hu0 : ∀ j, 0≤u j) (hY0 : 0≤Y) (hY1 : Y<1)
    (hu : ∀ j, u j≤t*Y^(j+1)) (s N : ℕ) :
    ∑ j ∈ Finset.range N, (trunc s u j)^2≤t^2*(Y^(2*(s+1))/(1-Y^2)) := by
  have hY2 : Y^2<1 := by nlinarith
  have hpt : ∀ j, (trunc s u j)^2≤trunc s (fun j => (t*Y^(j+1))^2) j := by
    intro j
    unfold trunc
    split_ifs with h
    · exact pow_le_pow_left₀ (hu0 j) (hu j) 2
    · norm_num
  have h1 := Finset.sum_le_sum (fun j (_ : j∈Finset.range N) => hpt j)
  have h2 : ∑ j ∈ Finset.range N, trunc s (fun j => (t*Y^(j+1))^2) j≤
      ∑ i ∈ Finset.range N, (t*Y^(s+i+1))^2 :=
    sum_trunc_le (fun j => sq_nonneg _) s N
  have h3 : ∑ i ∈ Finset.range N, (t*Y^(s+i+1))^2=
      t^2*Y^(2*(s+1))*∑ i ∈ Finset.range N, (Y^2)^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h4 : ∑ i ∈ Finset.range N, (Y^2)^i≤(1-Y^2)⁻¹ :=
    sum_le_hasSum _ (fun i _ => pow_nonneg (sq_nonneg Y) i)
      (hasSum_geometric_of_lt_one (sq_nonneg Y) hY2)
  have h5 := mul_le_mul_of_nonneg_left h4
    (mul_nonneg (sq_nonneg t) (pow_nonneg hY0 (2*(s+1))))
  refine h1.trans (h2.trans ?_)
  rw [h3]
  refine h5.trans (le_of_eq ?_)
  rw [div_eq_mul_inv]
  ring

/-- Monotonicity in `g≤G₀` and in `β=tY≤Y` of the first root (tex 496). -/
theorem first_term_alg {β Y t g S J : ℝ} (ht0 : 0≤t) (ht1 : t≤1) (hβ : β=t*Y)
    (hY : 2*Y^2≤B0*G0) (hgpos : 0<g) (hg2 : g≤G0) (hS0 : 0≤S) (hJ0 : 0≤J) :
    (B0-β^2*g⁻¹)*(t^2*(g*S+J))≤(B0*G0-Y^2)*(S+J*G0⁻¹) := by
  have hG0pos : (0:ℝ)<G0 := by norm_num [G0]
  have hB0 : (0:ℝ)≤B0 := by norm_num [B0]
  have ht2 : t^2≤1 := pow_le_one₀ ht0 ht1
  have hgi : g*g⁻¹=1 := mul_inv_cancel₀ hgpos.ne'
  have hGi : G0*G0⁻¹=1 := mul_inv_cancel₀ hG0pos.ne'
  have higG : G0⁻¹≤g⁻¹ := inv_anti₀ hgpos hg2
  have hiG0 : 0≤G0⁻¹ := inv_nonneg.mpr hG0pos.le
  have hx0 : 0≤β^2 := sq_nonneg β
  have hstep1 : (B0-β^2*g⁻¹)*(g*S+J)=(B0*g-β^2)*S+(B0-β^2*g⁻¹)*J := by
    linear_combination (-(β^2*S))*hgi
  have hstep2 : (B0*g-β^2)*S≤(B0*G0-β^2)*S :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hg2 hB0]) hS0
  have hstep3 : (B0-β^2*g⁻¹)*J≤(B0-β^2*G0⁻¹)*J :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left higG hx0]) hJ0
  have hstep4 : (B0*G0-β^2)*S+(B0-β^2*G0⁻¹)*J=(B0*G0-β^2)*(S+J*G0⁻¹) := by
    linear_combination (-(B0*J))*hGi
  have hstep5 : t^2*(B0*G0-β^2)≤B0*G0-Y^2 := by
    rw [hβ]
    have h1 : 0≤1-t^2 := by linarith
    have h3 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg Y)
    have h2 : 0≤B0*G0-Y^2-t^2*Y^2 := by linarith
    have h4 := mul_nonneg h1 h2
    linarith [h4]
  have hSJ : 0≤S+J*G0⁻¹ := add_nonneg hS0 (mul_nonneg hJ0 hiG0)
  have c2 : (B0-β^2*g⁻¹)*(t^2*(g*S+J))=t^2*((B0*g-β^2)*S+(B0-β^2*g⁻¹)*J) := by
    rw [←hstep1]
    ring
  have c3 := mul_le_mul_of_nonneg_left (add_le_add hstep2 hstep3) (sq_nonneg t)
  have c4 : t^2*((B0*G0-β^2)*S+(B0-β^2*G0⁻¹)*J)=t^2*(B0*G0-β^2)*(S+J*G0⁻¹) := by
    rw [hstep4]
    ring
  have c5 := mul_le_mul_of_nonneg_right hstep5 hSJ
  calc (B0-β^2*g⁻¹)*(t^2*(g*S+J))
      =t^2*((B0*g-β^2)*S+(B0-β^2*g⁻¹)*J) := c2
    _≤t^2*((B0*G0-β^2)*S+(B0-β^2*G0⁻¹)*J) := c3
    _=t^2*(B0*G0-β^2)*(S+J*G0⁻¹) := c4
    _≤(B0*G0-Y^2)*(S+J*G0⁻¹) := c5

/-- The projection cross term is at most `(25Y/280)√L₅` (tex 489). -/
theorem second_term_le {β Y t g r4 l5 : ℝ} (ht1 : t≤1) (hβ : β=t*Y) (hY0 : 0<Y)
    (hg1 : alpha≤g) (hr4 : r4≤t*l5) (hr40 : 0≤r4) (hl5 : 0≤l5) :
    β/g*(r4/40)≤25*Y/280*l5 := by
  have hgpos : 0<g := lt_of_lt_of_le alpha_pos hg1
  have hβY : β≤Y := by
    rw [hβ]
    have h := mul_le_mul_of_nonneg_right ht1 hY0.le
    linarith
  have hb : β/g≤200/57*Y := by
    rw [div_le_iff₀ hgpos]
    have h2 := mul_le_mul_of_nonneg_left hg1 hY0.le
    unfold alpha at h2
    linarith [h2,hβY]
  have h4' : r4/40≤l5/40 := by
    have h := mul_le_mul_of_nonneg_right ht1 hl5
    linarith
  have h := mul_le_mul hb h4' (div_nonneg hr40 (by norm_num)) (by linarith)
  linarith [h,mul_nonneg hY0.le hl5]

/-- Stage B, real-variable core (tex 494-497). -/
theorem stageB_core {β Y t g S n0 n4 n5 : ℝ} (ht0 : 0<t) (ht1 : t≤1) (hβ : β=t*Y)
    (hY0 : 0<Y) (hY1 : Y<1) (hY : 2*Y^2≤B0*G0) (hg1 : alpha≤g) (hg2 : g≤G0)
    (ha : 0≤B0-β^2/g) (hS0 : 0≤S) (h0 : n0≤t^2*S) (h4 : n4≤t^2*L5 Y) (h5 : n5≤t^2*L2 Y) :
    Real.sqrt ((B0-β^2/g)*(g*n0+2*(2/21)*(Real.sqrt n0*Real.sqrt n5)))+
      β/g*(Real.sqrt n4/40)+Real.sqrt n5/40≤
    Real.sqrt ((B0*G0-Y^2)*(S+2/21*(2*Real.sqrt (S*L2 Y)+L2 Y)/G0))+
      25*Y/280*Real.sqrt (L5 Y)+Real.sqrt (L2 Y)/40 := by
  have hgpos : 0<g := lt_of_lt_of_le alpha_pos hg1
  have hY2 : Y^2<1 := pow_lt_one₀ hY0.le hY1 (by norm_num)
  have hL2 : 0≤L2 Y := by
    unfold L2
    exact div_nonneg (pow_nonneg hY0.le _) (by linarith)
  have r0 : Real.sqrt n0≤t*Real.sqrt S := by
    have h := Real.sqrt_le_sqrt h0
    rwa [Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht0.le] at h
  have r5 : Real.sqrt n5≤t*Real.sqrt (L2 Y) := by
    have h := Real.sqrt_le_sqrt h5
    rwa [Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht0.le] at h
  have r4 : Real.sqrt n4≤t*Real.sqrt (L5 Y) := by
    have h := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht0.le] at h
  have s5 := Real.sqrt_nonneg n5
  have σ0 := Real.sqrt_nonneg S
  have l2 := Real.sqrt_nonneg (L2 Y)
  have T3 : Real.sqrt n5/40≤Real.sqrt (L2 Y)/40 := by
    have h := mul_le_mul_of_nonneg_right ht1 l2
    linarith
  have T2 := second_term_le ht1 hβ hY0 hg1 r4 (Real.sqrt_nonneg n4)
    (Real.sqrt_nonneg (L5 Y))
  have T1 : Real.sqrt ((B0-β^2/g)*(g*n0+2*(2/21)*(Real.sqrt n0*Real.sqrt n5)))≤
      Real.sqrt ((B0*G0-Y^2)*(S+2/21*(2*Real.sqrt (S*L2 Y)+L2 Y)/G0)) := by
    apply Real.sqrt_le_sqrt
    obtain ⟨J,hJ⟩ : ∃ J : ℝ, J=2/21*(2*Real.sqrt (S*L2 Y)+L2 Y) := ⟨_,rfl⟩
    have hJ0 : 0≤J := by
      rw [hJ]
      have h := Real.sqrt_nonneg (S*L2 Y)
      linarith
    have hJdef : 2*(2/21)*(Real.sqrt S*Real.sqrt (L2 Y))≤J := by
      rw [hJ,Real.sqrt_mul hS0]
      linarith
    have hinner : g*n0+2*(2/21)*(Real.sqrt n0*Real.sqrt n5)≤t^2*(g*S+J) := by
      have h1 : g*n0≤g*(t^2*S) := mul_le_mul_of_nonneg_left h0 hgpos.le
      have h2 : Real.sqrt n0*Real.sqrt n5≤(t*Real.sqrt S)*(t*Real.sqrt (L2 Y)) :=
        mul_le_mul r0 r5 s5 (mul_nonneg ht0.le σ0)
      have h3 := mul_le_mul_of_nonneg_left hJdef (sq_nonneg t)
      linarith [h1,h2,h3]
    have e1 : β^2/g=β^2*g⁻¹ := div_eq_mul_inv _ _
    have e2 : J/G0=J*G0⁻¹ := div_eq_mul_inv _ _
    rw [←hJ,e1,e2]
    rw [e1] at ha
    exact (mul_le_mul_of_nonneg_left hinner ha).trans
      (first_term_alg ht0.le ht1 hβ hY hgpos hg2 hS0 hJ0)
  linarith [T1,T2,T3]

/-- **Profile form of `eq:weighted`**, proved. -/
theorem profileTailBound : ProfileTailBound := by
  intro G hG hcap D E h6 h7 h0 hD1 Y θ hβY hY1 hY N w hw
  obtain ⟨ha,hA⟩ := tail_general hG hcap h6 h7 h0 hD1 N w
  obtain ⟨β,hβdef⟩ : ∃ β : ℝ, β=‖coeff G (-(E:ℤ))‖ := ⟨_,rfl⟩
  rw [←hβdef] at ha hA hβY hw
  have hβ0 : 0≤β := by
    rw [hβdef]
    exact norm_nonneg _
  rcases eq_or_lt_of_le hβ0 with hz|hβpos
  · have hw0 : ∀ j, w j=0 := by
      intro j
      have h := hw j
      rw [←hz,zero_pow (Nat.succ_ne_zero j),zero_mul] at h
      exact norm_le_zero_iff.mp h
    have hsum : ∑ j ∈ Finset.range N, w j*coeff G (((j:ℤ)+1)*(E:ℤ))=0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hw0 j,zero_mul])
    rw [hsum,norm_zero]
    exact Bw_nonneg (hβ0.trans hβY) _
  · have hY0 : 0<Y := lt_of_lt_of_le hβpos hβY
    have hYne := hY0.ne'
    obtain ⟨t,htdef⟩ : ∃ t : ℝ, t=β/Y := ⟨_,rfl⟩
    have ht0 : 0<t := by
      rw [htdef]
      exact div_pos hβpos hY0
    have ht1 : t≤1 := by
      rw [htdef]
      exact (div_le_one hY0).mpr hβY
    have hβ : β=t*Y := by
      rw [htdef]
      field_simp
    have hβp : ∀ j : ℕ, β^(j+1)≤t*Y^(j+1) := by
      intro j
      rw [hβ,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one ht0.le ht1 (Nat.succ_ne_zero j))
        (pow_nonneg hY0.le _)
    have hu1 : ∀ j, ‖w j‖≤t*Y^(j+1)*|Real.cos (((j:ℝ)+1+1/2)*θ)| := fun j =>
      (hw j).trans (mul_le_mul_of_nonneg_right (hβp j) (abs_nonneg _))
    have hu : ∀ j, ‖w j‖≤t*Y^(j+1) := fun j =>
      (hu1 j).trans (mul_le_of_le_one_right (mul_nonneg ht0.le (pow_nonneg hY0.le _))
        (Real.abs_cos_le_one _))
    have hu2 : ∀ j, ‖w j‖^2≤t^2*(Y^(2*(j+1))*Real.cos (((j:ℝ)+1+1/2)*θ)^2) := by
      intro j
      have h := pow_le_pow_left₀ (norm_nonneg (w j)) (hu1 j) 2
      have e : (t*Y^(j+1)*|Real.cos (((j:ℝ)+1+1/2)*θ)|)^2=
          t^2*(Y^(2*(j+1))*|Real.cos (((j:ℝ)+1+1/2)*θ)|^2) := by ring
      rw [e,sq_abs] at h
      exact h
    have hS := PeakRadial.hasSum_S hY0.le hY1 θ
    have hS0 : 0≤PeakTailDefs.S Y (Real.cos (θ/2)) :=
      HasSum.nonneg (fun m => mul_nonneg (pow_nonneg hY0.le _) (sq_nonneg _)) hS
    have hSle : ∑ j ∈ Finset.range N, Y^(2*(j+1))*Real.cos (((j:ℝ)+1+1/2)*θ)^2≤
        PeakTailDefs.S Y (Real.cos (θ/2)) :=
      sum_le_hasSum _ (fun m _ => mul_nonneg (pow_nonneg hY0.le _) (sq_nonneg _)) hS
    have hn0 : ∑ j ∈ Finset.range N, ‖w j‖^2≤t^2*PeakTailDefs.S Y (Real.cos (θ/2)) := by
      refine (Finset.sum_le_sum (fun j _ => hu2 j)).trans ?_
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hSle (sq_nonneg t)
    have hn4 : ∑ j ∈ Finset.range N, (trunc 4 (fun j => ‖w j‖) j)^2≤t^2*L5 Y := by
      have h := trunc_sq_sum_le (u:=fun j => ‖w j‖) (fun j => norm_nonneg _) hY0.le hY1 hu 4 N
      have e4 : Y^(2*(4+1))=Y^10 := by norm_num
      rw [e4] at h
      unfold L5
      exact h
    have hn5 : ∑ j ∈ Finset.range N, (trunc 5 (fun j => ‖w j‖) j)^2≤t^2*L2 Y := by
      have h := trunc_sq_sum_le (u:=fun j => ‖w j‖) (fun j => norm_nonneg _) hY0.le hY1 hu 5 N
      have e5 : Y^(2*(5+1))=Y^12 := by norm_num
      rw [e5] at h
      unfold L2
      exact h
    have hg2 : g0≤G0 := by
      unfold G0
      exact g0_le
    have hfin := stageB_core ht0 ht1 hβ hY0 hY1 hY alpha_le_g0 hg2 ha hS0 hn0 hn4 hn5
    refine hA.trans ?_
    unfold Bw J0
    exact hfin

/-- **The weighted tail bound of `eq:weighted`** for three local knots, with
no hypothesis: item 2 of stream `w2`. -/
theorem weightedTailBound : WeightedTailBound :=
  weightedTailBound_of_profile profileTailBound

end
end Erdos513.PeakWeighted
