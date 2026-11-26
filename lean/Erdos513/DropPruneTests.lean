/- Rational, kernel-checkable prune tests for a Table D box
`[a_lo,a_hi]×[b_lo,b_hi]×[t_lo,t_hi]` and their soundness: an accepted box
contains the parameter point of no capped equal-gap/drop configuration of the
model. The tests mirror tex 570-575 and the independent audit
`audit/arithmetic_gaps/verify_sd_geometry_prunes.py` (`check_d_prune`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropPruneKnown
import Erdos513.DropPruneRoots

namespace Erdos513.DropPrune
open SurrogateDModels DropParameters
noncomputable section

variable {f : ℂ → ℂ}

/-- `p` lies in the closed box with lower corner `lo` and upper corner `hi`
(coordinates `a,b,t` in this order). -/
def InBox (lo hi : Fin 3 → ℚ) (p : Fin 3 → ℝ) : Prop := ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)

theorem eta_nonneg' (m : Model) : 0≤eta m := by
  cases m <;> norm_num [eta]

/-- Energy prune test (tex 570): `a_lo^{2h}+b_lo^{2r}>C₀²-2`. -/
def energyPrune (m : Model) (lo _hi : Fin 3 → ℚ) : Bool :=
  decide (0≤lo 0 ∧ 0≤lo 1 ∧ (85459/50000:ℚ)^2-2<lo 0^(2*height m)+lo 1^(2*ceiling m))

/-- Soundness of the energy prune. -/
theorem energyPrune_sound (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (lo hi : Fin 3 → ℚ)
    (h : energyPrune (model K) lo hi=true) : ¬InBox lo hi (point K) := by
  intro hbox
  obtain ⟨ha0,hb0,hlt⟩ := of_decide_eq_true h
  have hen := energy hf K hd hE hcap
  have ha : (lo 0:ℝ)≤a K := (hbox 0).1
  have hb : (lo 1:ℝ)≤b K := (hbox 1).1
  have ha0' : (0:ℝ)≤(lo 0:ℝ) := by exact_mod_cast ha0
  have hb0' : (0:ℝ)≤(lo 1:ℝ) := by exact_mod_cast hb0
  have h1 := pow_le_pow_left₀ ha0' ha (2*height (model K))
  have h2 := pow_le_pow_left₀ hb0' hb (2*ceiling (model K))
  have hlt' : (85459/50000:ℝ)^2-2<
      (lo 0:ℝ)^(2*height (model K))+(lo 1:ℝ)^(2*ceiling (model K)) := by
    have h0 := (Rat.cast_lt (K:=ℝ)).mpr hlt
    push_cast at h0
    linarith
  linarith

/-- Rational evaluation of the paper's bound of the test mean, with upward
roots in every place where a root is needed and a supplied lower variance `V`. -/
def knownBoundQ (η X Y V : ℚ) : ℚ :=
  sqrtUpQ (2+X^2+Y^2)-
    V/(2*sqrtUpQ (2+X^2+Y^2)*(sqrtUpQ ((2+X)^2+Y^2)+sqrtUpQ (2+X^2+Y^2))^2)-
    η*(2+X^2)*Y^2/(((2+X)^2+Y^2)*sqrtUpQ ((2+X)^2+Y^2))

/-- Directed version of the bound: upper roots and a lower variance only
increase it. -/
theorem knownBound_le {η X Y c V sn sm : ℝ} (hη : 0≤η) (hX : 0≤X) (hV0 : 0≤V)
    (hV : V≤knownV X c) (hsn : Real.sqrt (knownN X Y)≤sn)
    (hsm : Real.sqrt (knownM X Y)≤sm) :
    knownBound η X Y c≤sn-V/(2*sn*(sm+sn)^2)-η*(2+X^2)*Y^2/(((2+X)^2+Y^2)*sm) := by
  have hN := knownN_pos X Y
  have hM := knownM_pos hX Y
  have hn := Real.sqrt_pos.mpr hN
  have hμ := Real.sqrt_pos.mpr hM
  have hpos : 0<2*Real.sqrt (knownN X Y)*
      (Real.sqrt (knownM X Y)+Real.sqrt (knownN X Y))^2 :=
    mul_pos (mul_pos two_pos hn) (pow_pos (add_pos hμ hn) 2)
  have hden : 2*Real.sqrt (knownN X Y)*(Real.sqrt (knownM X Y)+Real.sqrt (knownN X Y))^2≤
      2*sn*(sm+sn)^2 := by
    have h1 := pow_le_pow_left₀ (add_pos hμ hn).le (add_le_add hsm hsn) 2
    have h2 : 0≤(Real.sqrt (knownM X Y)+Real.sqrt (knownN X Y))^2 := sq_nonneg _
    have h3 : 0≤sn := hn.le.trans hsn
    nlinarith [mul_le_mul hsn h1 h2 h3]
  have h1 : V/(2*sn*(sm+sn)^2)≤knownV X c/
      (2*Real.sqrt (knownN X Y)*(Real.sqrt (knownM X Y)+Real.sqrt (knownN X Y))^2) :=
    (div_le_div_of_nonneg_left hV0 hpos hden).trans
      (div_le_div_of_nonneg_right hV hpos.le)
  have hnum : 0≤η*(2+X^2)*Y^2 := by positivity
  have h2 : η*(2+X^2)*Y^2/(((2+X)^2+Y^2)*sm)≤
      η*(2+X^2)*Y^2/(knownM X Y*Real.sqrt (knownM X Y)) :=
    div_le_div_of_nonneg_left hnum (mul_pos hM hμ) (mul_le_mul_of_nonneg_left hsm hM.le)
  unfold knownBound
  linarith

/-- The rational bound dominates the real one. -/
theorem knownBound_le_cast {η X Y V : ℚ} {c : ℝ} (hη : 0≤η) (hX : 0≤X) (hV0 : 0≤V)
    (hV : (V:ℝ)≤knownV (X:ℝ) c) :
    knownBound (η:ℝ) (X:ℝ) (Y:ℝ) c≤(knownBoundQ η X Y V:ℝ) := by
  have hN : ((2+X^2+Y^2:ℚ):ℝ)=knownN (X:ℝ) (Y:ℝ) := by
    unfold knownN
    norm_cast
  have hM : (((2+X)^2+Y^2:ℚ):ℝ)=knownM (X:ℝ) (Y:ℝ) := by
    unfold knownM
    norm_cast
  have hsn := sqrt_le_sqrtUpQ (q:=2+X^2+Y^2) (by positivity)
  have hsm := sqrt_le_sqrtUpQ (q:=(2+X)^2+Y^2) (by positivity)
  rw [hN] at hsn
  rw [hM] at hsm
  have h := knownBound_le (η:=(η:ℝ)) (X:=(X:ℝ)) (Y:=(Y:ℝ)) (c:=c) (by exact_mod_cast hη)
    (by exact_mod_cast hX) (by exact_mod_cast hV0) hV hsn hsm
  refine h.trans (le_of_eq ?_)
  unfold knownBoundQ
  norm_cast

/-- Known-test prune (tex 570-575): with `X=a_lo^h`, `Y=b_lo^r`, the lower
variance from a lower cosine at the upper phase endpoint, and upward roots,
`C₀·bound<N`. -/
def knownPrune (m : Model) (lo hi : Fin 3 → ℚ) : Bool :=
  let X := lo 0^height m
  let Y := lo 1^ceiling m
  let V := max 0 (2*(1+2*X^2+2*X*cosPiLower (hi 2)))
  decide (0≤lo 0 ∧ 0≤lo 1 ∧ hi 2≤1 ∧ cosPiValid (hi 2)=true ∧
    (85459/50000)*knownBoundQ (eta m) X Y V<2+X^2+Y^2)

/-- Soundness of the known-test prune. -/
theorem knownPrune_sound (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (lo hi : Fin 3 → ℚ)
    (h : knownPrune (model K) lo hi=true) : ¬InBox lo hi (point K) := by
  intro hbox
  obtain ⟨ha0,hb0,ht1,hvalid,hlt⟩ := of_decide_eq_true h
  have ha : (lo 0:ℝ)≤a K := (hbox 0).1
  have hb : (lo 1:ℝ)≤b K := (hbox 1).1
  have ht : t K≤(hi 2:ℝ) := (hbox 2).2
  have ha0' : (0:ℝ)≤(lo 0:ℝ) := by exact_mod_cast ha0
  have hb0' : (0:ℝ)≤(lo 1:ℝ) := by exact_mod_cast hb0
  generalize hXq : lo 0^height (model K)=X at hlt
  generalize hYq : lo 1^ceiling (model K)=Y at hlt
  have hX0q : 0≤X := by
    rw [←hXq]
    exact pow_nonneg ha0 _
  have hX0 : (0:ℝ)≤(X:ℝ) := by exact_mod_cast hX0q
  have hX : (X:ℝ)≤(a K)^height (model K) := by
    rw [←hXq,Rat.cast_pow]
    exact pow_le_pow_left₀ ha0' ha _
  have hY0 : (0:ℝ)≤(Y:ℝ) := by
    rw [←hYq,Rat.cast_pow]
    exact pow_nonneg hb0' _
  have hY : (Y:ℝ)≤(b K)^ceiling (model K) := by
    rw [←hYq,Rat.cast_pow]
    exact pow_le_pow_left₀ hb0' hb _
  have hk := known_test hf K hd hE hcap hX0 hX hY0 hY
  have hcos : (cosPiLower (hi 2):ℝ)≤Real.cos (Real.pi*t K) := by
    refine (cosPiLower_le _ hvalid).trans ?_
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (t_nonneg K)
    · have h1 : ((hi 2:ℚ):ℝ)≤1 := by exact_mod_cast ht1
      exact mul_le_of_le_one_right Real.pi_pos.le h1
    · exact mul_le_mul_of_nonneg_left ht Real.pi_pos.le
  have hV : ((max 0 (2*(1+2*X^2+2*X*cosPiLower (hi 2))):ℚ):ℝ)≤
      knownV (X:ℝ) (Real.cos (Real.pi*t K)) := by
    rw [Rat.cast_max]
    apply max_le
    · rw [Rat.cast_zero]
      unfold knownV
      nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi*t K)) hX0,
        sq_nonneg ((X:ℝ)-1),sq_nonneg (X:ℝ)]
    · unfold knownV
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hcos hX0]
  have hbound := knownBound_le_cast (Y:=Y) (eta_nonneg' (model K)) hX0q (le_max_left _ _) hV
  have hlt' : (85459/50000:ℝ)*(knownBoundQ (eta (model K)) X Y
      (max 0 (2*(1+2*X^2+2*X*cosPiLower (hi 2)))):ℝ)<knownN (X:ℝ) (Y:ℝ) := by
    have h1 := (Rat.cast_lt (K:=ℝ)).mpr hlt
    unfold knownN
    push_cast at h1
    linarith
  have h3 := mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ)≤85459/50000)
  linarith

/-- Either prune. -/
def prune (m : Model) (lo hi : Fin 3 → ℚ) : Bool := energyPrune m lo hi || knownPrune m lo hi

theorem prune_sound (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (lo hi : Fin 3 → ℚ)
    (h : prune (model K) lo hi=true) : ¬InBox lo hi (point K) := by
  rcases Bool.or_eq_true_iff.mp h with h1|h1
  · exact energyPrune_sound hf K hd hE hcap lo hi h1
  · exact knownPrune_sound hf K hd hE hcap lo hi h1

/-- Box form (deliverable 3): if a test accepts the box for the model `m`, no
capped equal-gap/drop configuration of that model has its point in the box. -/
theorem prune_excludes (m : Model) (lo hi : Fin 3 → ℚ) (h : prune m lo hi=true)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (hm : model K=m) :
    ¬InBox lo hi (point K) := by
  subst hm
  exact prune_sound hf K hd hE hcap lo hi h

theorem energyPrune_excludes (m : Model) (lo hi : Fin 3 → ℚ) (h : energyPrune m lo hi=true)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (hm : model K=m) :
    ¬InBox lo hi (point K) := by
  subst hm
  exact energyPrune_sound hf K hd hE hcap lo hi h

theorem knownPrune_excludes (m : Model) (lo hi : Fin 3 → ℚ) (h : knownPrune m lo hi=true)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (hm : model K=m) :
    ¬InBox lo hi (point K) := by
  subst hm
  exact knownPrune_sound hf K hd hE hcap lo hi h

end
end Erdos513.DropPrune
