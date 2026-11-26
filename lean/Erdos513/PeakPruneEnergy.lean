/- The energy prunes of Table S (Section 9.3, tex 530). Parseval at the middle
knot for the four tied coefficients of ANY local configuration gives
`(r₀/r₁)^{2d}+(r₁/r₂)^{2D}≤C²-2`. For the eight integer models the model
exponents `r≥hd/E`, `s₁≥hD/E` give `a^{2r}+b^{2s₁}≤T`; for the ninth model
`a^{16u}+b^{16(1-u)}≤T` exactly. Here `T=C₁²-2`, `C₁=171/100`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 9.1 and 9.3. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropPruneMiddle
import Erdos513.PeakRadialExclusions
import Erdos513.PeakModelNine

namespace Erdos513.PeakPrune
open ThreeKnotProfiles LocalKnotsDuality PeakModelParameters
noncomputable section

variable {f : ℂ → ℂ}

/-- Four-coefficient Parseval bound at the middle knot, for any local
configuration and any cap: the two exterior tied coefficients have sizes
`(r₀/r₁)^d` and `(r₁/r₂)^D`, the two ties of the middle knot have size one. -/
theorem middle_energy (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ}
    (hcap : K.Capped C) :
    ((K.radius 0/K.radius 1)^K.gap 0)^2+2+((K.radius 1/K.radius 2)^K.gap 2)^2≤C^2 := by
  have hd := K.gap_pos 0
  have hE := K.gap_pos 1
  have hD := K.gap_pos 2
  have n0 : -(K.gap 0:ℤ)∉({0,(K.gap 1:ℤ),(K.gap 1:ℤ)+(K.gap 2:ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have n1 : (0:ℤ)∉({(K.gap 1:ℤ),(K.gap 1:ℤ)+(K.gap 2:ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have n2 : (K.gap 1:ℤ)∉({(K.gap 1:ℤ)+(K.gap 2:ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  have h := PeakRadial.coefficient_energy hf (K.radius_pos 1) (isMax_one_one K) (hcap 1)
    (K.index 1) ({-(K.gap 0:ℤ),0,(K.gap 1:ℤ),(K.gap 1:ℤ)+(K.gap 2:ℤ)} : Finset ℤ)
  have c0 := DropPrune.middle_left K
  have c1 := tied_zero_one K
  have c2 := tied_gap_one K
  have c3 := DropPrune.middle_right K
  unfold knotCoefficients at c0 c1 c2 c3
  rw [Finset.sum_insert n0,Finset.sum_insert n1,Finset.sum_insert n2,Finset.sum_singleton,
    c0,c1,c2,c3] at h
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,DropPrune.norm_phase_index,mul_one,
    sq_abs,one_pow] at h
  linarith

/-- For a base in `(0,1]`: `(x^(E/h))^r≤x^d` when `dh≤rE`. -/
theorem rpow_div_pow_le {x : ℝ} (hx0 : 0<x) (hx1 : x≤1) {d E h r : ℕ} (hh : 0<h)
    (hd : d*h≤r*E) : (x^((E:ℝ)/(h:ℝ)))^r≤x^d := by
  have hh' : (0:ℝ)<(h:ℝ) := Nat.cast_pos.mpr hh
  have hc : ((d*h:ℕ):ℝ)≤((r*E:ℕ):ℝ) := Nat.cast_le.mpr hd
  push_cast at hc
  have hle : (d:ℝ)≤(E:ℝ)/(h:ℝ)*(r:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hh']
    linarith
  have h1 : (x^((E:ℝ)/(h:ℝ)))^r=x^((E:ℝ)/(h:ℝ)*(r:ℝ)) := by
    rw [Real.rpow_mul hx0.le,Real.rpow_natCast]
  have h2 : x^d=x^(d:ℝ) := (Real.rpow_natCast x d).symm
  rw [h1,h2]
  exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hle

/-- **Energy bound of the integer models** (tex 530): if the model exponents
`r`, `s` are ceilings of the actual ones (`dh≤rE`, `Dh≤sE`), then
`a^{2r}+b^{2s}≤T` with `a=(r₀/r₁)^{E/h}`, `b=(r₁/r₂)^{E/h}`. -/
theorem energy_of_ceilings (hf : Differentiable ℂ f) (K : LocalKnots f) {h r s : ℕ}
    (hh : 0<h) (hH : K.gap 0*h≤r*K.gap 1) (hG : K.gap 2*h≤s*K.gap 1) {C : ℝ}
    (hC : C≤171/100) (hcap : K.Capped C) :
    (a K h)^(2*r)+(b K h)^(2*s)≤(171/100)^2-2 := by
  have hm := middle_energy hf K hcap
  have hT := PeakRadial.budget_le hf K hC hcap
  have ha : (a K h)^r≤(K.radius 0/K.radius 1)^K.gap 0 :=
    rpow_div_pow_le (PeakRadial.ratio_left_pos K) (PeakRadial.ratio_left_lt_one K).le hh hH
  have hb : (b K h)^s≤(K.radius 1/K.radius 2)^K.gap 2 :=
    rpow_div_pow_le (PeakRadial.ratio_right_pos K) (PeakRadial.ratio_right_lt_one K).le hh hG
  have ha2 := pow_le_pow_left₀ (pow_nonneg (a_pos K h).le r) ha 2
  have hb2 := pow_le_pow_left₀ (pow_nonneg (b_pos K h).le s) hb 2
  rw [pow_mul',pow_mul']
  linarith

/-- `a⁸=y` for the parameter of the ninth model. -/
theorem a_pow_eight (K : LocalKnots f) : (a K 8)^8=PeakRadial.y K := by
  have h := PeakModelNine.a_rpow K (s:=((8:ℕ):ℝ)) (m:=(K.gap 1:ℤ)) (by push_cast; ring)
  rw [Real.rpow_natCast,zpow_natCast] at h
  exact h

/-- `b⁸=β` for the parameter of the ninth model. -/
theorem b_pow_eight (K : LocalKnots f) : (b K 8)^8=PeakRadial.β K := by
  have h := PeakModelNine.b_rpow K (s:=((8:ℕ):ℝ)) (m:=(K.gap 1:ℤ)) (by push_cast; ring)
  rw [Real.rpow_natCast,zpow_natCast] at h
  exact h

/-- **Central energy bound of the ninth model** (tex 530): in the coincident
case `d+D=E`, with `u=d/E`, `a^{16u}+b^{16(1-u)}≤T` (real powers; these are
exactly the squares of the two exterior tied coefficients). -/
theorem central_energy (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ} (hC : C≤171/100) (hcap : K.Capped C) :
    (a K 8)^(16*PeakModelNine.u K)+(b K 8)^(16*(1-PeakModelNine.u K))≤(171/100)^2-2 := by
  have hm := middle_energy hf K hcap
  have hT := PeakRadial.budget_le hf K hC hcap
  have hu := PeakModelNine.gap_mul_u K
  have hs : (K.gap 0:ℝ)+(K.gap 2:ℝ)=(K.gap 1:ℝ) := by exact_mod_cast hsum
  have e1 : (K.gap 1:ℝ)/8*(16*PeakModelNine.u K)=(((K.gap 0*2:ℕ):ℤ):ℝ) := by
    push_cast
    linear_combination 2*hu
  have e2 : (K.gap 1:ℝ)/8*(16*(1-PeakModelNine.u K))=(((K.gap 2*2:ℕ):ℤ):ℝ) := by
    push_cast
    linear_combination (-2)*hu+(-2)*hs
  have ha := PeakModelNine.a_rpow K e1
  have hb := PeakModelNine.b_rpow K e2
  rw [zpow_natCast,pow_mul] at ha hb
  rw [ha,hb]
  linarith

end
end Erdos513.PeakPrune
