/- The two-point test at one double knot (Section 9.1). Project the profile to
the residue class of the two tied indices, gauge both tied coefficients to
one, and take `(e^{-iθ/2}F(e^{iθ})+e^{iθ/2}F(e^{-iθ}))/2`. Its modulus is at
most the cap; the ties contribute `2cos(θ/2)` and the coefficients at
displacement `j≥1` on either side carry the weight `cos((j+1/2)θ)`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.ThreeKnotProfiles
import Erdos513.PlateauFourierExpansion
import Erdos513.PlateauTruncatedResidues

namespace Erdos513.PeakRadial
open Complex PlateauFourier PlateauEntireProjection ThreeKnotProfiles
open scoped Real
noncomputable section

variable {f : ℂ → ℂ}

/-- The unit gauge making both tied coefficients equal to one:
`gauge ω₀ ω₁ k=conj ω₀·(conj ω₁·ω₀)^k`. -/
def gauge (ω₀ ω₁ : ℂ) (k : ℤ) : ℂ := star ω₀*(star ω₁*ω₀)^k

/-- The two-point weight `cos((j+1/2)θ)` at displacement `j=m+1`. -/
def weight (θ : ℝ) (m : ℕ) : ℝ := Real.cos (((m:ℝ)+1+1/2)*θ)

theorem star_mul_self_of_norm_one {ω : ℂ} (h : ‖ω‖=1) : star ω*ω=1 := by
  rw [Complex.star_def,Complex.conj_mul',h]
  norm_num

theorem norm_gauge {ω₀ ω₁ : ℂ} (h0 : ‖ω₀‖=1) (h1 : ‖ω₁‖=1) (k : ℤ) :
    ‖gauge ω₀ ω₁ k‖=1 := by
  rw [gauge,norm_mul,norm_star,norm_zpow,norm_mul,norm_star,h0,h1]
  simp

theorem abs_weight_le_one (θ : ℝ) (m : ℕ) : |weight θ m|≤1 := Real.abs_cos_le_one _

theorem summable_cc (hf : Differentiable ℂ f) (r : ℝ) :
    Summable (fun k : ℤ => Mt51a.cc f r k) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa only [Mt51a.cc_natCast] using (Mt51a.hasSum_coeff hf (r:ℂ)).summable
  · have hz (k : ℕ) : Mt51a.cc f r (-((k:ℤ)+1))=0 := Mt51a.cc_of_neg r (by omega)
    simpa only [hz] using (summable_zero : Summable (fun _ : ℕ => (0:ℂ)))

/-- Pointwise Fourier inversion for the residue projection of an entire function. -/
theorem hasSum_residue (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r) (n : ℕ) {E : ℕ}
    (hE : 0<E) (γ : ℂ) (θ : ℝ) :
    HasSum (fun k : ℤ => Mt51a.cc f r ((n:ℤ)+(E:ℤ)*k)/γ*Fejer.character k θ)
      (residue f r γ E (n:ℤ) θ) := by
  haveI : NeZero E := ⟨hE.ne'⟩
  have hinj : Function.Injective (fun k : ℤ => (n:ℤ)+(E:ℤ)*k) := by
    intro a b h
    have h' : (n:ℤ)+(E:ℤ)*a=(n:ℤ)+(E:ℤ)*b := h
    have hE' : (E:ℤ)≠0 := by exact_mod_cast hE.ne'
    exact mul_left_cancel₀ hE' (add_left_cancel h')
  have hs : Summable (PlateauFourier.coeff (residue f r γ E (n:ℤ))) := by
    have h := ((summable_cc hf r).comp_injective hinj).div_const γ
    have he : PlateauFourier.coeff (residue f r γ E (n:ℤ))=
        fun k : ℤ => Mt51a.cc f r ((n:ℤ)+(E:ℤ)*k)/γ := funext (coeff_residue hf hr γ (n:ℤ))
    rw [he]
    exact h
  have h := PlateauFourierExpansion.hasSum_fourier
    (continuous_residue hf.continuous r γ E (n:ℤ))
    (PlateauTruncatedResidues.periodic_residue f r γ (n:ℤ)) hs θ
  simpa only [coeff_residue hf hr] using h

/-- The residue projection keeps the cap of the full profile. -/
theorem norm_residue_le (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r) {m : ℕ}
    (hm : Mt51a.IsMax f r m) {C : ℝ} (hcap : Mt51a.maxModulus f r≤C*Mt51a.maxTerm f r)
    (n : ℤ) {E : ℕ} (hE : 0<E) (θ : ℝ) :
    ‖residue f r (Mt51a.maxTerm f r:ℂ) E n θ‖≤C := by
  have hM := maxTerm_pos hr hm
  have hb : ∀ φ, ‖boundary f r (Mt51a.maxTerm f r:ℂ) φ‖≤C := fun φ =>
    norm_boundary_le hf.continuous hr.le (by exact_mod_cast hM.ne')
      (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM] using hcap) φ
  have hd : (0:ℝ)<E := Nat.cast_pos.mpr hE
  have hsum : ‖∑ j : Fin E, Fejer.character (-n) ((θ+2*π*(j:ℝ))/E)*
      boundary f r (Mt51a.maxTerm f r:ℂ) ((θ+2*π*(j:ℝ))/E)‖≤∑ _j : Fin E, C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul,Fejer.norm_character,one_mul]
    exact hb _
  have hC : (E:ℝ)⁻¹*∑ _j : Fin E, C=C := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      inv_mul_cancel_left₀ hd.ne']
  have hres : residue f r (Mt51a.maxTerm f r:ℂ) E n θ=(E:ℂ)⁻¹*∑ j : Fin E,
      Fejer.character (-n) ((θ+2*π*(j:ℝ))/E)*
        boundary f r (Mt51a.maxTerm f r:ℂ) ((θ+2*π*(j:ℝ))/E) := rfl
  rw [hres,norm_mul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd.le)).trans_eq hC

theorem character_add_arg (k : ℤ) (x y : ℝ) :
    Fejer.character k (x+y)=Fejer.character k x*Fejer.character k y := by
  unfold Fejer.character
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The two evaluation points combine into the cosine weight. -/
theorem two_point_kernel (k : ℤ) (θ : ℝ) :
    Complex.exp (-((θ/2:ℝ):ℂ)*I)*Fejer.character k θ+
      Complex.exp (((θ/2:ℝ):ℂ)*I)*Fejer.character k (-θ)=
      2*((Real.cos (((k:ℝ)-1/2)*θ):ℝ):ℂ) := by
  rw [Complex.ofReal_cos,Complex.two_cos]
  unfold Fejer.character
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 2 <;> push_cast <;> ring

theorem gauged_term (ω₀ w e₁ e₂ c q χ₁ χ₂ : ℂ) (hk : e₁*χ₁+e₂*χ₂=2*c) :
    c*(star ω₀*w*q)=star ω₀*(1/2)*(e₁*(q*(w*χ₁))+e₂*(q*(w*χ₂))) := by
  linear_combination (-(star ω₀*(1/2)*w*q))*hk

/-- The gauged two-point value: for any unit `ω₀,ω₁` the series of
`cos((k-1/2)θ)·gauge ω₀ ω₁ k·q_k` over all displacements `k` converges to a
number of modulus at most the cap. Here `q_k` is the coefficient of index
`n+kE` normalized by the maximum term. -/
theorem exists_gauged_value (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r) {m : ℕ}
    (hm : Mt51a.IsMax f r m) {C : ℝ} (hcap : Mt51a.maxModulus f r≤C*Mt51a.maxTerm f r)
    (n : ℕ) {E : ℕ} (hE : 0<E) {ω₀ ω₁ : ℂ} (h0 : ‖ω₀‖=1) (h1 : ‖ω₁‖=1) (θ : ℝ) :
    ∃ V : ℂ, ‖V‖≤C ∧ HasSum (fun k : ℤ => ((Real.cos (((k:ℝ)-1/2)*θ):ℝ):ℂ)*
      (gauge ω₀ ω₁ k*coefficient f r n ((E:ℤ)*k))) V := by
  have hwn : ‖star ω₁*ω₀‖=1 := by rw [norm_mul,norm_star,h0,h1,mul_one]
  have hexp : Complex.exp ((Complex.arg (star ω₁*ω₀):ℂ)*I)=star ω₁*ω₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I (star ω₁*ω₀)
    rwa [hwn,Complex.ofReal_one,one_mul] at h
  have hchar (k : ℤ) : Fejer.character k (Complex.arg (star ω₁*ω₀))=(star ω₁*ω₀)^k := by
    unfold Fejer.character
    rw [mul_assoc,Complex.exp_int_mul,hexp]
  have hs1 := hasSum_residue hf hr n hE (Mt51a.maxTerm f r:ℂ) (Complex.arg (star ω₁*ω₀)+θ)
  have hs2 := hasSum_residue hf hr n hE (Mt51a.maxTerm f r:ℂ) (Complex.arg (star ω₁*ω₀)+(-θ))
  have hb1 := norm_residue_le hf hr hm hcap (n:ℤ) hE (Complex.arg (star ω₁*ω₀)+θ)
  have hb2 := norm_residue_le hf hr hm hcap (n:ℤ) hE (Complex.arg (star ω₁*ω₀)+(-θ))
  have hn₁ : ‖Complex.exp (-((θ/2:ℝ):ℂ)*I)‖=1 := by
    rw [show -((θ/2:ℝ):ℂ)*I=((-(θ/2):ℝ):ℂ)*I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hn₂ : ‖Complex.exp (((θ/2:ℝ):ℂ)*I)‖=1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨star ω₀*(1/2)*
    (Complex.exp (-((θ/2:ℝ):ℂ)*I)*
        residue f r (Mt51a.maxTerm f r:ℂ) E (n:ℤ) (Complex.arg (star ω₁*ω₀)+θ)+
      Complex.exp (((θ/2:ℝ):ℂ)*I)*
        residue f r (Mt51a.maxTerm f r:ℂ) E (n:ℤ) (Complex.arg (star ω₁*ω₀)+(-θ))),?_,?_⟩
  · have hsum : ‖Complex.exp (-((θ/2:ℝ):ℂ)*I)*
          residue f r (Mt51a.maxTerm f r:ℂ) E (n:ℤ) (Complex.arg (star ω₁*ω₀)+θ)+
        Complex.exp (((θ/2:ℝ):ℂ)*I)*
          residue f r (Mt51a.maxTerm f r:ℂ) E (n:ℤ) (Complex.arg (star ω₁*ω₀)+(-θ))‖≤C+C := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul,hn₁,one_mul]
        exact hb1
      · rw [norm_mul,hn₂,one_mul]
        exact hb2
    have h2 : ‖(1/2:ℂ)‖=1/2 := by norm_num
    rw [norm_mul,norm_mul,norm_star,h0,h2,one_mul]
    linarith
  · refine (((hs1.mul_left (Complex.exp (-((θ/2:ℝ):ℂ)*I))).add
      (hs2.mul_left (Complex.exp (((θ/2:ℝ):ℂ)*I)))).mul_left (star ω₀*(1/2))).congr_fun ?_
    intro k
    rw [character_add_arg,character_add_arg,hchar]
    exact gauged_term _ _ _ _ _ _ _ _ (two_point_kernel k θ)

/-- All gauged two-point terms of a double knot with tied indices `n,n+E`,
indexed by the signed displacement `k`. -/
def twoPointTerm (f : ℂ → ℂ) (r : ℝ) (n E : ℕ) (θ : ℝ) (k : ℤ) : ℂ :=
  ((Real.cos (((k:ℝ)-1/2)*θ):ℝ):ℂ)*
    (gauge (phase f n) (phase f (n+E)) k*coefficient f r n ((E:ℤ)*k))

theorem twoPointTerm_zero {r : ℝ} (hr : 0<r) {n : ℕ} (hn : Mt51a.IsMax f r n) (E : ℕ)
    (θ : ℝ) : twoPointTerm f r n E θ 0=((Real.cos (θ/2):ℝ):ℂ) := by
  have hq : coefficient f r n ((E:ℤ)*0)=phase f n := by
    have h := anchor_unit hr hn n
    rwa [sub_self,←mul_zero (E:ℤ)] at h
  have hc : Real.cos ((((0:ℤ):ℝ)-1/2)*θ)=Real.cos (θ/2) := by
    rw [←Real.cos_neg]
    congr 1
    push_cast
    ring
  unfold twoPointTerm gauge
  rw [hq,hc,zpow_zero,mul_one,star_mul_self_of_norm_one (norm_phase hn.1),mul_one]

theorem twoPointTerm_one {r : ℝ} (hr : 0<r) {n E : ℕ} (hn : Mt51a.IsMax f r n)
    (hnE : Mt51a.IsMax f r (n+E)) (θ : ℝ) :
    twoPointTerm f r n E θ 1=((Real.cos (θ/2):ℝ):ℂ) := by
  have hq : coefficient f r n ((E:ℤ)*1)=phase f (n+E) := by
    have h := anchor_unit hr hnE n
    rwa [show ((n+E:ℕ):ℤ)-(n:ℤ)=(E:ℤ)*1 by push_cast; ring] at h
  have hc : Real.cos ((((1:ℤ):ℝ)-1/2)*θ)=Real.cos (θ/2) := by
    congr 1
    push_cast
    ring
  have a0 := star_mul_self_of_norm_one (norm_phase hn.1)
  have a1 := star_mul_self_of_norm_one (norm_phase hnE.1)
  unfold twoPointTerm gauge
  rw [hq,hc,zpow_one]
  linear_combination ((Real.cos (θ/2):ℝ):ℂ)*(star (phase f (n+E))*phase f (n+E))*a0+
    ((Real.cos (θ/2):ℝ):ℂ)*a1

/-- The coefficients below the lower tie, at displacement `m+1`. -/
def lowerTerm (f : ℂ → ℂ) (r : ℝ) (n E : ℕ) (θ : ℝ) (m : ℕ) : ℂ :=
  twoPointTerm f r n E θ (-((m:ℤ)+1))

/-- The coefficients above the upper tie, at displacement `m+1`. -/
def upperTerm (f : ℂ → ℂ) (r : ℝ) (n E : ℕ) (θ : ℝ) (m : ℕ) : ℂ :=
  twoPointTerm f r n E θ ((m:ℤ)+2)

theorem lowerTerm_eq (f : ℂ → ℂ) (r : ℝ) (n E : ℕ) (θ : ℝ) (m : ℕ) :
    lowerTerm f r n E θ m=(weight θ m:ℂ)*(gauge (phase f n) (phase f (n+E)) (-((m:ℤ)+1))*
      coefficient f r n ((E:ℤ)*(-((m:ℤ)+1)))) := by
  have hc : Real.cos ((((-((m:ℤ)+1):ℤ):ℝ)-1/2)*θ)=weight θ m := by
    unfold weight
    rw [←Real.cos_neg]
    congr 1
    push_cast
    ring
  unfold lowerTerm twoPointTerm
  rw [hc]

theorem upperTerm_eq (f : ℂ → ℂ) (r : ℝ) (n E : ℕ) (θ : ℝ) (m : ℕ) :
    upperTerm f r n E θ m=(weight θ m:ℂ)*(gauge (phase f n) (phase f (n+E)) ((m:ℤ)+2)*
      coefficient f r n ((E:ℤ)*((m:ℤ)+2))) := by
  have hc : Real.cos (((((m:ℤ)+2:ℤ):ℝ)-1/2)*θ)=weight θ m := by
    unfold weight
    congr 1
    push_cast
    ring
  unfold upperTerm twoPointTerm
  rw [hc]

/-- **The two-point test at a double knot.** If `n` and `n+E` are both
maximum-term indices at radius `r` and the normalized norm there is at most
`C`, then for every `θ` the two tails are summable and
`2cos(θ/2)+Re(lower tail)+Re(upper tail)≤C`. -/
theorem two_point (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r) {n E : ℕ} (hE : 0<E)
    (hn : Mt51a.IsMax f r n) (hnE : Mt51a.IsMax f r (n+E)) {C : ℝ}
    (hcap : Mt51a.maxModulus f r≤C*Mt51a.maxTerm f r) (θ : ℝ) :
    Summable (lowerTerm f r n E θ) ∧ Summable (upperTerm f r n E θ) ∧
      2*Real.cos (θ/2)+(∑' m, lowerTerm f r n E θ m).re+
        (∑' m, upperTerm f r n E θ m).re≤C := by
  obtain ⟨V,hV,hg⟩ := exists_gauged_value hf hr hn hcap n hE (norm_phase hn.1)
    (norm_phase hnE.1) θ
  change HasSum (twoPointTerm f r n E θ) V at hg
  have hnat : Summable (fun m : ℕ => twoPointTerm f r n E θ (m:ℤ)) :=
    hg.summable.comp_injective Nat.cast_injective
  have hlow : Summable (lowerTerm f r n E θ) :=
    hg.summable.comp_injective (fun a b h => by
      have h' : -((a:ℤ)+1)=-((b:ℤ)+1) := h
      omega)
  have hupp : Summable (upperTerm f r n E θ) :=
    hg.summable.comp_injective (fun a b h => by
      have h' : (a:ℤ)+2=(b:ℤ)+2 := h
      omega)
  refine ⟨hlow,hupp,?_⟩
  have e1 : V=(∑' m : ℕ, twoPointTerm f r n E θ (m:ℤ))+∑' m : ℕ, lowerTerm f r n E θ m := by
    rw [←hg.tsum_eq]
    exact tsum_of_nat_of_neg_add_one hnat hlow
  have e2 : (∑' m : ℕ, twoPointTerm f r n E θ (m:ℤ))=
      twoPointTerm f r n E θ 0+twoPointTerm f r n E θ 1+∑' m : ℕ, upperTerm f r n E θ m := by
    have h := hnat.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.cast_zero,
      Nat.cast_one,Nat.cast_add,Nat.cast_ofNat] at h
    exact h.symm
  rw [twoPointTerm_zero hr hn,twoPointTerm_one hr hn hnE] at e2
  have hre : V.re=2*Real.cos (θ/2)+(∑' m, lowerTerm f r n E θ m).re+
      (∑' m, upperTerm f r n E θ m).re := by
    rw [e1,e2]
    simp only [Complex.add_re,Complex.ofReal_re]
    ring
  rw [←hre]
  exact (Complex.re_le_norm V).trans hV

end
end Erdos513.PeakRadial
