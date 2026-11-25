/- The full quantitative plateau theorem for actual entire-function knots.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1, Theorem in
Section 6. Prepared with AI assistance. -/
import Erdos513.PlateauRadialTransport
import Erdos513.PlateauProfileExclusion

namespace Erdos513.PlateauActualKnots

open Complex PlateauFourier PlateauEntireProjection PlateauGauges
open PlateauDeletion PlateauTruncatedResidues PlateauRadialTransport
open PlateauProfileExclusion
open scoped Real
noncomputable section

theorem normalized_tie_norm {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {M j : ℕ}
    (hM : Mt51a.IsMax f r M) (hj : Mt51a.IsMax f r j) :
    ‖Mt51a.cc f r (j:ℤ)/normalizer f r M‖=1 := by
  rw [norm_div,norm_normalizer hr.le,Mt51a.norm_cc_natCast hr.le]
  have he : Mt51a.term f r j=Mt51a.term f r M :=
    (Mt51a.maxTerm_eq_of_isMax hj).symm.trans (Mt51a.maxTerm_eq_of_isMax hM)
  rw [he,div_self (Mt51a.term_pos hr hM.1).ne']

theorem profiles_of_small_q {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t r s : ℝ} (ht : 0<t) (htr : t<r) (hrs : r<s)
    {N d E : ℕ} (hE : 0<E) (hEd : E<d)
    (hNt : Mt51a.IsMax f t N) (hNr : Mt51a.IsMax f r N)
    (hMr : Mt51a.IsMax f r (N+d)) (hMs : Mt51a.IsMax f s (N+d))
    (hDs : Mt51a.IsMax f s (N+d+E))
    (hcapr : Mt51a.maxModulus f r ≤ originalCap*Mt51a.maxTerm f r)
    (hcaps : Mt51a.maxModulus f s ≤ originalCap*Mt51a.maxTerm f s)
    (hq : (t/r)^d ≤ 1/2500) : Nonempty Profiles := by
  have hd : 0<d := hE.trans hEd
  letI : NeZero d := ⟨hd.ne'⟩
  have hr := ht.trans htr
  have hs := hr.trans hrs
  have hA := normalized_tie_norm hr hMr hNr
  have hB := normalized_tie_norm hr hMr hMr
  have hD := normalized_tie_norm hs hMs hDs
  obtain ⟨α,δ,θ₀,hα,hδ,hαA,hαB,hδD⟩ := simultaneous_gauges hA hB hD
  let x : ℝ := (r/s)^d
  let β : ℝ := (r/s)^E
  let F := cleaned f r (normalizer f r (N+d)) d N α θ₀ 0
  let G := cleaned f r (normalizer f r (N+d)) d (N+E) δ θ₀ (-1)
  let H := cleaned f s (normalizer f s (N+d)) d N α θ₀ 0
  let J := cleaned f s (normalizer f s (N+d)) d (N+E) δ θ₀ (-1)
  have hρ0 : 0<r/s := div_pos hr hs
  have hρ1 : r/s<1 := (div_lt_one hs).mpr hrs
  have hx0 : 0<x := pow_pos hρ0 _
  have hβ0 : 0<β := pow_pos hρ0 _
  have hxβ : x<β := pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hEd
  have hβ1 : β<1 := pow_lt_one₀ hρ0.le hρ1 hE.ne'
  have hxC : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hβC : (β:ℂ) ≠ 0 := by exact_mod_cast hβ0.ne'
  have hF0 : coeff F 0=1 := by
    dsimp [F]
    rw [coeff_cleaned hf hr]
    norm_num only [lt_self_iff_false,ite_false,mul_zero,add_zero,Fejer.character_zero,one_mul]
    rw [hαA]
    norm_num
  have hF1 : coeff F 1=1 := by
    dsimp [F]
    rw [coeff_cleaned hf hr]
    norm_num only [show ¬(1:ℤ)<0 by norm_num,ite_false,mul_one]
    rw [show (N:ℤ)+(d:ℤ)=((N+d:ℕ):ℤ) by push_cast; rfl,hαB]
    norm_num
  have hJ1 : coeff J 1=1 := by
    dsimp [J]
    rw [coeff_cleaned hf hs]
    norm_num only [show ¬(1:ℤ)< -1 by norm_num,ite_false,mul_one]
    rw [show ((N+E:ℕ):ℤ)+(d:ℤ)=((N+d+E:ℕ):ℤ) by push_cast; ring,hδD]
    norm_num
  have hfirst (k : ℤ) : coeff H k=((x^(1-k):ℝ):ℂ)*coeff F k :=
    first_transport hf hr hs hMr.1 α θ₀ k
  have hsecond (k : ℤ) : coeff J k=((x^(1-k)/β:ℝ):ℂ)*coeff G k :=
    second_transport hf hr hs hMr.1 δ θ₀ k
  have hG1 : coeff G 1=(β:ℂ) := by
    have he := hsecond 1
    rw [hJ1] at he
    norm_num only [sub_self,zpow_zero,one_div,Complex.ofReal_inv] at he
    have he' := congrArg (fun z : ℂ => (β:ℂ)*z) he
    simpa [hβC] using he'.symm
  let c := (coeff F 2).re
  let u := (coeff F 3).re
  let a := (coeff G 0).re
  let g := (coeff G (-1)).re
  let e := (coeff G 2).re
  have hF2 : coeff F 2=(c:ℂ) := (real_cleaned_coefficient hf hr _ N α θ₀ 0 2).symm
  have hF3 : coeff F 3=(u:ℂ) := (real_cleaned_coefficient hf hr _ N α θ₀ 0 3).symm
  have hG0 : coeff G 0=(a:ℂ) := (real_cleaned_coefficient hf hr _ (N+E) δ θ₀ (-1) 0).symm
  have hGm : coeff G (-1)=(g:ℂ) := (real_cleaned_coefficient hf hr _ (N+E) δ θ₀ (-1) (-1)).symm
  have hG2 : coeff G 2=(e:ℂ) := (real_cleaned_coefficient hf hr _ (N+E) δ θ₀ (-1) 2).symm
  have hH0 : coeff H 0=(x:ℂ) := by simpa [hF0] using hfirst 0
  have hH1 : coeff H 1=1 := by simpa [hF1] using hfirst 1
  have hH2 : coeff H 2=((c/x:ℝ):ℂ) := by
    have he := hfirst 2
    norm_num only [show (1:ℤ)-2= -1 by norm_num,zpow_neg_one,hF2] at he
    simpa [div_eq_mul_inv,mul_comm] using he
  have hH3 : coeff H 3=((u/x^2:ℝ):ℂ) := by
    have he := hfirst 3
    norm_num only [show (1:ℤ)-3= -2 by norm_num,zpow_neg,zpow_ofNat,hF3] at he
    simpa [div_eq_mul_inv,mul_comm] using he
  have hJm : coeff J (-1)=((x^2*g/β:ℝ):ℂ) := by
    have he := hsecond (-1)
    norm_num only [show (1:ℤ)-(-1)=2 by norm_num,zpow_ofNat,hGm] at he
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using he
  have hJ0 : coeff J 0=((x*a/β:ℝ):ℂ) := by
    simpa [hG0,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hsecond 0
  have hJ2 : coeff J 2=((e/(x*β):ℝ):ℂ) := by
    have he := hsecond 2
    norm_num only [show (1:ℤ)-2= -1 by norm_num,zpow_neg_one,hG2] at he
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using he
  have htail (n : ℕ) : coeff F ((n:ℤ)+4)=coeff H ((n:ℤ)+4)*(x:ℂ)^(n+3) := by
    have he := hfirst ((n:ℤ)+4)
    rw [show (1:ℤ)-((n:ℤ)+4)=-((n+3:ℕ):ℤ) by push_cast; ring,
      zpow_neg,zpow_natCast,Complex.ofReal_inv,Complex.ofReal_pow] at he
    rw [he]
    field_simp
  have hγr : Mt51a.term f r N ≤ ‖normalizer f r (N+d)‖ := by
    rw [norm_normalizer hr.le]
    exact hMr.2 N
  have hγs : Mt51a.term f s N ≤ ‖normalizer f s (N+d)‖ := by
    rw [norm_normalizer hs.le]
    exact hMs.2 N
  have hcr : Mt51a.maxModulus f r ≤ originalCap*‖normalizer f r (N+d)‖ := by
    simpa only [norm_normalizer hr.le,Mt51a.maxTerm_eq_of_isMax hMr] using hcapr
  have hcs : Mt51a.maxModulus f s ≤ originalCap*‖normalizer f s (N+d)‖ := by
    simpa only [norm_normalizer hs.le,Mt51a.maxTerm_eq_of_isMax hMs] using hcaps
  refine ⟨{
    F := F, G := G, H := H, J := J
    hF := continuous_cleaned hf.continuous _ _ _ _ _ _ _
    hG := continuous_cleaned hf.continuous _ _ _ _ _ _ _
    hH := continuous_cleaned hf.continuous _ _ _ _ _ _ _
    hJ := continuous_cleaned hf.continuous _ _ _ _ _ _ _
    periodicF := periodic_cleaned _ _ _ _ _ _ _
    x := x, β := β, a := a, c := c, e := e, g := g, u := u
    x_pos := hx0, x_lt_beta := hxβ, beta_lt_one := hβ1
    rcap := cleaned_two_cap hf ht htr.le le_rfl hE hEd hNt hγr hcr hq hα hδ θ₀
    scap := cleaned_two_cap hf ht htr.le hrs.le hE hEd hNt hγs hcs hq hα hδ θ₀
    rinitial := ⟨hF0,hF1,hF2,hF3,
      coeff_cleaned_below hf hr _ _ _ _ _ _ (by norm_num),
      coeff_cleaned_below hf hr _ _ _ _ _ _ (by norm_num),
      coeff_cleaned_below hf hr _ _ _ _ _ _ (by norm_num)⟩
    sinitial := ⟨hH0,hH1,hH2,hH3,hJ1⟩
    Fneg := fun k hk => coeff_cleaned_below hf hr _ _ _ _ _ _ hk
    Hneg := fun k hk => coeff_cleaned_below hf hs _ _ _ _ _ _ hk
    Gneg := fun k hk => coeff_cleaned_below hf hr _ _ _ _ _ _ hk
    Jneg := fun k hk => coeff_cleaned_below hf hs _ _ _ _ _ _ hk
    Gminus := hGm,Gzero := hG0,Gone := hG1,Gtwo := hG2
    Jminus := hJm,Jzero := hJ0,Jtwo := hJ2
    transport := htail
    unitF := cleaned_coefficients_unit hf hr hMr (norm_normalizer hr.le _) _ hα θ₀ _
    unitG := cleaned_coefficients_unit hf hr hMr (norm_normalizer hr.le _) _ hδ θ₀ _
    unitH := cleaned_coefficients_unit hf hs hMs (norm_normalizer hs.le _) _ hα θ₀ _
    unitJ := cleaned_coefficients_unit hf hs hMs (norm_normalizer hs.le _) _ hδ θ₀ _ }⟩

/-- The quantitative Section 6 plateau theorem, with actual radii,
maximum-term knots and norm caps. All projection, gauge, deletion, analytic
and numerical conditions are proved dependencies. -/
theorem plateau_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t r s : ℝ} (ht : 0<t) (htr : t<r) (hrs : r<s)
    {N d E : ℕ} (hE : 0<E) (hEd : E<d)
    (hNt : Mt51a.IsMax f t N) (hNr : Mt51a.IsMax f r N)
    (hMr : Mt51a.IsMax f r (N+d)) (hMs : Mt51a.IsMax f s (N+d))
    (hDs : Mt51a.IsMax f s (N+d+E))
    (hcapr : Mt51a.maxModulus f r ≤ originalCap*Mt51a.maxTerm f r)
    (hcaps : Mt51a.maxModulus f s ≤ originalCap*Mt51a.maxTerm f s) : 1/2500<(t/r)^d := by
  by_contra h
  obtain ⟨p⟩ := profiles_of_small_q hf ht htr hrs hE hEd hNt hNr hMr hMs hDs hcapr hcaps
    (le_of_not_gt h)
  exact p.impossible

end
end Erdos513.PlateauActualKnots
