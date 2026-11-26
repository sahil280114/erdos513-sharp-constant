/- The weighted Hilbert-space estimate of Section 9.1 for a general test
(tex 482-493): for a continuous profile `G` with `|G|≤C₁` and unit
coefficients at `0`, `D`, and for arbitrary complex weights `w_j`,
`|Σ_j w_j Ĝ((j+1)E)|` is bounded by the projected weighted Cauchy--Schwarz
term, the cross term of the projection, and the contribution of `V`.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedCauchy
import Erdos513.PeakWeightedSchur
import Erdos513.PeakWeightedVCoeff

namespace Erdos513.PeakWeighted
open Complex MeasureTheory PlateauFourier PlateauBoundaryOperations
open scoped Real
noncomputable section

/-- `conj V=e^{-iφ}V`. -/
theorem star_V (φ : ℝ) : star (V φ)=Fejer.character (-1) φ*V φ := by
  have h1 : Fejer.character (-1) φ*Fejer.character 1 φ=1 := by
    rw [←Fejer.character_add,neg_add_cancel,Fejer.character_zero]
  have hP : star (P φ)=Fejer.character (-1) φ*P φ := by
    unfold P
    simp only [star_mul',star_add,star_one,star_ofNat,MixedFourier.star_character]
    linear_combination (-3:ℂ)*h1
  unfold V
  rw [star_div₀,hP,Complex.star_def,Complex.conj_ofReal,mul_div_assoc]

/-- The coefficients of `V` at positive indices: `V̂(m)=conj V̂(1-m)`. -/
theorem norm_coeff_V_pos_le {m : ℤ} (hm : 7≤m) : ‖coeff V m‖≤7/2/(π*(m:ℝ)^2) := by
  have h1 := coeff_star (F:=V) (m-1)
  have h2 : (fun φ => star (V φ))=fun φ => Fejer.character (-1) φ*V φ := funext star_V
  rw [h2,coeff_character_mul] at h1
  have e : m-1-(-1)=m := by ring
  have e' : -(m-1)=1-m := by ring
  rw [e,e'] at h1
  rw [h1,norm_star]
  exact norm_coeff_V_le' hm

/-- A sequence of coefficients supported on the multiples of `D=qg` and
bounded by `7/(2π m²)` at `Dm`, `m≥7`, is majorized by `cq` along the
multiples of `E=eg` (`gcd(q,e)=1`, `e≥7`). -/
theorem norm_le_cq {q e g n : ℕ} (hg : 0<g) (hcop : Nat.Coprime q e) (hq : 6≤q) (he : 7≤e)
    {c : ℤ → ℂ} (hzero : ∀ k : ℤ, ¬((q*g:ℕ):ℤ)∣k → c k=0)
    (hbound : ∀ m : ℤ, 7≤m → ‖c (((q*g:ℕ):ℤ)*m)‖≤7/2/(π*(m:ℝ)^2)) (hn : 0<n) :
    ‖c ((n:ℤ)*((e*g:ℕ):ℤ))‖≤cq q n := by
  have hπ := Real.pi_pos
  by_cases hdiv : q∣n
  · obtain ⟨k,rfl⟩ := hdiv
    have hk : 0<k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hidx : ((q*k:ℕ):ℤ)*((e*g:ℕ):ℤ)=((q*g:ℕ):ℤ)*((k*e:ℕ):ℤ) := by
      push_cast
      ring
    have hke : 7≤k*e := le_trans he (Nat.le_mul_of_pos_left e hk)
    have hm7 : (7:ℤ)≤((k*e:ℕ):ℤ) := by exact_mod_cast hke
    rw [hidx]
    refine (hbound _ hm7).trans ?_
    unfold cq
    rw [if_pos (Dvd.intro k rfl),Nat.mul_div_cancel_left k (by omega : 0<q)]
    have hk0 : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
    have he' : (7:ℝ)≤(e:ℝ) := by exact_mod_cast he
    have he0 : (0:ℝ)<(e:ℝ) := by linarith
    push_cast
    rw [div_le_div_iff₀ (mul_pos hπ (pow_pos (mul_pos hk0 he0) 2))
      (mul_pos (mul_pos (by norm_num) hπ) (pow_pos hk0 2))]
    have h49 : (49:ℝ)≤(e:ℝ)^2 := by nlinarith
    have hpk : 0≤π*(k:ℝ)^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h49 hpk]
  · have hnd : ¬((q*g:ℕ):ℤ)∣(n:ℤ)*((e*g:ℕ):ℤ) := by
      intro h
      have h' : q*g∣n*(e*g) := by exact_mod_cast h
      rw [←mul_assoc] at h'
      exact hdiv (hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right hg h'))
    rw [hzero _ hnd,norm_zero]
    exact cq_nonneg q n

/-- The finite test sum `Σ_j w_j e^{-ik_jθ}`. -/
def testSum (w : ℕ → ℂ) (k : ℕ → ℤ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, w j*Fejer.character (-k j) θ

theorem continuous_testSum (w : ℕ → ℂ) (k : ℕ → ℤ) (N : ℕ) : Continuous (testSum w k N) :=
  continuous_finsetSum _ (fun j _ => continuous_const.mul (Fejer.continuous_character _))

/-- Pairing of a continuous function with the test sum. -/
theorem coeff_mul_testSum {F : ℝ → ℂ} (hF : Continuous F) (w : ℕ → ℂ) (k : ℕ → ℤ) (N : ℕ) :
    coeff (fun θ => F θ*testSum w k N θ) 0=∑ j ∈ Finset.range N, w j*coeff F (k j) := by
  have e : (fun θ => F θ*testSum w k N θ)=
      fun θ => ∑ j ∈ Finset.range N, w j*(Fejer.character (-k j) θ*F θ) := by
    funext θ
    unfold testSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e,coeff_sum_character_mul hF]
  apply Finset.sum_congr rfl
  intro j _
  rw [zero_sub,neg_neg]

/-- The weighted norm of the test representative is its Gram quadratic form. -/
theorem mean_testSum_sq {D : ℕ} (w : ℕ → ℂ) (k : ℕ → ℤ) (N : ℕ) :
    mean (fun θ => (W ((D:ℝ)*θ))⁻¹*‖testSum w k N θ‖^2)=
      (∑ j ∈ Finset.range N, w j*∑ l ∈ Finset.range N, star (w l)*gram D (k j-k l)).re := by
  have hWc : Continuous (fun θ : ℝ => WinvC ((D:ℝ)*θ)) :=
    continuous_WinvC.comp (continuous_const.mul continuous_id)
  have hXh : Continuous (fun θ => ∑ l ∈ Finset.range N,
      star (w l)*(Fejer.character (k l) θ*WinvC ((D:ℝ)*θ))) :=
    continuous_finsetSum _
      (fun l _ => continuous_const.mul ((Fejer.continuous_character _).mul hWc))
  have hpt : ∀ θ, (W ((D:ℝ)*θ))⁻¹*‖testSum w k N θ‖^2=
      ((∑ l ∈ Finset.range N, star (w l)*(Fejer.character (k l) θ*WinvC ((D:ℝ)*θ)))*
        testSum w k N θ).re := by
    intro θ
    have e1 : ∑ l ∈ Finset.range N, star (w l)*(Fejer.character (k l) θ*WinvC ((D:ℝ)*θ))=
        WinvC ((D:ℝ)*θ)*star (testSum w k N θ) := by
      unfold testSum
      rw [star_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [star_mul',MixedFourier.star_character,neg_neg]
      ring
    rw [e1,mul_assoc,mul_comm (star _),Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    unfold WinvC
    rw [←Complex.ofReal_mul,Complex.ofReal_re]
  have hXT : Continuous (fun θ => (∑ l ∈ Finset.range N,
      star (w l)*(Fejer.character (k l) θ*WinvC ((D:ℝ)*θ)))*testSum w k N θ) :=
    hXh.mul (continuous_testSum w k N)
  simp only [hpt]
  rw [mean_re_eq_coeff_zero hXT,coeff_mul_testSum hXh]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold gram
  rw [coeff_sum_character_mul hWc]

/-- The profile minus `V` and minus the weighted projection onto the
representative of the known coefficient at `κ`. -/
def resid (G : ℝ → ℂ) (D : ℕ) (κ : ℤ) (θ : ℝ) : ℂ :=
  G θ-V ((D:ℝ)*θ)-((g0⁻¹:ℝ):ℂ)*coeff G κ*(Fejer.character κ θ*WinvC ((D:ℝ)*θ))

theorem continuous_resid {G : ℝ → ℂ} (hG : Continuous G) (D : ℕ) (κ : ℤ) :
    Continuous (resid G D κ) := by
  have hdil : Continuous (fun θ : ℝ => (D:ℝ)*θ) := continuous_const.mul continuous_id
  exact (hG.sub (continuous_V.comp hdil)).sub
    (continuous_const.mul ((Fejer.continuous_character _).mul (continuous_WinvC.comp hdil)))

theorem coeff_resid {G : ℝ → ℂ} (hG : Continuous G) (D : ℕ) (κ m : ℤ) :
    coeff (resid G D κ) m=coeff G m-coeff (fun θ => V ((D:ℝ)*θ)) m-
      ((g0⁻¹:ℝ):ℂ)*coeff G κ*gram D (m-κ) := by
  have hdil : Continuous (fun θ : ℝ => (D:ℝ)*θ) := continuous_const.mul continuous_id
  have hVD : Continuous (fun θ : ℝ => V ((D:ℝ)*θ)) := continuous_V.comp hdil
  have hWc : Continuous (fun θ : ℝ => WinvC ((D:ℝ)*θ)) := continuous_WinvC.comp hdil
  have hsR : Continuous (fun θ => ((g0⁻¹:ℝ):ℂ)*coeff G κ*
      (Fejer.character κ θ*WinvC ((D:ℝ)*θ))) :=
    continuous_const.mul ((Fejer.continuous_character _).mul hWc)
  show coeff (fun θ => G θ-V ((D:ℝ)*θ)-((g0⁻¹:ℝ):ℂ)*coeff G κ*
    (Fejer.character κ θ*WinvC ((D:ℝ)*θ))) m=_
  have hX0 : Continuous (fun θ => G θ-V ((D:ℝ)*θ)) := hG.sub hVD
  unfold gram
  rw [coeff_sub hX0 hsR,coeff_sub hG hVD,coeff_const_mul,coeff_character_mul]

/-- Projecting off the known coefficient leaves squared weighted norm at most
`B₀-|Ĝ(κ)|²/g₀` (`V` vanishes at the frequency `κ`). -/
theorem projected_energy {G : ℝ → ℂ} (hG : Continuous G) (hcap : ∀ θ, ‖G θ‖≤cap) {D : ℕ}
    (hD : 0<D) (h0 : coeff G 0=1) (hD1 : coeff G (D:ℤ)=1) {κ : ℤ} (hκ : ¬(D:ℤ)∣κ) :
    mean (fun θ => W ((D:ℝ)*θ)*‖resid G D κ θ‖^2)≤B0-‖coeff G κ‖^2/g0 := by
  have hdil : Continuous (fun θ : ℝ => (D:ℝ)*θ) := continuous_const.mul continuous_id
  have hω : Continuous (fun θ : ℝ => W ((D:ℝ)*θ)) := continuous_W.comp hdil
  have hpos : ∀ θ : ℝ, 0<W ((D:ℝ)*θ) := fun θ => W_pos _
  have hVD : Continuous (fun θ : ℝ => V ((D:ℝ)*θ)) := continuous_V.comp hdil
  have hX0 : Continuous (fun θ => G θ-V ((D:ℝ)*θ)) := hG.sub hVD
  have hg0 : 0<g0 := lt_of_lt_of_le alpha_pos alpha_le_g0
  have hx : coeff (fun θ => G θ-V ((D:ℝ)*θ)) κ=coeff G κ := by
    rw [coeff_sub hG hVD,coeff_V_dilate_not_dvd hD hκ,sub_zero]
  have hex := weighted_expand hω hpos hX0 (Fejer.continuous_character (-κ))
    (((g0⁻¹:ℝ):ℂ)*coeff G κ)
  have hc : coeff (fun θ => (G θ-V ((D:ℝ)*θ))*Fejer.character (-κ) θ) 0=coeff G κ := by
    have e : (fun θ => (G θ-V ((D:ℝ)*θ))*Fejer.character (-κ) θ)=
        fun θ => Fejer.character (-κ) θ*(G θ-V ((D:ℝ)*θ)) := by
      funext θ
      ring
    rw [e,coeff_character_mul,zero_sub,neg_neg,hx]
  have hm : mean (fun θ => (W ((D:ℝ)*θ))⁻¹*‖Fejer.character (-κ) θ‖^2)=g0 := by
    simp only [Fejer.norm_character,one_pow,mul_one]
    exact mean_W_inv_dilate hD
  have hpt : ∀ θ, G θ-V ((D:ℝ)*θ)-((g0⁻¹:ℝ):ℂ)*coeff G κ*(((W ((D:ℝ)*θ))⁻¹:ℝ):ℂ)*
      star (Fejer.character (-κ) θ)=resid G D κ θ := by
    intro θ
    unfold resid WinvC
    rw [MixedFourier.star_character,neg_neg]
    ring
  simp only [hpt] at hex
  rw [hex,hc,hm]
  have hE := weighted_energy_le hG hcap hD h0 hD1
  have e1 : (star (((g0⁻¹:ℝ):ℂ)*coeff G κ)*coeff G κ).re=g0⁻¹*‖coeff G κ‖^2 := by
    simp only [Complex.star_def,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have e2 : ‖((g0⁻¹:ℝ):ℂ)*coeff G κ‖^2=g0⁻¹^2*‖coeff G κ‖^2 := by
    rw [norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [e1,e2]
  have hinv := inv_mul_cancel₀ hg0.ne'
  have e3 : g0⁻¹^2*‖coeff G κ‖^2*g0=g0⁻¹*‖coeff G κ‖^2 := by
    calc g0⁻¹^2*‖coeff G κ‖^2*g0=g0⁻¹*‖coeff G κ‖^2*(g0⁻¹*g0) := by ring
      _=g0⁻¹*‖coeff G κ‖^2 := by rw [hinv,mul_one]
  rw [e3,div_eq_inv_mul]
  linarith

/-- Stage A with `D=qg`, `E=eg`, `gcd(q,e)=1`. -/
theorem tail_aux {G : ℝ → ℂ} (hG : Continuous G) (hcap : ∀ θ, ‖G θ‖≤cap) {D E q e g : ℕ}
    (hDq : D=q*g) (hEe : E=e*g) (hg : 0<g) (hcop : Nat.Coprime q e) (hq : 6≤q) (he : 7≤e)
    (h0 : coeff G 0=1) (hD1 : coeff G (D:ℤ)=1) (N : ℕ) (w : ℕ → ℂ) :
    0≤B0-‖coeff G (-(E:ℤ))‖^2/g0 ∧
    ‖∑ j ∈ Finset.range N, w j*coeff G (((j:ℤ)+1)*(E:ℤ))‖≤
      Real.sqrt ((B0-‖coeff G (-(E:ℤ))‖^2/g0)*
        (g0*∑ j ∈ Finset.range N, ‖w j‖^2+2*(2/21)*
          (Real.sqrt (∑ j ∈ Finset.range N, ‖w j‖^2)*
            Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 (fun j => ‖w j‖) j)^2))))+
      ‖coeff G (-(E:ℤ))‖/g0*
        (Real.sqrt (∑ j ∈ Finset.range N, (trunc 4 (fun j => ‖w j‖) j)^2)/40)+
      Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 (fun j => ‖w j‖) j)^2)/40 := by
  subst hDq hEe
  have hD : 0<q*g := Nat.mul_pos (by omega) hg
  have hg0 : 0<g0 := lt_of_lt_of_le alpha_pos alpha_le_g0
  have hκ : ¬((q*g:ℕ):ℤ)∣-((e*g:ℕ):ℤ) := by
    rw [dvd_neg]
    intro h
    have h' : q*g∣e*g := by exact_mod_cast h
    have h1 : q=1 := hcop.eq_one_of_dvd (Nat.dvd_of_mul_dvd_mul_right hg h')
    omega
  have hgram : ∀ n : ℕ, 0<n → ‖gram (q*g) ((n:ℤ)*((e*g:ℕ):ℤ))‖≤cq q n := fun n hn =>
    norm_le_cq hg hcop hq he (c:=gram (q*g)) (fun k hk => gram_not_dvd hD hk)
      (fun m hm => norm_gram_mul_le hD (by omega)) hn
  have hgram' : ∀ n : ℕ, 0<n → ‖gram (q*g) (-((n:ℤ)*((e*g:ℕ):ℤ)))‖≤cq q n := fun n hn =>
    norm_le_cq hg hcop hq he (c:=fun k => gram (q*g) (-k))
      (fun k hk => gram_not_dvd hD (by rwa [dvd_neg]))
      (fun m hm => by
        have h := norm_gram_mul_le hD (m:=-m) (by omega)
        rw [mul_neg] at h
        refine h.trans (le_of_eq ?_)
        push_cast
        ring) hn
  have hV : ∀ n : ℕ, 0<n →
      ‖coeff (fun θ => V (((q*g:ℕ):ℝ)*θ)) ((n:ℤ)*((e*g:ℕ):ℤ))‖≤cq q n := fun n hn =>
    norm_le_cq hg hcop hq he (c:=coeff (fun θ => V (((q*g:ℕ):ℝ)*θ)))
      (fun k hk => coeff_V_dilate_not_dvd hD hk)
      (fun m hm => by
        rw [coeff_dilate_dvd continuous_V periodic_V hD m]
        exact norm_coeff_V_pos_le hm) hn
  have hdil : Continuous (fun θ : ℝ => ((q*g:ℕ):ℝ)*θ) := continuous_const.mul continuous_id
  have hω : Continuous (fun θ : ℝ => W (((q*g:ℕ):ℝ)*θ)) := continuous_W.comp hdil
  have hpos : ∀ θ : ℝ, 0<W (((q*g:ℕ):ℝ)*θ) := fun θ => W_pos _
  have hA1 := projected_energy hG hcap hD h0 hD1 hκ
  have ha : 0≤B0-‖coeff G (-((e*g:ℕ):ℤ))‖^2/g0 := by
    refine le_trans (mean_nonneg (fun θ => ?_)) hA1
    exact mul_nonneg (hpos θ).le (sq_nonneg _)
  have hΓ0 : 0≤mean (fun θ => (W (((q*g:ℕ):ℝ)*θ))⁻¹*
      ‖testSum w (fun j : ℕ => ((j:ℤ)+1)*((e*g:ℕ):ℤ)) N θ‖^2) :=
    mean_nonneg (fun θ => mul_nonneg (inv_nonneg.mpr (hpos θ).le) (sq_nonneg _))
  have hcs := weighted_cauchy hω hpos (continuous_resid hG (q*g) (-((e*g:ℕ):ℤ)))
    (continuous_testSum w (fun j : ℕ => ((j:ℤ)+1)*((e*g:ℕ):ℤ)) N)
  rw [coeff_mul_testSum (continuous_resid hG (q*g) (-((e*g:ℕ):ℤ))),mean_testSum_sq] at hcs
  rw [mean_testSum_sq] at hΓ0
  have hΓ : (∑ j ∈ Finset.range N, w j*∑ l ∈ Finset.range N, star (w l)*
      gram (q*g) (((j:ℤ)+1)*((e*g:ℕ):ℤ)-((l:ℤ)+1)*((e*g:ℕ):ℤ))).re≤
      g0*∑ j ∈ Finset.range N, ‖w j‖^2+2*(2/21)*
        (Real.sqrt (∑ j ∈ Finset.range N, ‖w j‖^2)*
          Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 (fun j => ‖w j‖) j)^2)) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have h1 : ∀ j ∈ Finset.range N, ‖w j*∑ l ∈ Finset.range N, star (w l)*
        gram (q*g) (((j:ℤ)+1)*((e*g:ℕ):ℤ)-((l:ℤ)+1)*((e*g:ℕ):ℤ))‖≤
        ∑ l ∈ Finset.range N, ‖w j‖*‖w l‖*
          ‖gram (q*g) (((j:ℤ)+1)*((e*g:ℕ):ℤ)-((l:ℤ)+1)*((e*g:ℕ):ℤ))‖ := by
      intro j _
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [norm_mul,norm_star,mul_assoc]
    refine (Finset.sum_le_sum h1).trans ?_
    refine gram_form_le hq (fun j l => ‖gram (q*g)
      (((j:ℤ)+1)*((e*g:ℕ):ℤ)-((l:ℤ)+1)*((e*g:ℕ):ℤ))‖) (fun j => ‖w j‖)
      (fun j => norm_nonneg _) (fun j => ?_) (fun j l hjl => ?_)
    · rw [sub_self,gram_zero hD,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg0]
    · rcases Nat.lt_or_gt_of_ne hjl with h|h
      · have e1 : ((j:ℤ)+1)*((e*g:ℕ):ℤ)-((l:ℤ)+1)*((e*g:ℕ):ℤ)=
            -(((l-j:ℕ):ℤ)*((e*g:ℕ):ℤ)) := by
          rw [Nat.cast_sub h.le]
          ring
        rw [e1]
        exact (hgram' (l-j) (by omega)).trans (le_add_of_nonneg_left (cq_nonneg _ _))
      · have e1 : ((j:ℤ)+1)*((e*g:ℕ):ℤ)-((l:ℤ)+1)*((e*g:ℕ):ℤ)=
            ((j-l:ℕ):ℤ)*((e*g:ℕ):ℤ) := by
          rw [Nat.cast_sub h.le]
          ring
        rw [e1]
        exact (hgram (j-l) (by omega)).trans (le_add_of_nonneg_right (cq_nonneg _ _))
  have hmain : ‖∑ j ∈ Finset.range N, w j*
      coeff (resid G (q*g) (-((e*g:ℕ):ℤ))) (((j:ℤ)+1)*((e*g:ℕ):ℤ))‖≤
      Real.sqrt ((B0-‖coeff G (-((e*g:ℕ):ℤ))‖^2/g0)*
        (g0*∑ j ∈ Finset.range N, ‖w j‖^2+2*(2/21)*
          (Real.sqrt (∑ j ∈ Finset.range N, ‖w j‖^2)*
            Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 (fun j => ‖w j‖) j)^2)))) := by
    rw [←Real.sqrt_sq (norm_nonneg (∑ j ∈ Finset.range N, w j*
      coeff (resid G (q*g) (-((e*g:ℕ):ℤ))) (((j:ℤ)+1)*((e*g:ℕ):ℤ))))]
    exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul hA1 hΓ hΓ0 ha))
  have hcross : ‖((g0⁻¹:ℝ):ℂ)*coeff G (-((e*g:ℕ):ℤ))*∑ j ∈ Finset.range N, w j*
      gram (q*g) (((j:ℤ)+1)*((e*g:ℕ):ℤ)-(-((e*g:ℕ):ℤ)))‖≤
      ‖coeff G (-((e*g:ℕ):ℤ))‖/g0*
        (Real.sqrt (∑ j ∈ Finset.range N, (trunc 4 (fun j => ‖w j‖) j)^2)/40) := by
    have hx : ∀ j : ℕ, ‖gram (q*g) (((j:ℤ)+1)*((e*g:ℕ):ℤ)-(-((e*g:ℕ):ℤ)))‖≤cq q (2+j) := by
      intro j
      have e1 : ((j:ℤ)+1)*((e*g:ℕ):ℤ)-(-((e*g:ℕ):ℤ))=((2+j:ℕ):ℤ)*((e*g:ℕ):ℤ) := by
        push_cast
        ring
      rw [e1]
      exact hgram (2+j) (by omega)
    have hc2 : ∑ j ∈ Finset.range N, ‖w j‖*
        ‖gram (q*g) (((j:ℤ)+1)*((e*g:ℕ):ℤ)-(-((e*g:ℕ):ℤ)))‖≤
        Real.sqrt (∑ j ∈ Finset.range N, (trunc 4 (fun j => ‖w j‖) j)^2)/40 :=
      cross_le hq (s:=2) (fun j => ‖w j‖) _ (fun j => norm_nonneg _) hx
    have hs : ‖∑ j ∈ Finset.range N, w j*
        gram (q*g) (((j:ℤ)+1)*((e*g:ℕ):ℤ)-(-((e*g:ℕ):ℤ)))‖≤
        Real.sqrt (∑ j ∈ Finset.range N, (trunc 4 (fun j => ‖w j‖) j)^2)/40 := by
      refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hc2)
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg0),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg (inv_pos.mpr hg0).le (norm_nonneg _))
  have hVt : ‖∑ j ∈ Finset.range N, w j*
      coeff (fun θ => V (((q*g:ℕ):ℝ)*θ)) (((j:ℤ)+1)*((e*g:ℕ):ℤ))‖≤
      Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 (fun j => ‖w j‖) j)^2)/40 := by
    have hx : ∀ j : ℕ, ‖coeff (fun θ => V (((q*g:ℕ):ℝ)*θ)) (((j:ℤ)+1)*((e*g:ℕ):ℤ))‖≤
        cq q (1+j) := by
      intro j
      have e1 : ((j:ℤ)+1)*((e*g:ℕ):ℤ)=((1+j:ℕ):ℤ)*((e*g:ℕ):ℤ) := by
        push_cast
        ring
      rw [e1]
      exact hV (1+j) (by omega)
    have hc2 : ∑ j ∈ Finset.range N, ‖w j‖*
        ‖coeff (fun θ => V (((q*g:ℕ):ℝ)*θ)) (((j:ℤ)+1)*((e*g:ℕ):ℤ))‖≤
        Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 (fun j => ‖w j‖) j)^2)/40 :=
      cross_le hq (s:=1) (fun j => ‖w j‖) _ (fun j => norm_nonneg _) hx
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hc2)
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_mul]
  have hsplit : ∑ j ∈ Finset.range N, w j*coeff G (((j:ℤ)+1)*((e*g:ℕ):ℤ))=
      ∑ j ∈ Finset.range N, w j*
        coeff (resid G (q*g) (-((e*g:ℕ):ℤ))) (((j:ℤ)+1)*((e*g:ℕ):ℤ))+
      ((g0⁻¹:ℝ):ℂ)*coeff G (-((e*g:ℕ):ℤ))*∑ j ∈ Finset.range N, w j*
        gram (q*g) (((j:ℤ)+1)*((e*g:ℕ):ℤ)-(-((e*g:ℕ):ℤ)))+
      ∑ j ∈ Finset.range N, w j*
        coeff (fun θ => V (((q*g:ℕ):ℝ)*θ)) (((j:ℤ)+1)*((e*g:ℕ):ℤ)) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_resid hG]
    ring
  refine ⟨ha,?_⟩
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hmain hcross)) hVt)

/-- **Stage A** (tex 482-493): the weighted estimate for arbitrary weights,
with `g=gcd(D,E)`, `D/g≥6`, `E/g≥7`. -/
theorem tail_general {G : ℝ → ℂ} (hG : Continuous G) (hcap : ∀ θ, ‖G θ‖≤cap) {D E : ℕ}
    (hq : 6≤D/Nat.gcd D E) (he : 7≤E/Nat.gcd D E) (h0 : coeff G 0=1)
    (hD1 : coeff G (D:ℤ)=1) (N : ℕ) (w : ℕ → ℂ) :
    0≤B0-‖coeff G (-(E:ℤ))‖^2/g0 ∧
    ‖∑ j ∈ Finset.range N, w j*coeff G (((j:ℤ)+1)*(E:ℤ))‖≤
      Real.sqrt ((B0-‖coeff G (-(E:ℤ))‖^2/g0)*
        (g0*∑ j ∈ Finset.range N, ‖w j‖^2+2*(2/21)*
          (Real.sqrt (∑ j ∈ Finset.range N, ‖w j‖^2)*
            Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 (fun j => ‖w j‖) j)^2))))+
      ‖coeff G (-(E:ℤ))‖/g0*
        (Real.sqrt (∑ j ∈ Finset.range N, (trunc 4 (fun j => ‖w j‖) j)^2)/40)+
      Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 (fun j => ‖w j‖) j)^2)/40 := by
  have hDpos : 0<D := by
    rcases Nat.eq_zero_or_pos D with h|h
    · rw [h] at hq
      simp at hq
    · exact h
  have hgpos : 0<Nat.gcd D E := Nat.gcd_pos_of_pos_left E hDpos
  exact tail_aux hG hcap (Nat.div_mul_cancel (Nat.gcd_dvd_left D E)).symm
    (Nat.div_mul_cancel (Nat.gcd_dvd_right D E)).symm hgpos
    (Nat.coprime_div_gcd_div_gcd hgpos) hq he h0 hD1 N w

end
end Erdos513.PeakWeighted
