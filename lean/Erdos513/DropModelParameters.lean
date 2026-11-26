/- Parameter facts for the Section 10 equal-gap models at an actual local
configuration: the order of the dropped gap, the ceiling inequality
`E/d ≤ r/h`, the parameter point in the closed unit cube and the phase
`exp(iπt)` of the third tied coefficient.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropParameters

namespace Erdos513.DropModelParameters
open SurrogateDModels DropParameters
noncomputable section

variable {f : ℂ → ℂ}

instance gapNeZero (K : LocalKnots f) (l : Fin 3) : NeZero (K.gap l) := ⟨(K.gap_pos l).ne'⟩

theorem coeff_ne_zero (K : LocalKnots f) (i : Fin 4) : Mt51a.coeff f (K.index i)≠0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (K.lower_active 0).1
  · exact (K.upper_active j).1

theorem norm_phase_index (K : LocalKnots f) (i : Fin 4) :
    ‖ThreeKnotProfiles.phase f (K.index i)‖=1 :=
  ThreeKnotProfiles.norm_phase (coeff_ne_zero K i)

theorem phase_index_ne_zero (K : LocalKnots f) (i : Fin 4) :
    ThreeKnotProfiles.phase f (K.index i)≠0 := by
  intro h
  have hn := norm_phase_index K i
  rw [h,norm_zero] at hn
  exact zero_ne_one hn

/-! ### Order and ceiling -/

theorem height_pos (m : Model) : 0<height m := by cases m <;> decide
theorem ceiling_pos (m : Model) : 0<ceiling m := by cases m <;> decide
theorem ceiling_le_height (m : Model) : ceiling m≤height m := by cases m <;> decide

/-- The reduced denominator of `E/d` is at least two when `0<E<d`. -/
theorem two_le_order (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) : 2≤order K := by
  unfold order
  have hg : 0<Nat.gcd (K.gap 1) (K.gap 2) := Nat.gcd_pos_of_pos_left _ (K.gap_pos 1)
  have hlt : Nat.gcd (K.gap 1) (K.gap 2)<K.gap 1 :=
    (Nat.gcd_le_right _ (K.gap_pos 2)).trans_lt h21
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left (K.gap 1) (K.gap 2)
  rw [Nat.le_div_iff_mul_le hg]
  have hk2 : 2≤k := by
    by_contra hcon
    have hk1 : k≤1 := by omega
    have hmul := Nat.mul_le_mul_left (Nat.gcd (K.gap 1) (K.gap 2)) hk1
    rw [mul_one,← hk] at hmul
    omega
  calc 2*Nat.gcd (K.gap 1) (K.gap 2)=Nat.gcd (K.gap 1) (K.gap 2)*2 := by ring
    _ ≤ Nat.gcd (K.gap 1) (K.gap 2)*k := Nat.mul_le_mul_left _ hk2
    _ = K.gap 1 := hk.symm

/-- The paper's `ρ=E/d ≤ r/h`, cleared of denominators: the reduced numerator
of `E/d` is at most `o-1`. -/
theorem ceiling_bound (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) :
    K.gap 2*height (model K)≤ceiling (model K)*K.gap 1 := by
  have hg : 0<Nat.gcd (K.gap 1) (K.gap 2) := Nat.gcd_pos_of_pos_left _ (K.gap_pos 1)
  obtain ⟨e,he⟩ := Nat.gcd_dvd_right (K.gap 1) (K.gap 2)
  have hd : K.gap 1=Nat.gcd (K.gap 1) (K.gap 2)*order K :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left (K.gap 1) (K.gap 2))).symm
  have heo : e<order K := by
    have h : Nat.gcd (K.gap 1) (K.gap 2)*e<Nat.gcd (K.gap 1) (K.gap 2)*order K := by
      rw [← he,← hd]
      exact h21
    exact Nat.lt_of_mul_lt_mul_left h
  by_cases h2 : order K=2
  · have hm : model K=.order2 := by simp [model,h2]
    rw [hm]
    change K.gap 2*2≤1*K.gap 1
    have he1 : e≤1 := by omega
    have hmul := Nat.mul_le_mul_left (Nat.gcd (K.gap 1) (K.gap 2)) he1
    rw [← he,mul_one] at hmul
    rw [h2] at hd
    omega
  · by_cases h5 : order K≤5
    · have hm : model K=.orders3to5 := by simp [model,h2,h5]
      rw [hm]
      change K.gap 2*5≤4*K.gap 1
      have h54 : 5*e≤4*order K := by omega
      have hmul := Nat.mul_le_mul_left (Nat.gcd (K.gap 1) (K.gap 2)) h54
      calc K.gap 2*5=Nat.gcd (K.gap 1) (K.gap 2)*e*5 := by rw [← he]
        _ = Nat.gcd (K.gap 1) (K.gap 2)*(5*e) := by ring
        _ ≤ Nat.gcd (K.gap 1) (K.gap 2)*(4*order K) := hmul
        _ = 4*(Nat.gcd (K.gap 1) (K.gap 2)*order K) := by ring
        _ = 4*K.gap 1 := by rw [← hd]
    · have hm : model K=.order6up := by simp [model,h2,h5]
      rw [hm]
      change K.gap 2*1≤1*K.gap 1
      omega

/-! ### The parameter point -/

theorem ratio01_pos (K : LocalKnots f) : 0<K.radius 0/K.radius 1 :=
  div_pos (K.radius_pos 0) (K.radius_pos 1)
theorem ratio12_pos (K : LocalKnots f) : 0<K.radius 1/K.radius 2 :=
  div_pos (K.radius_pos 1) (K.radius_pos 2)
theorem ratio01_lt_one (K : LocalKnots f) : K.radius 0/K.radius 1<1 :=
  (div_lt_one (K.radius_pos 1)).mpr (K.radius_mono (by decide))
theorem ratio12_lt_one (K : LocalKnots f) : K.radius 1/K.radius 2<1 :=
  (div_lt_one (K.radius_pos 2)).mpr (K.radius_mono (by decide))

theorem scale_nonneg (K : LocalKnots f) : 0≤(K.gap 1:ℝ)/(height (model K):ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem a_pos (K : LocalKnots f) : 0<a K := Real.rpow_pos_of_pos (ratio01_pos K) _
theorem b_pos (K : LocalKnots f) : 0<b K := Real.rpow_pos_of_pos (ratio12_pos K) _
theorem a_le_one (K : LocalKnots f) : a K≤1 :=
  Real.rpow_le_one (ratio01_pos K).le (ratio01_lt_one K).le (scale_nonneg K)
theorem b_le_one (K : LocalKnots f) : b K≤1 :=
  Real.rpow_le_one (ratio12_pos K).le (ratio12_lt_one K).le (scale_nonneg K)

theorem t_nonneg (K : LocalKnots f) : 0≤t K :=
  div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
theorem t_le_one (K : LocalKnots f) : t K≤1 :=
  (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)

/-- The actual parameter point lies in the closed unit cube covered by the
Table D boxes. -/
theorem point_mem (K : LocalKnots f) (i : Fin 3) : point K i ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ i : Fin 3, ![a K,b K,t K] i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨(a_pos K).le,a_le_one K⟩
    · exact ⟨(b_pos K).le,b_le_one K⟩
    · exact ⟨t_nonneg K,t_le_one K⟩
  exact h i

/-! ### The phase -/

theorem norm_xi (K : LocalKnots f) : ‖xi K‖=1 := by
  rw [xi,norm_div,norm_mul,norm_pow,norm_phase_index,norm_phase_index,norm_phase_index]
  norm_num

theorem pi_mul_t (K : LocalKnots f) : Real.pi*t K=Real.arccos (xi K).re := by
  unfold t
  exact mul_div_cancel₀ _ Real.pi_ne_zero

theorem phase_t_re (K : LocalKnots f) :
    (SurrogateMonomialRows.phase (t K)).re=(xi K).re := by
  have hx := Complex.abs_re_le_norm (xi K)
  rw [norm_xi] at hx
  have hb := abs_le.mp hx
  rw [SurrogateMonomialRows.phase,Complex.exp_ofReal_mul_I_re,pi_mul_t,
    Real.cos_arccos hb.1 hb.2]

theorem phase_t_im (K : LocalKnots f) :
    (SurrogateMonomialRows.phase (t K)).im=|(xi K).im| := by
  have hn : (xi K).re*(xi K).re+(xi K).im*(xi K).im=1 := by
    have h := Complex.sq_norm (xi K)
    rw [norm_xi,Complex.normSq_apply] at h
    linarith
  rw [SurrogateMonomialRows.phase,Complex.exp_ofReal_mul_I_im,pi_mul_t,Real.sin_arccos,
    show 1-(xi K).re^2=(xi K).im^2 by nlinarith,Real.sqrt_sq_eq_abs]

/-- If `ξ` lies in the closed upper half plane, it is the model phase. -/
theorem phase_t_of_im_nonneg (K : LocalKnots f) (h : 0≤(xi K).im) :
    SurrogateMonomialRows.phase (t K)=xi K :=
  Complex.ext (phase_t_re K) (by rw [phase_t_im,abs_of_nonneg h])

/-- Otherwise its conjugate is. -/
theorem phase_t_of_im_nonpos (K : LocalKnots f) (h : (xi K).im≤0) :
    SurrogateMonomialRows.phase (t K)=(starRingEnd ℂ) (xi K) :=
  Complex.ext (by rw [phase_t_re,Complex.conj_re])
    (by rw [phase_t_im,abs_of_nonpos h,Complex.conj_im])

end
end Erdos513.DropModelParameters
