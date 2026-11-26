/- Arithmetic of the Section 10 equal-gap parameters: the order of the dropped
gap, the model ceilings, the middle-knot magnitudes `a^h`, `b^r`, and the
phase parameter `t`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropParameters
import Erdos513.LocalKnotsDuality

namespace Erdos513.DropPrune
open SurrogateDModels DropParameters ThreeKnotProfiles LocalKnotsDuality
noncomputable section

variable {f : ℂ → ℂ}

/-- Quadratic weight `η` of the two-residue norm of each Table D model. -/
def eta : Model → ℚ
  | .order2 => 0
  | .orders3to5 => 1/5
  | .order6up => 1/4

theorem eta_nonneg (m : Model) : (0:ℝ)≤(eta m:ℝ) := by
  cases m <;> norm_num [eta]

theorem height_pos (m : Model) : 0<height m := by cases m <;> simp [height]
theorem ceiling_pos (m : Model) : 0<ceiling m := by cases m <;> simp [ceiling]

/-- `d=g·o` and `E=g·e` with `0<e<o`, where `o` is the order. -/
theorem order_data (K : LocalKnots f) (hE : K.gap 2<K.gap 1) :
    ∃ g e : ℕ, 0<g ∧ 0<e ∧ e<order K ∧ K.gap 1=g*order K ∧ K.gap 2=g*e := by
  have hd := K.gap_pos 1
  have he := K.gap_pos 2
  have hg : 0<Nat.gcd (K.gap 1) (K.gap 2) := Nat.gcd_pos_of_pos_left _ hd
  have h1 : K.gap 1=Nat.gcd (K.gap 1) (K.gap 2)*order K :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have h2 : K.gap 2=Nat.gcd (K.gap 1) (K.gap 2)*(K.gap 2/Nat.gcd (K.gap 1) (K.gap 2)) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  refine ⟨_,_,hg,?_,?_,h1,h2⟩
  · exact Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_right _ _)) hg
  · have h3 : Nat.gcd (K.gap 1) (K.gap 2)*(K.gap 2/Nat.gcd (K.gap 1) (K.gap 2))<
        Nat.gcd (K.gap 1) (K.gap 2)*order K := by
      rw [←h2,←h1]
      exact hE
    exact Nat.lt_of_mul_lt_mul_left h3

theorem two_le_order (K : LocalKnots f) (hE : K.gap 2<K.gap 1) : 2≤order K := by
  obtain ⟨g,e,_,he,heo,_,_⟩ := order_data K hE
  omega

/-- The three Table D models, with the order facts each one needs. -/
theorem model_cases (K : LocalKnots f) (hE : K.gap 2<K.gap 1) :
    (model K=.order2 ∧ order K=2) ∨ (model K=.orders3to5 ∧ 3≤order K ∧ order K≤5) ∨
      (model K=.order6up ∧ 6≤order K) := by
  have h := two_le_order K hE
  unfold model
  by_cases h2 : order K=2
  · left
    exact ⟨if_pos h2,h2⟩
  · by_cases h5 : order K≤5
    · right
      left
      refine ⟨?_,by omega,h5⟩
      rw [if_neg h2,if_pos h5]
    · right
      right
      refine ⟨?_,by omega⟩
      rw [if_neg h2,if_neg h5]

theorem three_le_order (K : LocalKnots f) (hE : K.gap 2<K.gap 1)
    (hm : model K=.orders3to5) : 3≤order K := by
  rcases model_cases K hE with ⟨h,_⟩|⟨_,h,_⟩|⟨h,_⟩
  · rw [hm] at h
    cases h
  · exact h
  · rw [hm] at h
    cases h

theorem six_le_order (K : LocalKnots f) (hE : K.gap 2<K.gap 1)
    (hm : model K=.order6up) : 6≤order K := by
  rcases model_cases K hE with ⟨h,_⟩|⟨h,_,_⟩|⟨_,h⟩
  · rw [hm] at h
    cases h
  · rw [hm] at h
    cases h
  · exact h

/-- The inequality `ρ=E/d≤r/h` of the paper, cleared of denominators. -/
theorem ratio_le (K : LocalKnots f) (hE : K.gap 2<K.gap 1) :
    K.gap 2*height (model K)≤K.gap 1*ceiling (model K) := by
  obtain ⟨g,e,hg,he,heo,h1,h2⟩ := order_data K hE
  rcases model_cases K hE with ⟨hm,ho⟩|⟨hm,ho3,ho5⟩|⟨hm,ho⟩
  · have he1 : e=1 := by omega
    rw [hm,h1,h2,ho,he1]
    simp only [height,ceiling]
    omega
  · have h5 : e*5≤order K*4 := by omega
    rw [hm,h1,h2]
    simp only [height,ceiling]
    calc g*e*5=g*(e*5) := by ring
      _ ≤ g*(order K*4) := Nat.mul_le_mul_left g h5
      _ = g*order K*4 := by ring
  · rw [hm]
    simp only [height,ceiling]
    omega

theorem ratio01_pos (K : LocalKnots f) : 0<K.radius 0/K.radius 1 :=
  div_pos (K.radius_pos 0) (K.radius_pos 1)
theorem ratio01_lt_one (K : LocalKnots f) : K.radius 0/K.radius 1<1 :=
  (div_lt_one (K.radius_pos 1)).mpr (K.radius_mono (by decide))
theorem ratio12_pos (K : LocalKnots f) : 0<K.radius 1/K.radius 2 :=
  div_pos (K.radius_pos 1) (K.radius_pos 2)
theorem ratio12_lt_one (K : LocalKnots f) : K.radius 1/K.radius 2<1 :=
  (div_lt_one (K.radius_pos 2)).mpr (K.radius_mono (by decide))

theorem a_pos (K : LocalKnots f) : 0<a K := Real.rpow_pos_of_pos (ratio01_pos K) _
theorem b_pos (K : LocalKnots f) : 0<b K := Real.rpow_pos_of_pos (ratio12_pos K) _

/-- `a^h=(r₀/r₁)^d`: the magnitude at the middle knot of the first tied coefficient. -/
theorem a_pow_height (K : LocalKnots f) :
    (a K)^height (model K)=(K.radius 0/K.radius 1)^K.gap 1 := by
  have hh : (height (model K):ℝ)≠0 := by exact_mod_cast (height_pos (model K)).ne'
  calc (a K)^height (model K)=(a K)^((height (model K):ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ = (K.radius 0/K.radius 1)^
        (((K.gap 1:ℝ)/(height (model K):ℝ))*(height (model K):ℝ)) := by
      rw [a,←Real.rpow_mul (ratio01_pos K).le]
    _ = (K.radius 0/K.radius 1)^((K.gap 1:ℕ):ℝ) := by rw [div_mul_cancel₀ _ hh]
    _ = _ := Real.rpow_natCast _ _

/-- `b^r≤(r₁/r₂)^E`: the forward attenuation replacing `ρ` by `r/h`. -/
theorem b_pow_ceiling_le (K : LocalKnots f) (hE : K.gap 2<K.gap 1) :
    (b K)^ceiling (model K)≤(K.radius 1/K.radius 2)^K.gap 2 := by
  have hh : (0:ℝ)<height (model K) := by exact_mod_cast height_pos (model K)
  have hr : (K.gap 2:ℝ)≤(K.gap 1:ℝ)/(height (model K):ℝ)*(ceiling (model K):ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hh]
    exact_mod_cast ratio_le K hE
  calc (b K)^ceiling (model K)=(b K)^((ceiling (model K):ℕ):ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ = (K.radius 1/K.radius 2)^
        (((K.gap 1:ℝ)/(height (model K):ℝ))*(ceiling (model K):ℝ)) := by
      rw [b,←Real.rpow_mul (ratio12_pos K).le]
    _ ≤ (K.radius 1/K.radius 2)^((K.gap 2:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (ratio12_pos K) (ratio12_lt_one K).le hr
    _ = _ := Real.rpow_natCast _ _

theorem a_lt_one (K : LocalKnots f) : a K<1 := by
  have hd : (0:ℝ)<(K.gap 1:ℝ)/(height (model K):ℝ) :=
    div_pos (by exact_mod_cast K.gap_pos 1) (by exact_mod_cast height_pos (model K))
  exact Real.rpow_lt_one (ratio01_pos K).le (ratio01_lt_one K) hd

theorem b_lt_one (K : LocalKnots f) : b K<1 := by
  have hd : (0:ℝ)<(K.gap 1:ℝ)/(height (model K):ℝ) :=
    div_pos (by exact_mod_cast K.gap_pos 1) (by exact_mod_cast height_pos (model K))
  exact Real.rpow_lt_one (ratio12_pos K).le (ratio12_lt_one K) hd

theorem coeff_ne (K : LocalKnots f) : ∀ i : Fin 4, Mt51a.coeff f (K.index i)≠0
  | 0 => (isMax_zero_zero K).1
  | 1 => (isMax_one_one K).1
  | 2 => (isMax_two_two K).1
  | 3 => (isMax_two_three K).1

theorem norm_phase_index (K : LocalKnots f) (i : Fin 4) : ‖phase f (K.index i)‖=1 :=
  norm_phase (coeff_ne K i)

theorem phase_ne_zero (K : LocalKnots f) (i : Fin 4) : phase f (K.index i)≠0 := by
  intro he
  have hn := norm_phase_index K i
  rw [he,norm_zero] at hn
  exact zero_ne_one hn

theorem star_phase_mul (K : LocalKnots f) (i : Fin 4) :
    (starRingEnd ℂ) (phase f (K.index i))*phase f (K.index i)=1 := by
  rw [←Complex.inv_eq_conj (norm_phase_index K i),inv_mul_cancel₀ (phase_ne_zero K i)]

theorem norm_xi (K : LocalKnots f) : ‖xi K‖=1 := by
  simp only [xi,norm_div,norm_mul,norm_pow,norm_phase_index,one_mul,one_pow,div_one]

theorem xi_re_mem (K : LocalKnots f) : -1≤(xi K).re ∧ (xi K).re≤1 := by
  have h := Complex.abs_re_le_norm (xi K)
  rw [norm_xi] at h
  exact abs_le.mp h

/-- `cos(πt)=Re ξ`. -/
theorem cos_t (K : LocalKnots f) : Real.cos (Real.pi*t K)=(xi K).re := by
  have he : Real.pi*t K=Real.arccos (xi K).re := by
    unfold t
    field_simp
  rw [he]
  exact Real.cos_arccos (xi_re_mem K).1 (xi_re_mem K).2

theorem t_nonneg (K : LocalKnots f) : 0≤t K :=
  div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
theorem t_le_one (K : LocalKnots f) : t K≤1 :=
  (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)

/-- Every parameter point of an actual configuration lies in the closed unit cube. -/
theorem point_mem (K : LocalKnots f) : ∀ i, point K i∈Set.Icc (0:ℝ) 1
  | 0 => ⟨(a_pos K).le,(a_lt_one K).le⟩
  | 1 => ⟨(b_pos K).le,(b_lt_one K).le⟩
  | 2 => ⟨t_nonneg K,t_le_one K⟩

end
end Erdos513.DropPrune
