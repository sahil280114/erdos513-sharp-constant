/- The geometric negative-coefficient bounds supplied by the earlier
maximum-term knot in Section 6 of Hexagon2611.00583v1.
These are statements about actual Taylor coefficients at positive radii.
Prepared with AI assistance. -/
import Erdos513.PlateauEntireProjection

namespace Erdos513.PlateauCoefficientDecay

open Complex PlateauFourier PlateauEntireProjection
noncomputable section

theorem term_before_max {f : ℂ → ℂ} {t r : ℝ} (ht : 0<t) (hr : 0<r)
    {N j : ℕ} (hN : Mt51a.IsMax f t N) (hj : j ≤ N) :
    Mt51a.term f r j ≤ Mt51a.term f r N*(t/r)^(N-j) := by
  have h := mul_le_mul_of_nonneg_right (hN.2 j) (pow_nonneg (div_nonneg hr.le ht.le) j)
  have hleft : Mt51a.term f t j*(r/t)^j=Mt51a.term f r j := by
    unfold Mt51a.term
    rw [div_pow]
    field_simp
  have hright : Mt51a.term f t N*(r/t)^j=Mt51a.term f r N*(t/r)^(N-j) := by
    unfold Mt51a.term
    have htN : t^N=t^j*t^(N-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
    have hrN : r^N=r^j*r^(N-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
    rw [htN,hrN,div_pow,div_pow]
    field_simp
  rwa [hleft,hright] at h

theorem normalized_before_max {f : ℂ → ℂ} {t r : ℝ} (ht : 0<t) (hr : 0<r)
    {N : ℕ} (hN : Mt51a.IsMax f t N) {γ : ℂ}
    (hγ : Mt51a.term f r N ≤ ‖γ‖) (j : ℤ) (hj : j ≤ (N:ℤ)) :
    ‖Mt51a.cc f r j/γ‖ ≤ (t/r)^(((N:ℤ)-j).toNat) := by
  by_cases hj0 : 0 ≤ j
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    have hjN : j ≤ N := by exact_mod_cast hj
    have hγ0 : 0<‖γ‖ := (Mt51a.term_pos hr hN.1).trans_le hγ
    rw [norm_div,Mt51a.norm_cc_natCast hr.le,div_le_iff₀ hγ0]
    have hdist : ((N:ℤ)-(j:ℤ)).toNat=N-j := by omega
    rw [hdist]
    apply (term_before_max ht hr hN hjN).trans
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_right hγ (pow_nonneg (div_nonneg ht.le hr.le) (N-j)))
  · rw [Mt51a.cc_of_neg r (by omega),zero_div,norm_zero]
    exact pow_nonneg (div_nonneg ht.le hr.le) _

theorem normalized_before_max_at_later_radius {f : ℂ → ℂ} {t r s : ℝ}
    (ht : 0<t) (hr : 0<r) (hrs : r ≤ s) {N : ℕ} (hN : Mt51a.IsMax f t N)
    {γ : ℂ} (hγ : Mt51a.term f s N ≤ ‖γ‖) (j : ℤ) (hj : j ≤ (N:ℤ)) :
    ‖Mt51a.cc f s j/γ‖ ≤ (t/r)^(((N:ℤ)-j).toNat) := by
  have hs := hr.trans_le hrs
  apply (normalized_before_max ht hs hN hγ j hj).trans
  exact pow_le_pow_left₀ (div_nonneg ht.le hs.le)
    (div_le_div_of_nonneg_left ht.le hr hrs) _

/-- Deleted first-residue coefficients pay q^(-k). -/
theorem first_residue_decay {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t r s : ℝ} (ht : 0<t) (hr : 0<r) (hrs : r ≤ s)
    {N d : ℕ} [NeZero d] (hN : Mt51a.IsMax f t N)
    {γ : ℂ} (hγ : Mt51a.term f s N ≤ ‖γ‖) (k : ℤ) (hk : k<0) :
    ‖coeff (residue f s γ d (N:ℤ)) k‖ ≤ ((t/r)^d)^((-k).toNat) := by
  rw [coeff_residue hf (hr.trans_le hrs)]
  have hd : (0:ℤ) ≤ d := by positivity
  have hj : (N:ℤ)+(d:ℤ)*k ≤ N := by nlinarith
  have h := normalized_before_max_at_later_radius ht hr hrs hN hγ
    ((N:ℤ)+(d:ℤ)*k) hj
  have he : ((N:ℤ)-((N:ℤ)+(d:ℤ)*k)).toNat=d*(-k).toNat := by
    rw [show (N:ℤ)-((N:ℤ)+(d:ℤ)*k)=(d:ℤ)*(-k) by ring,
      Int.toNat_mul hd (by omega),Int.toNat_natCast]
  simpa only [he,pow_mul] using h

/-- The second residue leaves its degree -1 coefficient intact. Every
deleted coefficient has at least one full d-step of geometric decay. -/
theorem second_residue_decay {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t r s : ℝ} (ht : 0<t) (htr : t ≤ r) (hrs : r ≤ s)
    {N d E : ℕ} [NeZero d] (hEd : E<d) (hN : Mt51a.IsMax f t N)
    {γ : ℂ} (hγ : Mt51a.term f s N ≤ ‖γ‖) (k : ℤ) (hk : k< -1) :
    ‖coeff (residue f s γ d ((N:ℤ)+E)) k‖ ≤ ((t/r)^d)^((-1-k).toNat) := by
  have hr := ht.trans_le htr
  have hs := hr.trans_le hrs
  rw [coeff_residue hf hs]
  have hd : (0:ℤ) ≤ d := by positivity
  have hEdZ : (E:ℤ)<d := by exact_mod_cast hEd
  have hsmall : 0 ≤ (d:ℤ)*(-1-k) := mul_nonneg hd (by omega)
  have hj : (N:ℤ)+(E:ℤ)+(d:ℤ)*k ≤ N := by nlinarith
  have h := normalized_before_max_at_later_radius ht hr hrs hN hγ
    ((N:ℤ)+(E:ℤ)+(d:ℤ)*k) hj
  have hexp : d*(-1-k).toNat ≤ ((N:ℤ)-((N:ℤ)+(E:ℤ)+(d:ℤ)*k)).toNat := by
    have hcomp : (d:ℤ)*(-1-k) ≤ (N:ℤ)-((N:ℤ)+(E:ℤ)+(d:ℤ)*k) := by nlinarith
    have hto := Int.toNat_le_toNat hcomp
    rw [Int.toNat_mul (a:=(d:ℤ)) (b:=(-1-k)) hd (by omega),Int.toNat_natCast] at hto
    exact hto
  have hratio : t/r ≤ 1 := (div_le_one hr).mpr htr
  apply h.trans
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (div_nonneg ht.le hr.le) hratio hexp

end
end Erdos513.PlateauCoefficientDecay
