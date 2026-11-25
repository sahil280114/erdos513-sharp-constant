/- Exact coefficient transport for the two-sided tests.
Sections 5/7, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedFourier

namespace Erdos513.MixedTransport

open Complex MixedFourier
noncomputable section

theorem anchored_radial_transport {f : ℂ → ℂ} {r s : ℝ} (hr : 0<r) (hs : 0<s)
    {M : ℕ} (hM : Mt51a.coeff f M≠0) (j : ℤ) :
    Mt51a.cc f s j/Mt51a.cc f s (M:ℤ)=
      (((r/s)^((M:ℤ)-j):ℝ):ℂ)*(Mt51a.cc f r j/Mt51a.cc f r (M:ℤ)) := by
  by_cases hj : 0≤j
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
    have hsC : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
    have hρ : (r/s:ℝ)≠0 := div_ne_zero hr.ne' hs.ne'
    rw [Mt51a.cc_natCast,Mt51a.cc_natCast,Mt51a.cc_natCast,Mt51a.cc_natCast,
      zpow_sub₀ hρ,zpow_natCast,zpow_natCast]
    simp only [Complex.ofReal_div,Complex.ofReal_pow,div_pow]
    field_simp
  · rw [Mt51a.cc_of_neg s (by omega),Mt51a.cc_of_neg r (by omega)]
    simp

theorem same_anchor_transport {f : ℂ → ℂ} {r s : ℝ} (hr : 0<r) (hs : 0<s)
    {n : ℕ} (hn : Mt51a.coeff f n≠0) (j : ℤ) :
    coefficient f s n j=(((r/s)^(-j):ℝ):ℂ)*coefficient f r n j := by
  unfold coefficient
  rw [anchored_radial_transport hr hs hn]
  rw [show (n:ℤ)-((n:ℤ)+j)=-j by omega]

theorem change_anchor {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {n m : ℕ}
    (hn : Mt51a.IsMax f r n) (hm : Mt51a.IsMax f r m) (j : ℤ) :
    coefficient f r m j=coefficient f r n ((m:ℤ)-(n:ℤ)+j)/
      coefficient f r n ((m:ℤ)-(n:ℤ)) := by
  have hn0 := Analytic.cc_ne_zero_of_isMax hr hn
  have hm0 := Analytic.cc_ne_zero_of_isMax hr hm
  unfold coefficient
  rw [show (n:ℤ)+((m:ℤ)-(n:ℤ)+j)=(m:ℤ)+j by omega,
    show (n:ℤ)+((m:ℤ)-(n:ℤ))=(m:ℤ) by omega]
  field_simp

/-- Adjacent profiles are normalized by their lower tied complex terms.
The anchor phase is therefore conjugated in the exact transport identity. -/
theorem adjacent_transport {f : ℂ → ℂ} {r s : ℝ} (hr : 0<r) (hs : 0<s)
    {n m : ℕ} (hn : Mt51a.IsMax f r n) (hm : Mt51a.IsMax f r m) (j : ℤ) :
    coefficient f s m j=star (coefficient f r n ((m:ℤ)-(n:ℤ)))*
      (((r/s)^(-j):ℝ):ℂ)*coefficient f r n ((m:ℤ)-(n:ℤ)+j) := by
  rw [same_anchor_transport hr hs hm.1,change_anchor hr hn hm]
  have hA := norm_coefficient_eq_one hr hn hm
  simp only [div_eq_mul_inv,Complex.inv_eq_conj hA,Complex.star_def]
  ring

/-- One actual sequence of consecutive tied indices and radii; extra ties
are harmless for all Fourier identities in this file. -/
structure Knots (f : ℂ → ℂ) where
  radius : ℕ → ℝ
  index : ℕ → ℕ
  radius_pos : ∀ k, 0<radius k
  radius_mono : StrictMono radius
  index_mono : StrictMono index
  lower_active : ∀ k, Mt51a.IsMax f (radius k) (index k)
  upper_active : ∀ k, Mt51a.IsMax f (radius k) (index (k+1))

def Knots.gap {f : ℂ → ℂ} (a : Knots f) (k : ℕ) : ℕ := a.index (k+1)-a.index k
def Knots.h {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (j : ℤ) : ℂ :=
  coefficient f (a.radius k) (a.index k) j
def Knots.phase {f : ℂ → ℂ} (a : Knots f) (k : ℕ) : ℂ := a.h k (a.gap k:ℤ)
def Knots.decay {f : ℂ → ℂ} (a : Knots f) (k d : ℕ) : ℝ :=
  (a.radius k/a.radius (k+1))^d

theorem Knots.gap_pos {f : ℂ → ℂ} (a : Knots f) (k : ℕ) : 0<a.gap k :=
  Nat.sub_pos_of_lt (a.index_mono (Nat.lt_succ_self k))

theorem Knots.gap_cast {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    (a.gap k:ℤ)=(a.index (k+1):ℤ)-(a.index k:ℤ) := by
  unfold Knots.gap
  exact Nat.cast_sub (a.index_mono (Nat.lt_succ_self k)).le

theorem Knots.h_zero {f : ℂ → ℂ} (a : Knots f) (k : ℕ) : a.h k 0=1 :=
  coefficient_zero (a.radius_pos k) (a.lower_active k)

theorem Knots.norm_h_le {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (j : ℤ) : ‖a.h k j‖≤1 :=
  norm_coefficient_le_one (a.radius_pos k) (a.lower_active k) j

theorem Knots.norm_phase {f : ℂ → ℂ} (a : Knots f) (k : ℕ) : ‖a.phase k‖=1 := by
  unfold Knots.phase Knots.h
  rw [a.gap_cast k]
  exact norm_coefficient_eq_one (a.radius_pos k) (a.lower_active k) (a.upper_active k)

theorem Knots.transport {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (j : ℤ) :
    a.h (k+1) j=star (a.phase k)*
      (((a.radius k/a.radius (k+1))^(-j):ℝ):ℂ)*a.h k ((a.gap k:ℤ)+j) := by
  simpa only [Knots.h,Knots.phase,a.gap_cast k] using
    adjacent_transport (a.radius_pos k) (a.radius_pos (k+1)) (a.lower_active k) (a.upper_active k) j

theorem Knots.decay_pos {f : ℂ → ℂ} (a : Knots f) (k d : ℕ) : 0<a.decay k d :=
  pow_pos (div_pos (a.radius_pos k) (a.radius_pos (k+1))) d

theorem Knots.decay_lt_one {f : ℂ → ℂ} (a : Knots f) (k d : ℕ) (hd : 0<d) :
    a.decay k d<1 := by
  apply pow_lt_one₀ (div_nonneg (a.radius_pos k).le (a.radius_pos (k+1)).le)
    ((div_lt_one (a.radius_pos (k+1))).mpr (a.radius_mono (Nat.lt_succ_self k))) hd.ne'

theorem Knots.phase_star_mul {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    star (a.phase k)*a.phase k=1 := by
  have h0 : a.phase k≠0 := by
    intro he
    have hn := a.norm_phase k
    simp [he] at hn
  rw [Complex.star_def,←Complex.inv_eq_conj (a.norm_phase k),inv_mul_cancel₀ h0]

theorem Knots.phase_mul_star {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    a.phase k*star (a.phase k)=1 := by
  rw [mul_comm,a.phase_star_mul k]

theorem Knots.left_anchor {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    a.h (k+1) (-(a.gap k:ℤ))=(a.decay k (a.gap k):ℂ)*star (a.phase k) := by
  rw [a.transport k,add_neg_cancel,a.h_zero k,neg_neg,zpow_natCast]
  unfold Knots.decay
  ring

theorem Knots.right_anchor {f : ℂ → ℂ} (a : Knots f) (k : ℕ) :
    a.h k ((a.gap k:ℤ)+(a.gap (k+1):ℤ))=
      (a.decay k (a.gap (k+1)):ℂ)*a.phase k*a.phase (k+1) := by
  have he := a.transport k (a.gap (k+1):ℤ)
  change a.phase (k+1)=_ at he
  rw [zpow_neg,zpow_natCast,Complex.ofReal_inv] at he
  change a.phase (k+1)=star (a.phase k)*(a.decay k (a.gap (k+1)):ℂ)⁻¹*
    a.h k ((a.gap k:ℤ)+(a.gap (k+1):ℤ)) at he
  rw [he]
  have hd : (a.decay k (a.gap (k+1)):ℂ)≠0 := by exact_mod_cast (a.decay_pos k _).ne'
  rw [show (a.decay k (a.gap (k+1)):ℂ)*a.phase k*
      (star (a.phase k)*(a.decay k (a.gap (k+1)):ℂ)⁻¹*
        a.h k ((a.gap k:ℤ)+(a.gap (k+1):ℤ)))=
      ((a.decay k (a.gap (k+1)):ℂ)*(a.decay k (a.gap (k+1)):ℂ)⁻¹)*
        (a.phase k*star (a.phase k))*a.h k ((a.gap k:ℤ)+(a.gap (k+1):ℤ)) by ring]
  rw [mul_inv_cancel₀ hd,a.phase_mul_star k,one_mul,one_mul]

end
end Erdos513.MixedTransport
