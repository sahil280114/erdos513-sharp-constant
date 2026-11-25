/- Exact positive radial transport of the actual modified plateau profiles.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1, Section 6.
Prepared with AI assistance. -/
import Erdos513.PlateauTruncatedResidues

namespace Erdos513.PlateauRadialTransport

open Complex PlateauFourier PlateauTruncatedResidues
noncomputable section

def normalizer (f : ℂ → ℂ) (r : ℝ) (M : ℕ) : ℂ := (Mt51a.term f r M:ℂ)

theorem normalizer_ne_zero {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {M : ℕ}
    (hM : Mt51a.coeff f M ≠ 0) : normalizer f r M ≠ 0 := by
  unfold normalizer
  exact_mod_cast (Mt51a.term_pos hr hM).ne'

theorem norm_normalizer {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    ‖normalizer f r M‖=Mt51a.term f r M := by
  rw [normalizer,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Mt51a.term_nonneg r hr M)]

theorem normalized_radial_transport {f : ℂ → ℂ} {r s : ℝ} (hr : 0<r) (hs : 0<s)
    {M : ℕ} (hM : Mt51a.coeff f M ≠ 0) (j : ℤ) :
    Mt51a.cc f s j/normalizer f s M=
      (((r/s)^((M:ℤ)-j):ℝ):ℂ)*(Mt51a.cc f r j/normalizer f r M) := by
  by_cases hj : 0 ≤ j
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hrC : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hA : (‖Mt51a.coeff f M‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hM
    have hρ : (r/s:ℝ) ≠ 0 := div_ne_zero hr.ne' hs.ne'
    rw [Mt51a.cc_natCast,Mt51a.cc_natCast,zpow_sub₀ hρ,zpow_natCast,zpow_natCast]
    simp only [normalizer,Mt51a.term,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_div,div_pow]
    field_simp
  · rw [Mt51a.cc_of_neg s (by omega),Mt51a.cc_of_neg r (by omega)]
    simp

/-- The identical real phase gauge at both radii preserves positive monomial
transport, and deletion at the same cutoff preserves it at every frequency. -/
theorem cleaned_transport {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r s : ℝ} (hr : 0<r) (hs : 0<s) {M : ℕ} (hM : Mt51a.coeff f M ≠ 0)
    {d : ℕ} [NeZero d] (n : ℕ) (z : ℂ) (β : ℝ) (K k : ℤ) :
    coeff (cleaned f s (normalizer f s M) d n z β K) k=
      (((r/s)^((M:ℤ)-((n:ℤ)+(d:ℤ)*k)):ℝ):ℂ)*
        coeff (cleaned f r (normalizer f r M) d n z β K) k := by
  rw [coeff_cleaned hf hs,coeff_cleaned hf hr]
  by_cases hk : k<K
  · simp only [if_pos hk,mul_zero]
  · simp only [if_neg hk]
    rw [normalized_radial_transport hr hs hM]
    have he (a b : ℂ) (ρ : ℝ) :
        ((a*((ρ:ℂ)*b)).re:ℂ)=(ρ:ℂ)*((a*b).re:ℂ) := by
      rw [show a*((ρ:ℂ)*b)=(ρ:ℂ)*(a*b) by ring]
      simp
    rw [show z*(Fejer.character k β*
        ((((r/s)^((M:ℤ)-((n:ℤ)+(d:ℤ)*k)):ℝ):ℂ)*
          (Mt51a.cc f r ((n:ℤ)+(d:ℤ)*k)/normalizer f r M)))=
        (z*Fejer.character k β)*
          ((((r/s)^((M:ℤ)-((n:ℤ)+(d:ℤ)*k)):ℝ):ℂ)*
            (Mt51a.cc f r ((n:ℤ)+(d:ℤ)*k)/normalizer f r M)) by ring,he]
    congr 2
    ring

theorem first_transport {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r s : ℝ} (hr : 0<r) (hs : 0<s) {N d : ℕ} [NeZero d]
    (hM : Mt51a.coeff f (N+d) ≠ 0) (z : ℂ) (β : ℝ) (k : ℤ) :
    coeff (cleaned f s (normalizer f s (N+d)) d N z β 0) k=
      ((((r/s)^d)^(1-k):ℝ):ℂ)*
        coeff (cleaned f r (normalizer f r (N+d)) d N z β 0) k := by
  rw [cleaned_transport hf hr hs hM]
  congr 2
  have he : ((N+d:ℕ):ℤ)-((N:ℤ)+(d:ℤ)*k)=(d:ℤ)*(1-k) := by push_cast; ring
  rw [he,zpow_mul,zpow_natCast]

theorem second_transport {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r s : ℝ} (hr : 0<r) (hs : 0<s) {N d E : ℕ} [NeZero d]
    (hM : Mt51a.coeff f (N+d) ≠ 0) (z : ℂ) (β : ℝ) (k : ℤ) :
    coeff (cleaned f s (normalizer f s (N+d)) d (N+E) z β (-1)) k=
      (((((r/s)^d)^(1-k))/((r/s)^E):ℝ):ℂ)*
        coeff (cleaned f r (normalizer f r (N+d)) d (N+E) z β (-1)) k := by
  rw [cleaned_transport hf hr hs hM]
  congr 2
  have he : ((N+d:ℕ):ℤ)-(((N+E:ℕ):ℤ)+(d:ℤ)*k)=(d:ℤ)*(1-k)-(E:ℤ) := by push_cast; ring
  rw [he,zpow_sub₀ (div_ne_zero hr.ne' hs.ne'),zpow_mul,zpow_natCast,zpow_natCast]

theorem real_cleaned_coefficient {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0<r) (γ : ℂ) {d : ℕ} [NeZero d] (n : ℕ)
    (z : ℂ) (β : ℝ) (K k : ℤ) :
    ((coeff (cleaned f r γ d n z β K) k).re:ℂ)=coeff (cleaned f r γ d n z β K) k := by
  rw [coeff_cleaned hf hr]
  split_ifs <;> simp

end
end Erdos513.PlateauRadialTransport
