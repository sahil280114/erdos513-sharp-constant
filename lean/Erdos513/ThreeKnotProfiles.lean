/- Consistently phased actual profiles at three consecutive knots.
The positive maximum term is the common normalization used in Section 8.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateFourierDuality
import Erdos513.MixedTransport

namespace Erdos513.ThreeKnotProfiles
open Complex MixedTransport MixedFourier PlateauFourier
noncomputable section

def coefficient (f : ℂ → ℂ) (r : ℝ) (n : ℕ) (j : ℤ) : ℂ :=
  Mt51a.cc f r ((n:ℤ)+j)/(Mt51a.maxTerm f r:ℂ)
def profile (f : ℂ → ℂ) (r : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  Fejer.character (-(n:ℤ)) θ*
    PlateauEntireProjection.boundary f r (Mt51a.maxTerm f r:ℂ) θ
def phase (f : ℂ → ℂ) (n : ℕ) : ℂ := Mt51a.coeff f n/(‖Mt51a.coeff f n‖:ℂ)

theorem maxTerm_pos {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {n : ℕ}
    (hn : Mt51a.IsMax f r n) : 0<Mt51a.maxTerm f r := by
  rw [Mt51a.maxTerm_eq_of_isMax hn]
  exact Mt51a.term_pos hr hn.1

theorem continuous_profile {f : ℂ → ℂ} (hf : Continuous f) (r : ℝ) (n : ℕ) :
    Continuous (profile f r n) :=
  (Fejer.continuous_character _).mul (PlateauEntireProjection.continuous_boundary hf _ _)

theorem coeff_profile {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r)
    (n : ℕ) (j : ℤ) : PlateauFourier.coeff (profile f r n) j=coefficient f r n j := by
  unfold profile
  rw [coeff_character_mul,PlateauEntireProjection.coeff_boundary hf hr]
  simp only [coefficient,sub_neg_eq_add,add_comm]

theorem profile_cap {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0<r)
    {m : ℕ} (hm : Mt51a.IsMax f r m) {C : ℝ}
    (hcap : Mt51a.maxModulus f r≤C*Mt51a.maxTerm f r) (n : ℕ) (θ : ℝ) :
    ‖profile f r n θ‖≤C := by
  rw [profile,norm_mul,Fejer.norm_character,one_mul]
  have hM := maxTerm_pos hr hm
  apply PlateauEntireProjection.norm_boundary_le hf hr.le (by exact_mod_cast hM.ne')
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM] using hcap

theorem anchor_phase {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {n : ℕ}
    (hn : Mt51a.IsMax f r n) : Mt51a.cc f r (n:ℤ)/(Mt51a.maxTerm f r:ℂ)=phase f n := by
  rw [Mt51a.cc_natCast,Mt51a.maxTerm_eq_of_isMax hn]
  unfold Mt51a.term phase
  simp only [Complex.ofReal_mul,Complex.ofReal_pow]
  have hrn : (r:ℂ)^n≠0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  exact mul_div_mul_right _ _ hrn

theorem norm_phase {f : ℂ → ℂ} {n : ℕ} (hn : Mt51a.coeff f n≠0) : ‖phase f n‖=1 := by
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hn)]

theorem coefficient_eq_anchored {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {n : ℕ}
    (hn : Mt51a.IsMax f r n) (j : ℤ) :
    coefficient f r n j=phase f n*MixedFourier.coefficient f r n j := by
  rw [←anchor_phase hr hn]
  unfold coefficient MixedFourier.coefficient
  have hc := Analytic.cc_ne_zero_of_isMax hr hn
  have hm : (Mt51a.maxTerm f r:ℂ)≠0 := by exact_mod_cast (maxTerm_pos hr hn).ne'
  field_simp

theorem same_anchor_transport {f : ℂ → ℂ} {r s : ℝ} (hr : 0<r) (hs : 0<s)
    {n : ℕ} (hnr : Mt51a.IsMax f r n) (hns : Mt51a.IsMax f s n) (j : ℤ) :
    coefficient f s n j=(((r/s)^(-j):ℝ):ℂ)*coefficient f r n j := by
  rw [coefficient_eq_anchored hs hns,coefficient_eq_anchored hr hnr,
    MixedTransport.same_anchor_transport hr hs hnr.1]
  ring

theorem change_index (f : ℂ → ℂ) (r : ℝ) (n m : ℕ) (j : ℤ) :
    coefficient f r n j=coefficient f r m ((n:ℤ)+j-(m:ℤ)) := by
  unfold coefficient
  congr 2
  omega

/-- Radial transport in the common index frame has no residual phase factor. -/
theorem shared_anchor_transport {f : ℂ → ℂ} {r s : ℝ} (hr : 0<r) (hs : 0<s)
    {m : ℕ} (hmr : Mt51a.IsMax f r m) (hms : Mt51a.IsMax f s m) (n : ℕ) (j : ℤ) :
    coefficient f s n j=(((r/s)^((m:ℤ)-(n:ℤ)-j):ℝ):ℂ)*coefficient f r n j := by
  rw [change_index f s n m j,change_index f r n m j,same_anchor_transport hr hs hmr hms]
  rw [show -((n:ℤ)+j-(m:ℤ))=(m:ℤ)-(n:ℤ)-j by omega]

theorem anchor_unit {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) {m : ℕ}
    (hm : Mt51a.IsMax f r m) (n : ℕ) :
    coefficient f r n ((m:ℤ)-(n:ℤ))=phase f m := by
  unfold coefficient
  rw [show (n:ℤ)+((m:ℤ)-(n:ℤ))=(m:ℤ) by omega]
  exact anchor_phase hr hm

end
end Erdos513.ThreeKnotProfiles
