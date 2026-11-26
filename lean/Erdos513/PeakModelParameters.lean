/- Parameters of the Section 9 peak models read off an actual local
configuration: `a=(r₀/r₁)^(E/h)`, `b=(r₁/r₂)^(E/h)` with `E=K.gap 1`, and for
the coincident models the gauge-invariant phase `ν=e^{iπt}` of `J₂`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9. Reused Lean foundations: Tejasvi Singh Tomar
(Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropModelMargin
import Erdos513.SurrogateSModels

namespace Erdos513.PeakModelParameters
open DropModelParameters
noncomputable section

variable {f : ℂ → ℂ}

/-- `a=e^{-L/h}`, so `a^h=(r₀/r₁)^E` with `E=K.gap 1`. -/
def a (K : LocalKnots f) (h : ℕ) : ℝ := (K.radius 0/K.radius 1)^((K.gap 1:ℝ)/(h:ℝ))
/-- `b=e^{-R/h}`, so `b^h=(r₁/r₂)^E` with `E=K.gap 1`. -/
def b (K : LocalKnots f) (h : ℕ) : ℝ := (K.radius 1/K.radius 2)^((K.gap 1:ℝ)/(h:ℝ))

theorem a_pos (K : LocalKnots f) (h : ℕ) : 0<a K h := Real.rpow_pos_of_pos (ratio01_pos K) _
theorem b_pos (K : LocalKnots f) (h : ℕ) : 0<b K h := Real.rpow_pos_of_pos (ratio12_pos K) _
theorem a_le_one (K : LocalKnots f) (h : ℕ) : a K h≤1 :=
  Real.rpow_le_one (ratio01_pos K).le (ratio01_lt_one K).le
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
theorem b_le_one (K : LocalKnots f) (h : ℕ) : b K h≤1 :=
  Real.rpow_le_one (ratio12_pos K).le (ratio12_lt_one K).le
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-! ### A unit complex number as `exp(iπt)` or its conjugate -/

theorem arccos_div_pi_mem (x : ℝ) : Real.arccos x/Real.pi ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩

theorem phase_arccos_re (z : ℂ) (hz : ‖z‖=1) :
    (SurrogateMonomialRows.phase (Real.arccos z.re/Real.pi)).re=z.re := by
  have hx := Complex.abs_re_le_norm z
  rw [hz] at hx
  have hb := abs_le.mp hx
  rw [SurrogateMonomialRows.phase,Complex.exp_ofReal_mul_I_re,
    mul_div_cancel₀ _ Real.pi_ne_zero,Real.cos_arccos hb.1 hb.2]

theorem phase_arccos_im (z : ℂ) (hz : ‖z‖=1) :
    (SurrogateMonomialRows.phase (Real.arccos z.re/Real.pi)).im=|z.im| := by
  have hn : z.re*z.re+z.im*z.im=1 := by
    have h := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at h
    linarith
  rw [SurrogateMonomialRows.phase,Complex.exp_ofReal_mul_I_im,
    mul_div_cancel₀ _ Real.pi_ne_zero,Real.sin_arccos,
    show 1-z.re^2=z.im^2 by nlinarith,Real.sqrt_sq_eq_abs]

theorem phase_arccos_of_im_nonneg (z : ℂ) (hz : ‖z‖=1) (h : 0≤z.im) :
    SurrogateMonomialRows.phase (Real.arccos z.re/Real.pi)=z :=
  Complex.ext (phase_arccos_re z hz) (by rw [phase_arccos_im z hz,abs_of_nonneg h])

theorem phase_arccos_of_im_nonpos (z : ℂ) (hz : ‖z‖=1) (h : z.im≤0) :
    SurrogateMonomialRows.phase (Real.arccos z.re/Real.pi)=(starRingEnd ℂ) z :=
  Complex.ext (by rw [phase_arccos_re z hz,Complex.conj_re])
    (by rw [phase_arccos_im z hz,abs_of_nonpos h,Complex.conj_im])

/-! ### The coincident phase -/

/-- Gauge-invariant phase of the coincident configuration `d+D=E`: after the
rotation and unit factors making `F₀,F₁,J₀` equal to 1, the anchor `J₂` is `ν`. -/
def nu (K : LocalKnots f) : ℂ :=
  ThreeKnotProfiles.phase f (K.index 3)*ThreeKnotProfiles.phase f (K.index 1)^2/
    (ThreeKnotProfiles.phase f (K.index 0)*ThreeKnotProfiles.phase f (K.index 2)^2)

theorem norm_nu (K : LocalKnots f) : ‖nu K‖=1 := by
  rw [nu,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,norm_phase_index,norm_phase_index,
    norm_phase_index,norm_phase_index]
  norm_num

/-- `ν` or its complex conjugate equals `exp(iπt)` for this `t∈[0,1]`. -/
def t (K : LocalKnots f) : ℝ := Real.arccos (nu K).re/Real.pi

theorem t_mem (K : LocalKnots f) : t K ∈ Set.Icc (0:ℝ) 1 := arccos_div_pi_mem _

theorem phase_t_of_im_nonneg (K : LocalKnots f) (h : 0≤(nu K).im) :
    SurrogateMonomialRows.phase (t K)=nu K := phase_arccos_of_im_nonneg _ (norm_nu K) h

theorem phase_t_of_im_nonpos (K : LocalKnots f) (h : (nu K).im≤0) :
    SurrogateMonomialRows.phase (t K)=(starRingEnd ℂ) (nu K) :=
  phase_arccos_of_im_nonpos _ (norm_nu K) h

/-! ### Parameter points -/

/-- Parameter point of a three-component model; the third coordinate is a
dummy (those models have no phase column). -/
def pointThree (μ : SurrogateSModels.Three.Model) (K : LocalKnots f) : Fin 3 → ℝ :=
  ![a K (SurrogateSModels.Three.height μ),b K (SurrogateSModels.Three.height μ),0]

/-- Parameter point `(a,b,t)` of a coincident model. -/
def pointTwo (μ : SurrogateSModels.Two.Model) (K : LocalKnots f) : Fin 3 → ℝ :=
  ![a K (SurrogateSModels.Two.height μ),b K (SurrogateSModels.Two.height μ),t K]

theorem pointThree_mem (μ : SurrogateSModels.Three.Model) (K : LocalKnots f) (i : Fin 3) :
    pointThree μ K i ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ i : Fin 3, ![a K (SurrogateSModels.Three.height μ),
      b K (SurrogateSModels.Three.height μ),(0:ℝ)] i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨(a_pos K _).le,a_le_one K _⟩
    · exact ⟨(b_pos K _).le,b_le_one K _⟩
    · exact ⟨le_rfl,zero_le_one⟩
  exact h i

theorem pointTwo_mem (μ : SurrogateSModels.Two.Model) (K : LocalKnots f) (i : Fin 3) :
    pointTwo μ K i ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ i : Fin 3, ![a K (SurrogateSModels.Two.height μ),
      b K (SurrogateSModels.Two.height μ),t K] i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨(a_pos K _).le,a_le_one K _⟩
    · exact ⟨(b_pos K _).le,b_le_one K _⟩
    · exact t_mem K
  exact h i

end
end Erdos513.PeakModelParameters
