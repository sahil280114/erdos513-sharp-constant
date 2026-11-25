/-
The additional interpolation allowance for vertex-dependent complex raw rows.
The raw entry is interpolated before transport. Its actual second derivative
contains the mixed term twice, yielding w² M B₂ /8 + w D B₁ /4.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsParameterCertificates

namespace Erdos513.SurrogateParameter

open Set SurrogateInterpolation
open scoped Topology

noncomputable section

def rawLine (r0 r1 : ℂ) (s : ℝ) : ℂ := r0+s • (r1-r0)

theorem rawLine_affine (r0 r1 : ℂ) (s : ℝ) :
    rawLine r0 r1 s=(1-s) • r0+s • r1 := by
  simp only [rawLine,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

@[simp] theorem rawLine_zero (r0 r1 : ℂ) : rawLine r0 r1 0=r0 := by simp [rawLine]
@[simp] theorem rawLine_one (r0 r1 : ℂ) : rawLine r0 r1 1=r1 := by simp [rawLine]

theorem rawLine_hasDerivAt (r0 r1 : ℂ) (s : ℝ) :
    HasDerivAt (rawLine r0 r1) (r1-r0) s := by
  unfold rawLine
  convert ((hasDerivAt_id s).smul_const (r1-r0)).const_add r0 using 1 <;>
    simp only [one_smul,id_eq]

theorem rawLine_norm_le (r0 r1 : ℂ) {s M : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h0 : ‖r0‖ ≤ M) (h1 : ‖r1‖ ≤ M) : ‖rawLine r0 r1 s‖ ≤ M := by
  rw [rawLine_affine]
  calc
    _ ≤ ‖(1-s) • r0‖+‖s • r1‖ := norm_add_le _ _
    _ = (1-s)*‖r0‖+s*‖r1‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
    _ ≤ (1-s)*M+s*M := add_le_add
      (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left h1 hs.1)
    _ = M := by ring

def rawProductD (r0 r1 : ℂ) (g g' : ℝ → ℂ) (s : ℝ) : ℂ :=
  (r1-r0)*g s+rawLine r0 r1 s*g' s

def rawProductD2 (r0 r1 : ℂ) (g' g'' : ℝ → ℂ) (s : ℝ) : ℂ :=
  2*(r1-r0)*g' s+rawLine r0 r1 s*g'' s

theorem rawProduct_hasDerivAt (r0 r1 : ℂ) {g : ℝ → ℂ} {g' : ℂ} {s : ℝ}
    (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => rawLine r0 r1 t*g t)
      ((r1-r0)*g s+rawLine r0 r1 s*g') s :=
  (rawLine_hasDerivAt r0 r1 s).mul hg

theorem rawProductD_hasDerivAt (r0 r1 : ℂ) {g g' : ℝ → ℂ} {g'' : ℂ} {s : ℝ}
    (hg : HasDerivAt g (g' s) s) (hg' : HasDerivAt g' g'' s) :
    HasDerivAt (rawProductD r0 r1 g g')
      (2*(r1-r0)*g' s+rawLine r0 r1 s*g'') s := by
  convert (hg.const_mul (r1-r0)).add ((rawLine_hasDerivAt r0 r1 s).mul hg') using 1
  · rfl
  · ring

theorem rawProductD2_norm_le (r0 r1 : ℂ) (g' g'' : ℝ → ℂ)
    {s M D B1 B2 : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h0 : ‖r0‖ ≤ M) (h1 : ‖r1‖ ≤ M) (hD : ‖r1-r0‖ ≤ D)
    (hB1 : ‖g' s‖ ≤ B1) (hB2 : ‖g'' s‖ ≤ B2) :
    ‖rawProductD2 r0 r1 g' g'' s‖ ≤ M*B2+2*D*B1 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h0
  have hDn : 0 ≤ D := (norm_nonneg _).trans hD
  have hR := rawLine_norm_le r0 r1 hs h0 h1
  calc
    _ ≤ ‖2*(r1-r0)*g' s‖+‖rawLine r0 r1 s*g'' s‖ := norm_add_le _ _
    _ = 2*‖r1-r0‖*‖g' s‖+‖rawLine r0 r1 s‖*‖g'' s‖ := by
      simp only [norm_mul,Complex.norm_ofNat]
    _ ≤ 2*D*B1+M*B2 := add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) hB1
        (norm_nonneg _) (by positivity))
      (mul_le_mul hR hB2 (norm_nonneg _) hM)
    _ = _ := by ring

/-- Exact mixed-product interpolation error in normalized coordinates. -/
theorem raw_product_interpolation_le (r0 r1 : ℂ) (g g' g'' : ℝ → ℂ)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g' (g'' t) t)
    (hc : ContinuousOn g'' (Icc (0:ℝ) 1))
    {s M D B1 B2 : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h0 : ‖r0‖ ≤ M) (h1 : ‖r1‖ ≤ M) (hD : ‖r1-r0‖ ≤ D)
    (hB1 : ∀ t ∈ Icc (0:ℝ) 1, ‖g' t‖ ≤ B1)
    (hB2 : ∀ t ∈ Icc (0:ℝ) 1, ‖g'' t‖ ≤ B2) :
    ‖(1-s) • (r0*g 0)+s • (r1*g 1)-rawLine r0 r1 s*g s‖ ≤
      M*B2/8+D*B1/4 := by
  have hcg' : ContinuousOn g' (Icc (0:ℝ) 1) :=
    fun t ht => (hg' t ht).continuousAt.continuousWithinAt
  have hcR : Continuous (rawLine r0 r1) := by unfold rawLine; fun_prop
  have hcD2 : ContinuousOn (rawProductD2 r0 r1 g' g'') (Icc (0:ℝ) 1) :=
    (continuousOn_const.mul hcg').add (hcR.continuousOn.mul hc)
  have h := norm_affine_sub_le_eighth
    (fun t ht => rawProduct_hasDerivAt r0 r1 (hg t ht))
    (fun t ht => rawProductD_hasDerivAt r0 r1 (hg t ht) (hg' t ht)) hcD2 hs
    (fun t ht => rawProductD2_norm_le r0 r1 g' g'' ht h0 h1 hD (hB1 t ht) (hB2 t ht))
  simp only [affine,rawLine_zero,rawLine_one] at h
  convert h using 1 <;> ring

/-- Physical interval form, exactly the source's vertex-dependent-row
allowance. Width zero is covered without dividing by the width. -/
theorem raw_product_interval_interpolation_le (r0 r1 : ℂ) (g g' g'' : ℝ → ℂ)
    {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc a b, HasDerivAt g' (g'' t) t)
    (hc : ContinuousOn g'' (Icc a b))
    {s M D B1 B2 : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h0 : ‖r0‖ ≤ M) (h1 : ‖r1‖ ≤ M) (hD : ‖r1-r0‖ ≤ D)
    (hB1 : ∀ t ∈ Icc a b, ‖g' t‖ ≤ B1)
    (hB2 : ∀ t ∈ Icc a b, ‖g'' t‖ ≤ B2) :
    ‖(1-s) • (r0*g a)+s • (r1*g b)-rawLine r0 r1 s*g (rescale a b s)‖ ≤
      (b-a)^2*M*B2/8+(b-a)*D*B1/4 := by
  let f := fun t => g (rescale a b t)
  let f' := fun t => (b-a) • g' (rescale a b t)
  let f'' := fun t => (b-a)^2 • g'' (rescale a b t)
  have hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t :=
    fun t ht => (hg _ (rescale_mem hab ht)).scomp t (rescale_hasDerivAt a b t)
  have hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' t) t := by
    intro t ht
    simpa only [f',f'',smul_smul,pow_two,Function.comp_def,Pi.smul_def] using
      ((hg' _ (rescale_mem hab ht)).scomp t (rescale_hasDerivAt a b t)).const_smul (b-a)
  have hfc : ContinuousOn f'' (Icc (0:ℝ) 1) :=
    (hc.comp (by unfold rescale; fun_prop) (fun t ht => rescale_mem hab ht)).const_smul ((b-a)^2:ℝ)
  have hb1 : ∀ t ∈ Icc (0:ℝ) 1, ‖f' t‖ ≤ (b-a)*B1 := by
    intro t ht
    change ‖((b-a):ℝ) • g' (rescale a b t)‖ ≤ (b-a)*B1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mul_le_mul_of_nonneg_left (hB1 _ (rescale_mem hab ht)) (sub_nonneg.mpr hab)
  have hb2 : ∀ t ∈ Icc (0:ℝ) 1, ‖f'' t‖ ≤ (b-a)^2*B2 := by
    intro t ht
    change ‖((b-a)^2:ℝ) • g'' (rescale a b t)‖ ≤ (b-a)^2*B2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB2 _ (rescale_mem hab ht)) (sq_nonneg _)
  have h := raw_product_interpolation_le r0 r1 f f' f'' hf hf' hfc hs h0 h1 hD hb1 hb2
  simp only [f,rescale,mul_zero,add_zero,mul_one,add_sub_cancel] at h
  dsimp only [rescale]
  convert h using 1 <;> ring

end
end Erdos513.SurrogateParameter
