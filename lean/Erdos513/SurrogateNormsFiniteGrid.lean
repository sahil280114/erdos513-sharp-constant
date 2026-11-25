/-
Finite Hilbert-space quadrature for Section 8. All grid samples are bundled
into one Euclidean vector, allowing the exact root-mean-square second-derivative
bound to feed the proved affine interpolation theorem.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsQuadratureCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Erdos513.SurrogateGrid

open Set MeasureTheory SurrogateNorms SurrogateInterpolation
open scoped BigOperators Topology

noncomputable section

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

abbrev Samples (κ ι : Type*) [Fintype κ] [Fintype ι] := EuclideanSpace ℂ (κ × ι)

def block (p : Samples κ ι) (k : κ) : ι → ℂ := fun i => p (k,i)

def mean (F : MagnitudeNorm ι) (p : Samples κ ι) : ℝ :=
  (∑ k, F.complex (block p k))/(Fintype.card κ:ℝ)

theorem sum_block_energy (p : Samples κ ι) :
    (∑ k, euclidean (block p k)^2)=‖p‖^2 := by
  simp only [euclidean,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,block]

theorem sum_block_norm_le (p : Samples κ ι) :
    (∑ k, euclidean (block p k)) ≤ Real.sqrt (Fintype.card κ)*‖p‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : κ => (1:ℝ))
    (fun k => euclidean (block p k))
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    sum_block_energy,Real.sqrt_sq (norm_nonneg p)] using h

theorem continuous_block (k : κ) : Continuous (fun p : Samples κ ι => block p k) :=
  continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : κ × ι => ℂ) (k,i)

theorem continuous_mean (F : MagnitudeNorm ι) : Continuous (mean (κ:=κ) F) := by
  unfold mean
  apply Continuous.div_const
  exact continuous_finset_sum _ (fun k _ => F.continuous_complex.comp (continuous_block k))

theorem convexOn_mean (F : MagnitudeNorm ι) : ConvexOn ℝ Set.univ (mean (κ:=κ) F) := by
  refine ⟨convex_univ,?_⟩
  intro p _ q _ a b ha hb hab
  dsimp [mean]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  exact F.convexOn_complex.2 (mem_univ _) (mem_univ _) ha hb hab

theorem mean_sub_le {F : MagnitudeNorm ι} (p q : Samples κ ι) :
    mean F p-mean F q ≤
      (Real.sqrt (Fintype.card κ)/(Fintype.card κ:ℝ))*‖p-q‖ := by
  have h : (∑ k, (F.complex (block p k)-F.complex (block q k))) ≤
      ∑ k, euclidean (block (p-q) k) := by
    apply Finset.sum_le_sum
    intro k _
    exact (le_abs_self _).trans (F.abs_complex_sub_le_euclidean _ _)
  have hb := h.trans (sum_block_norm_le (p-q))
  have hd := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (Fintype.card κ))
  simpa only [mean,Finset.sum_sub_distrib,sub_div,div_mul_eq_mul_div] using hd

theorem toSamples_hasDerivAt {f : ℝ → κ × ι → ℂ} {f' : κ × ι → ℂ} {t : ℝ}
    (hf : ∀ k, HasDerivAt (fun s => f s k) (f' k) t) :
    HasDerivAt (fun s => (WithLp.toLp 2 (f s) : Samples κ ι)) (WithLp.toLp 2 f') t := by
  exact (PiLp.hasFDerivAt_toLp 2 (f t)).comp_hasDerivAt t (hasDerivAt_pi.mpr hf)

theorem samples_norm_le_of_energy {p : Samples κ ι} {D : ℝ} (hD : 0 ≤ D)
    (hp : (∑ k, ‖p k‖^2) ≤ (Fintype.card κ:ℝ)*D^2) :
    ‖p‖ ≤ Real.sqrt (Fintype.card κ)*D := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hD)).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),EuclideanSpace.norm_sq_eq]
  exact hp

/-- A certified RMS second-derivative bound produces the exact 1/12 allowance
for the mean of an arbitrary proved magnitude norm. -/
theorem integral_mean_le (F : MagnitudeNorm ι)
    (f f' f'' : ℝ → κ × ι → ℂ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ∀ k, HasDerivAt (fun s => f s k) (f' t k) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, ∀ k, HasDerivAt (fun s => f' s k) (f'' t k) t)
    (hc : ∀ k, ContinuousOn (fun t => f'' t k) (Icc (0:ℝ) 1))
    {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, (∑ k, ‖f'' t k‖^2) ≤ (Fintype.card κ:ℝ)*D^2)
    (hκ : 0<Fintype.card κ) :
    (∫ t : ℝ in 0..1, mean F (WithLp.toLp 2 (f t))) ≤
      (mean F (WithLp.toLp 2 (f 0))+mean F (WithLp.toLp 2 (f 1)))/2+D/12 := by
  have hc' : ContinuousOn (fun t => (WithLp.toLp 2 (f'' t) : Samples κ ι)) (Icc (0:ℝ) 1) :=
    (PiLp.continuous_toLp 2 (fun _ : κ × ι => ℂ)).comp_continuousOn (continuousOn_pi.mpr hc)
  have h := integral_convex_value_le (convexOn_mean F) (continuous_mean F)
    (show 0 ≤ Real.sqrt (Fintype.card κ)/(Fintype.card κ:ℝ) by positivity)
    (mean_sub_le (F:=F)) (fun t ht => toSamples_hasDerivAt (hf t ht))
    (fun t ht => toSamples_hasDerivAt (hf' t ht)) hc'
    (D:=Real.sqrt (Fintype.card κ)*D)
    (fun t ht => samples_norm_le_of_energy hD (hbound t ht))
  have hn : (Fintype.card κ:ℝ) ≠ 0 := by exact_mod_cast hκ.ne'
  have he : (Real.sqrt (Fintype.card κ)/(Fintype.card κ:ℝ))*
      (Real.sqrt (Fintype.card κ)*D)=D := by
    rw [div_mul_eq_mul_div]
    rw [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact mul_div_cancel_left₀ D hn
  rwa [he] at h

/-- Closed-grid endpoint matching turns the trapezoid mean into the value at
one grid, exactly as in the angular certificate formula. -/
theorem integral_closed_grid_le (F : MagnitudeNorm ι)
    (f f' f'' : ℝ → κ × ι → ℂ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ∀ k, HasDerivAt (fun s => f s k) (f' t k) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, ∀ k, HasDerivAt (fun s => f' s k) (f'' t k) t)
    (hc : ∀ k, ContinuousOn (fun t => f'' t k) (Icc (0:ℝ) 1))
    {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, (∑ k, ‖f'' t k‖^2) ≤ (Fintype.card κ:ℝ)*D^2)
    (hκ : 0<Fintype.card κ) (σ : Equiv.Perm κ)
    (hclose : ∀ k i, f 1 (k,i)=f 0 (σ k,i)) :
    (∫ t : ℝ in 0..1, mean F (WithLp.toLp 2 (f t))) ≤
      mean F (WithLp.toLp 2 (f 0))+D/12 := by
  have h := integral_mean_le F f f' f'' hf hf' hc hD hbound hκ
  have he : mean F (WithLp.toLp 2 (f 1))=mean F (WithLp.toLp 2 (f 0)) := by
    change (∑ k, F.complex (fun i => f 1 (k,i)))/(Fintype.card κ:ℝ)=
      (∑ k, F.complex (fun i => f 0 (k,i)))/(Fintype.card κ:ℝ)
    simp_rw [hclose]
    congr 1
    apply Fintype.sum_equiv σ
    intro k
    rfl
  rw [he] at h
  linarith

end
end Erdos513.SurrogateGrid
