/-
An elementary first-order theorem for the local minimum of the maximum of
two smooth real branches. The maximum's directional derivative is proved
from its actual left and right slopes; no minimax stationarity assumption or
implicit-function theorem is used.

Prepared for the Section4 theta minimization in
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance.
-/
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

namespace Erdos513.ThetaMinimaxFirstOrder

open Set Filter
open scoped Topology

/-- Equal values and equal derivatives make the maximum differentiable.
The left slope is the minimum of the two slopes; the right slope is their
maximum. Both limits are the given common derivative. -/
theorem hasDerivAt_max_of_common {f g : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hg : HasDerivAt g d x) (heq : f x = g x) :
    HasDerivAt (fun y => max (f y) (g y)) d x := by
  obtain ⟨hfl,hfr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf
  obtain ⟨hgl,hgr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hg
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · have h : Tendsto (fun y => min (slope f x y) (slope g x y)) (𝓝[<] x) (𝓝 d) := by
      simpa only [min_self] using hfl.min hgl
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope_def_field,heq,max_self]
    rw [min_div_div_right_of_nonpos (sub_nonpos.mpr hy.le),max_sub_sub_right]
  · have h : Tendsto (fun y => max (slope f x y) (slope g x y)) (𝓝[>] x) (𝓝 d) := by
      simpa only [max_self] using hfr.max hgr
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope_def_field,heq,max_self]
    rw [max_div_div_right (sub_nonneg.mpr hy.le),max_sub_sub_right]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {D0 D1 : E →L[ℝ] ℝ} {x v : E}

/-- A sole active differentiable branch at a local minimax point has zero
gradient. Therefore two nonzero gradients force both branches to be active. -/
theorem active_values_eq_of_nonzero
    (hmin : IsLocalMin (fun y => max (f y) (g y)) x)
    (hf : HasFDerivAt f D0 x) (hg : HasFDerivAt g D1 x)
    (hD0 : D0 ≠ 0) (hD1 : D1 ≠ 0) : f x = g x := by
  by_contra hne
  obtain hlt | hgt := lt_or_gt_of_ne hne
  · have hnear : ∀ᶠ y in 𝓝 x, f y < g y := hf.continuousAt.eventually_lt hg.continuousAt hlt
    have heq : (fun y => max (f y) (g y)) =ᶠ[𝓝 x] g := by
      filter_upwards [hnear] with y hy
      exact max_eq_right hy.le
    exact hD1 ((hmin.congr heq).hasFDerivAt_eq_zero hg)
  · have hnear : ∀ᶠ y in 𝓝 x, g y < f y := hg.continuousAt.eventually_lt hf.continuousAt hgt
    have heq : (fun y => max (f y) (g y)) =ᶠ[𝓝 x] f := by
      filter_upwards [hnear] with y hy
      exact max_eq_left hy.le
    exact hD0 ((hmin.congr heq).hasFDerivAt_eq_zero hf)

/-- In every direction in which two active branches have the same derivative,
that common derivative must vanish at a local minimum of their maximum. -/
theorem common_direction_eq_zero
    (hmin : IsLocalMin (fun y => max (f y) (g y)) x)
    (hf : HasFDerivAt f D0 x) (hg : HasFDerivAt g D1 x)
    (hactive : f x = g x) (hd : D0 v = D1 v) : D0 v = 0 := by
  apply hmin.hasLineDerivAt_eq_zero
  change HasDerivAt (fun t : ℝ => max (f (x+t • v)) (g (x+t • v))) (D0 v) 0
  have hfline : HasDerivAt (fun t : ℝ => f (x+t • v)) (D0 v) 0 := hf.hasLineDerivAt v
  have hgline : HasDerivAt (fun t : ℝ => g (x+t • v)) (D0 v) 0 := by
    rw [hd]
    exact hg.hasLineDerivAt v
  exact hasDerivAt_max_of_common hfline hgline (by simpa only [zero_smul,add_zero] using hactive)

end General

/-- Coordinate evaluation for a real continuous linear functional on the
parameter plane. -/
theorem linear_pair_apply (D : (ℝ × ℝ) →L[ℝ] ℝ) (q t : ℝ) :
    D (q,t) = q*D (1,0)+t*D (0,1) := by
  have heq : (q,t) = q • (1,0) + t • (0,1) := by ext <;> simp
  rw [heq]
  simp only [map_add,map_smul,smul_eq_mul]

/-- Both directional derivatives along `(D1_t-D0_t,D0_q-D1_q)` equal the
gradient determinant. Local minimality forces this common value to vanish.
This division-free proof does not require opposite transverse derivatives. -/
theorem determinant_eq_zero_of_active
    {f g : (ℝ × ℝ) → ℝ} {D0 D1 : (ℝ × ℝ) →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hmin : IsLocalMin (fun y => max (f y) (g y)) x)
    (hf : HasFDerivAt f D0 x) (hg : HasFDerivAt g D1 x)
    (hactive : f x = g x) :
    D0 (1,0)*D1 (0,1)-D0 (0,1)*D1 (1,0) = 0 := by
  let v : ℝ × ℝ := (D1 (0,1)-D0 (0,1),D0 (1,0)-D1 (1,0))
  have h0 : D0 v = D0 (1,0)*D1 (0,1)-D0 (0,1)*D1 (1,0) := by
    rw [show v = (D1 (0,1)-D0 (0,1),D0 (1,0)-D1 (1,0)) from rfl,linear_pair_apply]
    ring
  have h1 : D1 v = D0 (1,0)*D1 (0,1)-D0 (0,1)*D1 (1,0) := by
    rw [show v = (D1 (0,1)-D0 (0,1),D0 (1,0)-D1 (1,0)) from rfl,linear_pair_apply]
    ring
  have h := common_direction_eq_zero hmin hf hg hactive (h0.trans h1.symm)
  rw [h0] at h
  exact h

/-- The reusable two-branch first-order minimax theorem. Opposite nonzero
t-derivatives force equal active values, and the gradient determinant is zero.
Only differentiability at the minimizer is needed, so C1 branches qualify. -/
theorem active_and_determinant_zero
    {f g : (ℝ × ℝ) → ℝ} {D0 D1 : (ℝ × ℝ) →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hmin : IsLocalMin (fun y => max (f y) (g y)) x)
    (hf : HasFDerivAt f D0 x) (hg : HasFDerivAt g D1 x)
    (hopposite : D0 (0,1)*D1 (0,1) < 0) :
    f x = g x ∧ D0 (1,0)*D1 (0,1)-D0 (0,1)*D1 (1,0) = 0 := by
  have hD0 : D0 ≠ 0 := by
    intro h
    simp only [h,zero_apply,zero_mul] at hopposite
    exact (lt_irrefl 0) hopposite
  have hD1 : D1 ≠ 0 := by
    intro h
    simp only [h,zero_apply,mul_zero] at hopposite
    exact (lt_irrefl 0) hopposite
  have heq := active_values_eq_of_nonzero hmin hf hg hD0 hD1
  exact ⟨heq,determinant_eq_zero_of_active hmin hf hg heq⟩

theorem hasDerivAt_q_coordinate {f : (ℝ × ℝ) → ℝ}
    {D : (ℝ × ℝ) →L[ℝ] ℝ} {q t : ℝ} (hf : HasFDerivAt f D (q,t)) :
    HasDerivAt (fun Q => f (Q,t)) (D (1,0)) q := by
  exact hf.comp_hasDerivAt q ((hasDerivAt_id q).prodMk (hasDerivAt_const q t))

theorem hasDerivAt_t_coordinate {f : (ℝ × ℝ) → ℝ}
    {D : (ℝ × ℝ) →L[ℝ] ℝ} {q t : ℝ} (hf : HasFDerivAt f D (q,t)) :
    HasDerivAt (fun T => f (q,T)) (D (0,1)) t := by
  exact hf.comp_hasDerivAt t ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))

/-- The same minimax conclusion directly in terms of the actual one-variable
partial derivatives. Pointwise Frechet differentiability is sufficient. -/
theorem active_and_partial_determinant_zero
    {f g : (ℝ × ℝ) → ℝ} {q t : ℝ}
    (hmin : IsLocalMin (fun z => max (f z) (g z)) (q,t))
    (hf : DifferentiableAt ℝ f (q,t)) (hg : DifferentiableAt ℝ g (q,t))
    (hopposite : deriv (fun T => f (q,T)) t*deriv (fun T => g (q,T)) t < 0) :
    f (q,t) = g (q,t) ∧
      deriv (fun Q => f (Q,t)) q*deriv (fun T => g (q,T)) t-
        deriv (fun T => f (q,T)) t*deriv (fun Q => g (Q,t)) q = 0 := by
  have h0q := (hasDerivAt_q_coordinate hf.hasFDerivAt).deriv
  have h0t := (hasDerivAt_t_coordinate hf.hasFDerivAt).deriv
  have h1q := (hasDerivAt_q_coordinate hg.hasFDerivAt).deriv
  have h1t := (hasDerivAt_t_coordinate hg.hasFDerivAt).deriv
  rw [h0t,h1t] at hopposite
  have h := active_and_determinant_zero hmin hf.hasFDerivAt hg.hasFDerivAt hopposite
  simpa only [h0q,h0t,h1q,h1t] using h

/-- A constrained local minimum at an interior point is an ordinary local
minimum, so the first-order conclusions require no extra minimax premise. -/
theorem active_and_partial_determinant_zero_of_localMinOn
    {f g : (ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ)} {q t : ℝ}
    (hmin : IsLocalMinOn (fun z => max (f z) (g z)) S (q,t))
    (hinterior : (q,t) ∈ interior S)
    (hf : DifferentiableAt ℝ f (q,t)) (hg : DifferentiableAt ℝ g (q,t))
    (hopposite : deriv (fun T => f (q,T)) t*deriv (fun T => g (q,T)) t < 0) :
    f (q,t) = g (q,t) ∧
      deriv (fun Q => f (Q,t)) q*deriv (fun T => g (q,T)) t-
        deriv (fun T => f (q,T)) t*deriv (fun Q => g (Q,t)) q = 0 :=
  active_and_partial_determinant_zero
    (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hinterior)) hf hg hopposite

/-- Version for a minimum attained on an arbitrary set, such as the compact
parameter rectangle, after its boundary has been excluded. -/
theorem active_and_partial_determinant_zero_of_isMinOn
    {f g : (ℝ × ℝ) → ℝ} {S : Set (ℝ × ℝ)} {q t : ℝ}
    (hmin : IsMinOn (fun z => max (f z) (g z)) S (q,t))
    (hinterior : (q,t) ∈ interior S)
    (hf : DifferentiableAt ℝ f (q,t)) (hg : DifferentiableAt ℝ g (q,t))
    (hopposite : deriv (fun T => f (q,T)) t*deriv (fun T => g (q,T)) t < 0) :
    f (q,t) = g (q,t) ∧
      deriv (fun Q => f (Q,t)) q*deriv (fun T => g (q,T)) t-
        deriv (fun T => f (q,T)) t*deriv (fun Q => g (Q,t)) q = 0 :=
  active_and_partial_determinant_zero_of_localMinOn hmin.isLocalMinOn hinterior hf hg hopposite

end Erdos513.ThetaMinimaxFirstOrder
