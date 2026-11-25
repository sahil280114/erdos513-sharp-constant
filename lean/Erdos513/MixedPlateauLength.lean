/-
Finite Taylor reversal and the uniform logarithmic length bound required
by the increasing-gap argument, Sections 5--7 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
The strict original cap is preserved through a finite polynomial truncation.
Prepared with AI assistance.
-/
import Erdos513.MixedTaylorTruncation
import Erdos513.IncreasingGapReduction

namespace Erdos513.MixedPlateauLength
open Filter MixedPolynomialReflection MixedTaylorTruncation MixedTransport
open PlateauDeletion
noncomputable section

/-- Reverse three selected knots after retaining every specified coefficient.
Only the two radii at which the plateau theorem needs a cap are approximated. -/
theorem reversed_plateau_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t r s C : ℝ} (ht : 0<t) (htr : t<r) (hrs : r<s)
    (hC : C<originalCap) {N P D : ℕ} (hP : 0<P) (hPD : P<D)
    (hNt : Mt51a.IsMax f t N) (hMt : Mt51a.IsMax f t (N+P))
    (hMr : Mt51a.IsMax f r (N+P)) (hDr : Mt51a.IsMax f r (N+P+D))
    (hDs : Mt51a.IsMax f s (N+P+D))
    (hct : Mt51a.maxModulus f t≤C*Mt51a.maxTerm f t)
    (hcr : Mt51a.maxModulus f r≤C*Mt51a.maxTerm f r) :
    1/2500<(r/s)^D := by
  have hr := ht.trans htr
  have hs := hr.trans hrs
  obtain ⟨m,⟨hmt,hmr⟩,hm⟩ := (eventually_strict_cap hf ht hC hNt hct |>.and
    (eventually_strict_cap hf hr hC hMr hcr) |>.and
    (eventually_gt_atTop (N+P+D))).exists
  let p := taylor f m
  have hp : p.natDegree≤m := natDegree_taylor_le f m
  let q : ℂ → ℂ := fun z => (p.reflect m).eval z
  have htN := isMax_taylor ht.le hNt (by omega : N<m)
  have htM := isMax_taylor ht.le hMt (by omega : N+P<m)
  have hrM := isMax_taylor hr.le hMr (by omega : N+P<m)
  have hrD := isMax_taylor hr.le hDr hm
  have hsD := isMax_taylor hs.le hDs hm
  have hrevN : Polynomial.revAt m (N+P+D)=m-(N+P+D) := Polynomial.revAt_le (by omega)
  have hrevM : Polynomial.revAt m (N+P)=m-(N+P+D)+D := by
    rw [Polynomial.revAt_le (by omega)]
    omega
  have hrevD : Polynomial.revAt m N=m-(N+P+D)+D+P := by
    rw [Polynomial.revAt_le (by omega)]
    omega
  have hqt : Mt51a.IsMax q s⁻¹ (m-(N+P+D)) := by
    simpa only [hrevN] using reflected_isMax p m hp hs (N+P+D) hsD
  have hqr : Mt51a.IsMax q r⁻¹ (m-(N+P+D)) := by
    simpa only [hrevN] using reflected_isMax p m hp hr (N+P+D) hrD
  have hqMr : Mt51a.IsMax q r⁻¹ (m-(N+P+D)+D) := by
    simpa only [hrevM] using reflected_isMax p m hp hr (N+P) hrM
  have hqMs : Mt51a.IsMax q t⁻¹ (m-(N+P+D)+D) := by
    simpa only [hrevM] using reflected_isMax p m hp ht (N+P) htM
  have hqDs : Mt51a.IsMax q t⁻¹ (m-(N+P+D)+D+P) := by
    simpa only [hrevD] using reflected_isMax p m hp ht N htN
  have hqcr := reflected_cap p m hp hr (N+P) hrM hmr.2
  have hqcs := reflected_cap p m hp ht N htN hmt.2
  have h := PlateauActualKnots.plateau_bound (differentiable_eval (p.reflect m))
    (inv_pos.mpr hs) ((inv_lt_inv₀ hs hr).mpr hrs)
    ((inv_lt_inv₀ hr ht).mpr htr) hP hPD hqt hqr hqMr hqMs hqDs hqcr hqcs
  simpa only [inv_div_inv] using h

theorem length_lt_log {r s : ℝ} (hr : 0<r) (hs : 0<s) (D : ℕ)
    (h : (1/2500:ℝ)<(r/s)^D) :
    (D:ℝ)*(Real.log s-Real.log r)<Real.log 2500 := by
  have hh := Real.strictMonoOn_log (by norm_num : (1/2500:ℝ)∈Set.Ioi 0)
    (pow_pos (div_pos hr hs) D) h
  rw [Real.log_pow,Real.log_div hr.ne' hs.ne',
    Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2500:ℝ)≠0),
    Real.log_one] at hh
  nlinarith

/-- A strict increase bounds the plateau immediately following the larger gap. -/
theorem knot_length_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : Knots f) {C : ℝ} (hC : C<originalCap)
    (hcap : ∀ j,Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j))
    (k : ℕ) (hg : a.gap k<a.gap (k+1)) :
    (a.gap (k+1):ℝ)*(Real.log (a.radius (k+2))-Real.log (a.radius (k+1)))<
      Real.log 2500 := by
  have hidx (j : ℕ) : a.index j+a.gap j=a.index (j+1) :=
    Nat.add_sub_of_le (a.index_mono (Nat.lt_succ_self j)).le
  have hidx2 : a.index k+a.gap k+a.gap (k+1)=a.index (k+2) := by
    rw [hidx,hidx]
  have h := reversed_plateau_bound hf (a.radius_pos k)
    (a.radius_mono (Nat.lt_succ_self k))
    (a.radius_mono (by omega : k+1<k+2)) hC (a.gap_pos k) hg
    (a.lower_active k) (by simpa only [hidx] using a.upper_active k)
    (by simpa only [hidx] using a.lower_active (k+1))
    (by simpa only [hidx2] using a.upper_active (k+1))
    (by simpa only [hidx2] using a.lower_active (k+2)) (hcap k) (hcap (k+1))
  exact length_lt_log (a.radius_pos (k+1)) (a.radius_pos (k+2)) _ h

/-- The reciprocal-gap divergence is an analytic consequence of cofinal radii
and the strict cap; it is no longer an extra premise in the increasing case. -/
theorem reciprocal_nonsummable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : Knots f) (hcofinal : Tendsto a.radius atTop atTop) (K : ℕ)
    (hstrict : ∀ k,K≤k → a.gap k<a.gap (k+1))
    {C : ℝ} (hC : C<originalCap)
    (hcap : ∀ j,Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j)) :
    ¬Summable (fun j => 1/(a.gap j:ℝ)) := by
  apply IncreasingGapReduction.reciprocal_nonsummable_of_length_bound a hcofinal (K+1)
    (B := Real.log 2500)
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  exact (knot_length_bound hf a hC hcap k (hstrict k (by omega))).le

end
end Erdos513.MixedPlateauLength
