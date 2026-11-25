/-
Convergent product-remainder series and the six variation constants from
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1, Section12.

The products are actual repeated permutation factors. Angular multipliers are
the explicit derivative multipliers of the exponential phases. Identification
with angular derivatives is kept separate from the estimates proved here.
-/
import Erdos513.CyclicProducts
import Erdos513.FiniteAverageSeries
import Erdos513.SpectralTail

namespace Erdos513.VariationSeries

open ProductExpansion ProductAverages CyclicProducts
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def plusWeight (n j : ℕ) (x : ℝ) : ℂ :=
  (((2*(n:ℝ)+1 : ℝ):ℂ)*Complex.I)^j * CurvatureProfiles.phase n x

noncomputable def minusWeight (n j : ℕ) (x : ℝ) : ℂ :=
  (-(((2*(n:ℝ)+1 : ℝ):ℂ)*Complex.I))^j * CurvatureProfiles.phase n (-x)

theorem norm_plusWeight (n j : ℕ) (x : ℝ) : ‖plusWeight n j x‖ = (2*(n:ℝ)+1)^j := by
  simp only [plusWeight,norm_mul,norm_pow,Complex.norm_real,Complex.norm_I,mul_one,
    CurvatureProfiles.norm_phase]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem norm_minusWeight (n j : ℕ) (x : ℝ) : ‖minusWeight n j x‖ = (2*(n:ℝ)+1)^j := by
  simp only [minusWeight,norm_mul,norm_pow,norm_neg,Complex.norm_real,Complex.norm_I,mul_one,
    CurvatureProfiles.norm_phase]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]

noncomputable def pairRemainder (w : ℂ) (v : ι → ℂ) (τp τm : ℕ → ι ≃ ι)
    (r j n : ℕ) (x : ℝ) (k : ι) : ℂ :=
  plusWeight n j x * weightedRemainder w v τp n r k +
  minusWeight n j x * weightedRemainder w v τm n r k

noncomputable def remainderSeries (w : ℂ) (v : ι → ℂ) (τp τm : ℕ → ι ≃ ι)
    (r j : ℕ) (x : ℝ) (k : ι) : ℂ := ∑' n : ℕ, pairRemainder w v τp τm r j (n+1) x k

theorem variationTerm_eq (n j r : ℕ) :
    SpectralTail.variationTerm j r n =
      2*(2*(n:ℝ)+1)^j*weight SpectralTail.radius (Theta.triangular n) r := by
  unfold SpectralTail.variationTerm weight
  ring

theorem summable_variation (j r : ℕ) (hj : j ≤ 2) (hr : r ≤ 3) :
    Summable (fun n : ℕ => SpectralTail.variationTerm j r (n+1)) := by
  apply (summable_nat_add_iff 8).mp
  simpa [Nat.add_assoc] using SpectralTail.summable_variation_tail hj hr

theorem norm_pairRemainder_le {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (r j n : ℕ) (x : ℝ) (k : ι) :
    ‖pairRemainder w v τp τm r j n x k‖ ≤ SpectralTail.variationTerm j r n*e^r := by
  have hp := norm_weightedRemainder_le SpectralTail.radius_pos.le he hw hfull hv τp n r k
  have hm := norm_weightedRemainder_le SpectralTail.radius_pos.le he hw hfull hv τm n r k
  have hJ : 0 ≤ (2*(n:ℝ)+1)^j := by positivity
  calc
    _ ≤ ‖plusWeight n j x*weightedRemainder w v τp n r k‖+
        ‖minusWeight n j x*weightedRemainder w v τm n r k‖ := norm_add_le _ _
    _ = (2*(n:ℝ)+1)^j*‖weightedRemainder w v τp n r k‖+
        (2*(n:ℝ)+1)^j*‖weightedRemainder w v τm n r k‖ := by
      rw [norm_mul,norm_mul,norm_plusWeight,norm_minusWeight]
    _ ≤ (2*(n:ℝ)+1)^j*(weight SpectralTail.radius (Theta.triangular n) r*e^r)+
        (2*(n:ℝ)+1)^j*(weight SpectralTail.radius (Theta.triangular n) r*e^r) :=
      add_le_add (mul_le_mul_of_nonneg_left hp hJ) (mul_le_mul_of_nonneg_left hm hJ)
    _ = _ := by rw [variationTerm_eq]; ring

theorem rms_pairRemainder_le {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (r j n : ℕ) (x : ℝ) :
    rms (pairRemainder w v τp τm (r+1) j n x) ≤
      SpectralTail.variationTerm j (r+1) n*e^r*rms v := by
  have hp := rms_weightedRemainder_le SpectralTail.radius_pos.le he hw hfull hv τp n r
  have hm := rms_weightedRemainder_le SpectralTail.radius_pos.le he hw hfull hv τm n r
  have hJ : 0 ≤ (2*(n:ℝ)+1)^j := by positivity
  calc
    _ ≤ rms (fun k => plusWeight n j x*weightedRemainder w v τp n (r+1) k)+
        rms (fun k => minusWeight n j x*weightedRemainder w v τm n (r+1) k) := rms_add_le _ _
    _ ≤ ‖plusWeight n j x‖*rms (weightedRemainder w v τp n (r+1))+
        ‖minusWeight n j x‖*rms (weightedRemainder w v τm n (r+1)) :=
      add_le_add (rms_const_mul_le _ _) (rms_const_mul_le _ _)
    _ ≤ (2*(n:ℝ)+1)^j*(weight SpectralTail.radius (Theta.triangular n) (r+1)*e^r*rms v)+
        (2*(n:ℝ)+1)^j*(weight SpectralTail.radius (Theta.triangular n) (r+1)*e^r*rms v) := by
      rw [norm_plusWeight,norm_minusWeight]
      exact add_le_add (mul_le_mul_of_nonneg_left hp hJ) (mul_le_mul_of_nonneg_left hm hJ)
    _ = _ := by rw [variationTerm_eq]; ring

theorem meanNorm_pairRemainder_le {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (r j n : ℕ) (x : ℝ) :
    meanNorm (pairRemainder w v τp τm (r+2) j n x) ≤
      SpectralTail.variationTerm j (r+2) n*e^r*(rms v)^2 := by
  have hp := meanNorm_weightedRemainder_le SpectralTail.radius_pos.le he hw hfull hv τp n r
  have hm := meanNorm_weightedRemainder_le SpectralTail.radius_pos.le he hw hfull hv τm n r
  have hJ : 0 ≤ (2*(n:ℝ)+1)^j := by positivity
  calc
    _ ≤ meanNorm (fun k => plusWeight n j x*weightedRemainder w v τp n (r+2) k)+
        meanNorm (fun k => minusWeight n j x*weightedRemainder w v τm n (r+2) k) := meanNorm_add_le _ _
    _ ≤ ‖plusWeight n j x‖*meanNorm (weightedRemainder w v τp n (r+2))+
        ‖minusWeight n j x‖*meanNorm (weightedRemainder w v τm n (r+2)) :=
      add_le_add (meanNorm_const_mul_le _ _) (meanNorm_const_mul_le _ _)
    _ ≤ (2*(n:ℝ)+1)^j*(weight SpectralTail.radius (Theta.triangular n) (r+2)*e^r*(rms v)^2)+
        (2*(n:ℝ)+1)^j*(weight SpectralTail.radius (Theta.triangular n) (r+2)*e^r*(rms v)^2) := by
      rw [norm_plusWeight,norm_minusWeight]
      exact add_le_add (mul_le_mul_of_nonneg_left hp hJ) (mul_le_mul_of_nonneg_left hm hJ)
    _ = _ := by rw [variationTerm_eq]; ring

theorem summable_pairRemainder {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (r j : ℕ) (hr : r ≤ 3) (hj : j ≤ 2) (x : ℝ) (k : ι) :
    Summable (fun n : ℕ => pairRemainder w v τp τm r j (n+1) x k) :=
  ((summable_variation j r hj hr).mul_right (e^r)).of_norm_bounded
    (fun n => norm_pairRemainder_le he hw hfull hv τp τm r j (n+1) x k)

theorem rms_remainderSeries_le {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (r j : ℕ) (hr : r+1 ≤ 3) (hj : j ≤ 2) (x : ℝ) :
    rms (remainderSeries w v τp τm (r+1) j x) ≤
      (∑' n : ℕ, SpectralTail.variationTerm j (r+1) (n+1))*e^r*rms v := by
  have h := rms_tsum_le_of_bound
    (summable_pairRemainder he hw hfull hv τp τm (r+1) j hr hj x)
    (((summable_variation j (r+1) hj hr).mul_right (e^r)).mul_right (rms v))
    (fun n => rms_pairRemainder_le he hw hfull hv τp τm r j (n+1) x)
  change rms (fun k => ∑' n : ℕ, pairRemainder w v τp τm (r+1) j (n+1) x k) ≤ _
  simpa only [tsum_mul_right] using h

theorem meanNorm_remainderSeries_le {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (r j : ℕ) (hr : r+2 ≤ 3) (hj : j ≤ 2) (x : ℝ) :
    meanNorm (remainderSeries w v τp τm (r+2) j x) ≤
      (∑' n : ℕ, SpectralTail.variationTerm j (r+2) (n+1))*e^r*(rms v)^2 := by
  have h := meanNorm_tsum_le_of_bound
    (summable_pairRemainder he hw hfull hv τp τm (r+2) j hr hj x)
    (((summable_variation j (r+2) hj hr).mul_right (e^r)).mul_right ((rms v)^2))
    (fun n => meanNorm_pairRemainder_le he hw hfull hv τp τm r j (n+1) x)
  change meanNorm (fun k => ∑' n : ℕ, pairRemainder w v τp τm (r+2) j (n+1) x k) ≤ _
  simpa only [tsum_mul_right] using h

theorem norm_remainderSeries_le {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (r j : ℕ) (hr : r ≤ 3) (hj : j ≤ 2) (x : ℝ) (k : ι) :
    ‖remainderSeries w v τp τm r j x k‖ ≤
      (∑' n : ℕ, SpectralTail.variationTerm j r (n+1))*e^r := by
  have hs := (summable_variation j r hj hr).mul_right (e^r)
  have h := tsum_of_norm_bounded hs.hasSum
    (fun n => norm_pairRemainder_le he hw hfull hv τp τm r j (n+1) x k)
  simpa only [remainderSeries,tsum_mul_right] using h

theorem six_sum_bounds :
    (∑' n : ℕ, SpectralTail.variationTerm 0 1 (n+1)) ≤ 13/5 ∧
    (∑' n : ℕ, SpectralTail.variationTerm 1 1 (n+1)) ≤ 91/10 ∧
    (∑' n : ℕ, SpectralTail.variationTerm 2 1 (n+1)) ≤ 34 ∧
    (∑' n : ℕ, SpectralTail.variationTerm 0 2 (n+1)) ≤ 211/100 ∧
    (∑' n : ℕ, SpectralTail.variationTerm 1 2 (n+1)) ≤ 111/10 ∧
    (∑' n : ℕ, SpectralTail.variationTerm 0 3 (n+1)) ≤ 161/50 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := SpectralTail.six_infinite_variation_budgets
  constructor
  · simpa [SpectralTail.variationTerm,SpectralTail.firstVariationTerm] using h0.le
  constructor
  · simpa [SpectralTail.variationTerm,SpectralTail.firstVariationTerm] using h1.le
  constructor
  · simpa [SpectralTail.variationTerm,SpectralTail.firstVariationTerm] using h2.le
  constructor
  · exact h3.le
  constructor
  · exact h4.le
  · simpa [SpectralTail.variationTerm,SpectralTail.thirdVariationTerm] using h5.le

/-- The three pointwise deviation estimates, now for the complete infinite
product-remainder series with the explicit angular multipliers. -/
theorem three_pointwise_budgets {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (x : ℝ) (k : ι) :
    ‖remainderSeries w v τp τm 1 0 x k‖ ≤ e*(13/5) ∧
    ‖remainderSeries w v τp τm 1 1 x k‖ ≤ e*(91/10) ∧
    ‖remainderSeries w v τp τm 1 2 x k‖ ≤ e*34 := by
  obtain ⟨h0,h1,h2,_,_,_⟩ := six_sum_bounds
  have helper (j : ℕ) (hj : j ≤ 2) (C : ℝ)
      (hc : (∑' n : ℕ, SpectralTail.variationTerm j 1 (n+1)) ≤ C) :
      ‖remainderSeries w v τp τm 1 j x k‖ ≤ e*C := by
    have h := norm_remainderSeries_le he hw hfull hv τp τm 1 j (by omega) hj x k
    simp only [pow_one] at h
    calc
      _ ≤ (∑' n : ℕ, SpectralTail.variationTerm j 1 (n+1))*e := h
      _ ≤ C*e := mul_le_mul_of_nonneg_right hc he
      _ = _ := mul_comm _ _
  exact ⟨helper 0 (by omega) _ h0,helper 1 (by omega) _ h1,helper 2 (by omega) _ h2⟩

/-- The `e*B₂*Δ`, `e*Bₓ*Δ`, and `e*B₃*Δ²` bounds are consequences of the
actual products and their convergent series, with no remainder estimates as
premises. The derivative identification is supplied in VariationDerivatives. -/
theorem three_average_budgets {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (x : ℝ) :
    rms (remainderSeries w v τp τm 2 0 x) ≤ e*(211/100)*rms v ∧
    rms (remainderSeries w v τp τm 2 1 x) ≤ e*(111/10)*rms v ∧
    meanNorm (remainderSeries w v τp τm 3 0 x) ≤ e*(161/50)*(rms v)^2 := by
  obtain ⟨_,_,_,h2,hx,h3⟩ := six_sum_bounds
  have hΔ := rms_nonneg v
  constructor
  · have h := rms_remainderSeries_le he hw hfull hv τp τm 1 0 (by omega) (by omega) x
    simp only [Nat.reduceAdd,pow_one] at h
    calc
      _ ≤ (∑' n : ℕ, SpectralTail.variationTerm 0 2 (n+1))*e*rms v := h
      _ ≤ (211/100)*e*rms v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 he) hΔ
      _ = _ := by ring
  constructor
  · have h := rms_remainderSeries_le he hw hfull hv τp τm 1 1 (by omega) (by omega) x
    simp only [Nat.reduceAdd,pow_one] at h
    calc
      _ ≤ (∑' n : ℕ, SpectralTail.variationTerm 1 2 (n+1))*e*rms v := h
      _ ≤ (111/10)*e*rms v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx he) hΔ
      _ = _ := by ring
  · have h := meanNorm_remainderSeries_le he hw hfull hv τp τm 1 0 (by omega) (by omega) x
    simp only [Nat.reduceAdd,pow_one] at h
    calc
      _ ≤ (∑' n : ℕ, SpectralTail.variationTerm 0 3 (n+1))*e*(rms v)^2 := h
      _ ≤ (161/50)*e*(rms v)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 he) (sq_nonneg _)
      _ = _ := by ring

theorem first_average_budgets {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (x : ℝ) :
    rms (remainderSeries w v τp τm 1 0 x) ≤ (13/5)*rms v ∧
    rms (remainderSeries w v τp τm 1 1 x) ≤ (91/10)*rms v := by
  obtain ⟨h0,h1,_,_,_,_⟩ := six_sum_bounds
  have helper (j : ℕ) (hj : j ≤ 2) (C : ℝ)
      (hc : (∑' n : ℕ, SpectralTail.variationTerm j 1 (n+1)) ≤ C) :
      rms (remainderSeries w v τp τm 1 j x) ≤ C*rms v := by
    have h := rms_remainderSeries_le he hw hfull hv τp τm 0 j (by omega) hj x
    simp only [Nat.reduceAdd,pow_zero,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (rms_nonneg v))
  exact ⟨helper 0 (by omega) _ h0,helper 1 (by omega) _ h1⟩

end Erdos513.VariationSeries
