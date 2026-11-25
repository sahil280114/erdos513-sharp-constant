/-
Actual cyclic curvature profiles, their explicit first and second product
variations, and the infinite error estimates in Section12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.

The proofs cover every positive period, including repeated shifts in windows
larger than that period. This file does not claim the spectral quadratic-form
lower bound or the final sharp maximum-term theorem.
-/
import Erdos513.VariationDerivatives
import Erdos513.ProductCoefficients
import Mathlib.Data.ZMod.Basic

namespace Erdos513.CurvatureVariations

open ProductExpansion ProductAverages CyclicProducts VariationSeries
open scoped BigOperators

section General
variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def linearTerm (w : ℂ) (v : ι → ℂ) (τp τm : ℕ → ι ≃ ι)
    (n : ℕ) (x : ℝ) (k : ι) : ℂ :=
  plusWeight n 0 x*weightedLinear w v τp n k + minusWeight n 0 x*weightedLinear w v τm n k

noncomputable def quadraticTerm (w : ℂ) (v : ι → ℂ) (τp τm : ℕ → ι ≃ ι)
    (n : ℕ) (x : ℝ) (k : ι) : ℂ :=
  plusWeight n 0 x*weightedQuadratic w v τp n k + minusWeight n 0 x*weightedQuadratic w v τm n k

noncomputable def linearSeries (w : ℂ) (v : ι → ℂ) (τp τm : ℕ → ι ≃ ι)
    (x : ℝ) (k : ι) : ℂ := ∑' n : ℕ, linearTerm w v τp τm (n+1) x k

noncomputable def quadraticSeries (w : ℂ) (v : ι → ℂ) (τp τm : ℕ → ι ≃ ι)
    (x : ℝ) (k : ι) : ℂ := ∑' n : ℕ, quadraticTerm w v τp τm (n+1) x k

theorem pairRemainder_one_sub_two (w : ℂ) (v : ι → ℂ) (τp τm : ℕ → ι ≃ ι)
    (n : ℕ) (x : ℝ) (k : ι) :
    pairRemainder w v τp τm 1 0 n x k - pairRemainder w v τp τm 2 0 n x k =
      linearTerm w v τp τm n x k := by
  unfold pairRemainder linearTerm
  rw [weightedRemainder_one,weightedRemainder_one,weightedRemainder_two,weightedRemainder_two]
  ring

theorem pairRemainder_two_sub_three (w : ℂ) (v : ι → ℂ) (τp τm : ℕ → ι ≃ ι)
    (n : ℕ) (x : ℝ) (k : ι) :
    pairRemainder w v τp τm 2 0 n x k - pairRemainder w v τp τm 3 0 n x k =
      quadraticTerm w v τp τm n x k := by
  unfold pairRemainder quadraticTerm
  rw [weightedRemainder_two,weightedRemainder_two,weightedRemainder_three,weightedRemainder_three]
  ring

theorem summable_linearTerm {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (x : ℝ) (k : ι) :
    Summable (fun n : ℕ => linearTerm w v τp τm (n+1) x k) :=
  ((summable_pairRemainder he hw hfull hv τp τm 1 0 (by omega) (by omega) x k).sub
    (summable_pairRemainder he hw hfull hv τp τm 2 0 (by omega) (by omega) x k)).congr
      (fun n => pairRemainder_one_sub_two w v τp τm (n+1) x k)

theorem summable_quadraticTerm {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (x : ℝ) (k : ι) :
    Summable (fun n : ℕ => quadraticTerm w v τp τm (n+1) x k) :=
  ((summable_pairRemainder he hw hfull hv τp τm 2 0 (by omega) (by omega) x k).sub
    (summable_pairRemainder he hw hfull hv τp τm 3 0 (by omega) (by omega) x k)).congr
      (fun n => pairRemainder_two_sub_three w v τp τm (n+1) x k)

theorem linearSeries_eq {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (x : ℝ) (k : ι) :
    linearSeries w v τp τm x k = remainderSeries w v τp τm 1 0 x k -
      remainderSeries w v τp τm 2 0 x k := by
  calc
    _ = ∑' n : ℕ, (pairRemainder w v τp τm 1 0 (n+1) x k -
        pairRemainder w v τp τm 2 0 (n+1) x k) :=
      tsum_congr (fun n => (pairRemainder_one_sub_two w v τp τm (n+1) x k).symm)
    _ = _ := (summable_pairRemainder he hw hfull hv τp τm 1 0 (by omega) (by omega) x k).tsum_sub
      (summable_pairRemainder he hw hfull hv τp τm 2 0 (by omega) (by omega) x k)

theorem quadraticSeries_eq {w : ℂ} {v : ι → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (τp τm : ℕ → ι ≃ ι) (x : ℝ) (k : ι) :
    quadraticSeries w v τp τm x k = remainderSeries w v τp τm 2 0 x k -
      remainderSeries w v τp τm 3 0 x k := by
  calc
    _ = ∑' n : ℕ, (pairRemainder w v τp τm 2 0 (n+1) x k -
        pairRemainder w v τp τm 3 0 (n+1) x k) :=
      tsum_congr (fun n => (pairRemainder_two_sub_three w v τp τm (n+1) x k).symm)
    _ = _ := (summable_pairRemainder he hw hfull hv τp τm 2 0 (by omega) (by omega) x k).tsum_sub
      (summable_pairRemainder he hw hfull hv τp τm 3 0 (by omega) (by omega) x k)

end General

section Cyclic
variable {L : ℕ} [NeZero L]

def forward (r : ℕ) : ZMod L ≃ ZMod L := Equiv.addRight (r : ZMod L)
def backward (r : ℕ) : ZMod L ≃ ZMod L := Equiv.addRight (-1-(r : ZMod L))
def lift (a : ZMod L → ℂ) : ℤ → ℂ := fun k => a (k : ZMod L)

noncomputable def cyclicProfile (a : ZMod L → ℂ) (x : ℝ) (k : ZMod L) : ℂ :=
  CurvatureProfiles.profile (lift a) (k.val : ℤ) x

theorem positiveProduct_lift (a : ZMod L → ℂ) (k : ℤ) (n : ℕ) :
    CurvatureProfiles.positiveProduct (lift a) k n = weightedProduct a forward n (k : ZMod L) := by
  unfold CurvatureProfiles.positiveProduct weightedProduct
  apply Finset.prod_congr rfl
  intro r _
  simp [lift,forward,Equiv.coe_addRight]

theorem negativeProduct_lift (a : ZMod L → ℂ) (k : ℤ) (n : ℕ) :
    CurvatureProfiles.negativeProduct (lift a) k n = weightedProduct a backward n (k : ZMod L) := by
  unfold CurvatureProfiles.negativeProduct weightedProduct
  apply Finset.prod_congr rfl
  intro r _
  simp [lift,backward,Equiv.coe_addRight,sub_eq_add_neg,add_assoc]

theorem pair_one_profile_difference (w : ℂ) (v : ZMod L → ℂ) (n : ℕ) (x : ℝ) (k : ℤ) :
    pairRemainder w v forward backward 1 0 n x (k : ZMod L) =
      CurvatureProfiles.profileTerm (lift (fun i => w+v i)) k x n -
      CurvatureProfiles.profileTerm (fun _ => w) k x n := by
  unfold pairRemainder
  rw [weightedRemainder_one,weightedRemainder_one]
  simp only [plusWeight,minusWeight,pow_zero,one_mul,CurvatureProfiles.profileTerm,
    positiveProduct_lift,negativeProduct_lift,CurvatureProfiles.positiveProduct_const,
    CurvatureProfiles.negativeProduct_const]
  ring

theorem first_series_eq_profile_difference {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    remainderSeries w v forward backward 1 0 x k =
      cyclicProfile (fun i => w+v i) x k - cyclicProfile (fun _ => w) x k := by
  have hs := CurvatureProfiles.summable_profileTerms SpectralTail.radius_pos.le
    SpectralTail.radius_lt_one (fun j => hfull (j : ZMod L)) (k.val : ℤ) x
  have ht := CurvatureProfiles.summable_profileTerms SpectralTail.radius_pos.le
    SpectralTail.radius_lt_one (fun _ : ℤ => hw) (k.val : ℤ) x
  have hz : CurvatureProfiles.profileTerm (lift (fun i => w+v i)) (k.val : ℤ) x 0 -
      CurvatureProfiles.profileTerm (fun _ => w) (k.val : ℤ) x 0 = 0 := by
    simp [CurvatureProfiles.profileTerm,CurvatureProfiles.positiveProduct,CurvatureProfiles.negativeProduct]
  change CurvatureProfiles.profileTerm (fun j : ℤ => w+v (j : ZMod L)) (k.val : ℤ) x 0 -
    CurvatureProfiles.profileTerm (fun _ => w) (k.val : ℤ) x 0 = 0 at hz
  have hsplit := (hs.sub ht).tsum_eq_zero_add
  rw [hz,zero_add] at hsplit
  calc
    _ = ∑' n : ℕ, (CurvatureProfiles.profileTerm (lift (fun i => w+v i)) (k.val : ℤ) x (n+1) -
        CurvatureProfiles.profileTerm (fun _ => w) (k.val : ℤ) x (n+1)) := by
      apply tsum_congr
      intro n
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
        pair_one_profile_difference w v (n+1) x (k.val : ℤ)
    _ = ∑' n : ℕ, (CurvatureProfiles.profileTerm (lift (fun i => w+v i)) (k.val : ℤ) x n -
        CurvatureProfiles.profileTerm (fun _ => w) (k.val : ℤ) x n) := hsplit.symm
    _ = _ := hs.tsum_sub ht

/-- The actual error after subtracting the first product variation. -/
noncomputable def error (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) : ℂ :=
  cyclicProfile (fun i => w+v i) x k - cyclicProfile (fun _ => w) x k -
    linearSeries w v forward backward x k

theorem error_eq_second_series {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    error w v x k = remainderSeries w v forward backward 2 0 x k := by
  rw [error,← first_series_eq_profile_difference he hw hfull hv x k,
    linearSeries_eq he hw hfull hv forward backward x k]
  ring

theorem actual_average_remainder_budgets {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) :
    rms (error w v x) ≤ e*(211/100)*rms v ∧
    rms (fun k => deriv (fun y => error w v y k) x) ≤ e*(111/10)*rms v ∧
    meanNorm (fun k => error w v x k - quadraticSeries w v forward backward x k) ≤
      e*(161/50)*(rms v)^2 := by
  have heq : error w v = fun x => remainderSeries w v forward backward 2 0 x := by
    funext y k
    exact error_eq_second_series he hw hfull hv y k
  rw [heq]
  refine ⟨(three_average_budgets he hw hfull hv forward backward x).1,
    rms_deriv_second_remainder_le he hw hfull hv forward backward x,?_⟩
  have hthird : (fun k => remainderSeries w v forward backward 2 0 x k -
      quadraticSeries w v forward backward x k) = remainderSeries w v forward backward 3 0 x := by
    funext k
    rw [quadraticSeries_eq he hw hfull hv forward backward x k]
    ring
  rw [hthird]
  exact (three_average_budgets he hw hfull hv forward backward x).2.2

/-- The full profile change from constant curvature. -/
noncomputable def deviation (w : ℂ) (v : ZMod L → ℂ) (x : ℝ) (k : ZMod L) : ℂ :=
  cyclicProfile (fun i => w+v i) x k - cyclicProfile (fun _ => w) x k

theorem deviation_eq_first_series {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e) :
    deviation w v = fun x => remainderSeries w v forward backward 1 0 x := by
  funext x k
  exact (first_series_eq_profile_difference he hw hfull hv x k).symm

/-- All three pointwise variation constants apply to actual derivatives of the
actual infinite cyclic profile difference. -/
theorem actual_pointwise_variation_budgets {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) (k : ZMod L) :
    ‖deviation w v x k‖ ≤ e*(13/5) ∧
    ‖deriv (fun y => deviation w v y k) x‖ ≤ e*(91/10) ∧
    ‖deriv (fun y => deriv (fun z => deviation w v z k) y) x‖ ≤ e*34 := by
  have heq := deviation_eq_first_series he hw hfull hv
  have hd : (fun y => deriv (fun z => deviation w v z k) y) =
      fun y => remainderSeries w v forward backward 1 1 y k := by
    funext y
    rw [heq]
    exact deriv_remainderSeries he hw hfull hv forward backward 1 0 (by omega) (by omega) y k
  have hd2 := deriv_remainderSeries he hw hfull hv forward backward 1 1 (by omega) (by omega) x k
  have h := three_pointwise_budgets he hw hfull hv forward backward x k
  constructor
  · simpa only [heq] using h.1
  constructor
  · change ‖(fun y => deriv (fun z => deviation w v z k) y) x‖ ≤ _
    rw [hd]
    exact h.2.1
  · rw [hd,hd2]
    exact h.2.2

theorem actual_first_average_budgets {w : ℂ} {v : ZMod L → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ i, ‖w+v i‖ ≤ SpectralTail.radius) (hv : ∀ i, ‖v i‖ ≤ e)
    (x : ℝ) :
    rms (deviation w v x) ≤ (13/5)*rms v ∧
    rms (fun k => deriv (fun y => deviation w v y k) x) ≤ (91/10)*rms v := by
  have heq := deviation_eq_first_series he hw hfull hv
  rw [heq]
  have hd : (fun k => deriv (fun y => remainderSeries w v forward backward 1 0 y k) x) =
      remainderSeries w v forward backward 1 1 x := by
    funext k
    exact deriv_remainderSeries he hw hfull hv forward backward 1 0 (by omega) (by omega) x k
  rw [hd]
  exact first_average_budgets he hw hfull hv forward backward x

end Cyclic
end Erdos513.CurvatureVariations
