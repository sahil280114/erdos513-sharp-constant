/- The transported scalar tail estimate in Section 6 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Finite Cauchy-Schwarz and an actual convergent geometric series prove the
infinite estimate. Prepared with AI assistance. -/
import Erdos513.PlateauFourierExpansion

namespace Erdos513.PlateauWeightedTail

open Complex Filter
open scoped Topology BigOperators
noncomputable section

def weightedTerm (b : ℕ → ℂ) (x : ℝ) (n : ℕ) : ℂ := b n*(x:ℂ)^(n+3)

theorem energy_nonneg {b : ℕ → ℂ} {R : ℝ}
    (henergy : ∀ s : Finset ℕ, (∑ n ∈ s, ‖b n‖^2) ≤ R) : 0 ≤ R := by
  simpa using henergy ∅

theorem norm_le_sqrt_energy {b : ℕ → ℂ} {R : ℝ}
    (henergy : ∀ s : Finset ℕ, (∑ n ∈ s, ‖b n‖^2) ≤ R) (n : ℕ) :
    ‖b n‖ ≤ Real.sqrt R := by
  have h : ‖b n‖^2 ≤ R := by simpa using henergy {n}
  simpa using Real.sqrt_le_sqrt h

theorem summable_weightedTerm {b : ℕ → ℂ} {R x : ℝ} (hx0 : 0 ≤ x) (hx1 : x<1)
    (henergy : ∀ s : Finset ℕ, (∑ n ∈ s, ‖b n‖^2) ≤ R) :
    Summable (weightedTerm b x) := by
  have hg : Summable (fun n : ℕ => x^(n+3)) :=
    (summable_nat_add_iff 3).mpr (summable_geometric_of_lt_one hx0 hx1)
  apply (hg.mul_left (Real.sqrt R)).of_norm_bounded
  intro n
  simp only [weightedTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx0]
  exact mul_le_mul_of_nonneg_right (norm_le_sqrt_energy henergy n) (pow_nonneg hx0 _)

theorem hasSum_squared_weights {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x<1) :
    HasSum (fun n : ℕ => (x^(n+3))^2) (x^6/(1-x^2)) := by
  have hx2 : x^2<1 := by nlinarith [sq_nonneg (1-x)]
  have h := (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left (x^6)
  convert h using 1
  · funext n
    rw [pow_add,mul_pow,← pow_mul,← pow_mul]
    ring
  · ring

theorem finite_weighted_norm_sq {b : ℕ → ℂ} {R x : ℝ} (hx0 : 0 ≤ x) (hx1 : x<1)
    (henergy : ∀ s : Finset ℕ, (∑ n ∈ s, ‖b n‖^2) ≤ R) (s : Finset ℕ) :
    ‖∑ n ∈ s, weightedTerm b x n‖^2 ≤ R*(x^6/(1-x^2)) := by
  have hnorm : ‖∑ n ∈ s, weightedTerm b x n‖ ≤ ∑ n ∈ s, ‖b n‖*x^(n+3) := by
    simpa only [weightedTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx0] using
      (norm_sum_le s (weightedTerm b x))
  have hsum0 : 0 ≤ ∑ n ∈ s, ‖b n‖*x^(n+3) :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (norm_nonneg _) (pow_nonneg hx0 _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun n => ‖b n‖) (fun n => x^(n+3))
  have hw := sum_le_hasSum s (fun n _ => sq_nonneg (x^(n+3))) (hasSum_squared_weights hx0 hx1)
  calc
    _ ≤ (∑ n ∈ s, ‖b n‖*x^(n+3))^2 := (sq_le_sq₀ (norm_nonneg _) hsum0).mpr hnorm
    _ ≤ (∑ n ∈ s, ‖b n‖^2)*(∑ n ∈ s, (x^(n+3))^2) := hcs
    _ ≤ R*(x^6/(1-x^2)) :=
      mul_le_mul (henergy s) hw (Finset.sum_nonneg (fun n _ => sq_nonneg _))
        (energy_nonneg henergy)

/-- The squared source tail bound R*p^3/(1-p), with p=x^2. -/
theorem tsum_weighted_norm_sq {b : ℕ → ℂ} {R x : ℝ} (hx0 : 0 ≤ x) (hx1 : x<1)
    (henergy : ∀ s : Finset ℕ, (∑ n ∈ s, ‖b n‖^2) ≤ R) :
    ‖∑' n, weightedTerm b x n‖^2 ≤ R*(x^6/(1-x^2)) := by
  have hs := summable_weightedTerm hx0 hx1 henergy
  have ht := hs.hasSum.tendsto_sum_nat.norm.pow 2
  exact le_of_tendsto ht (Eventually.of_forall (fun n =>
    finite_weighted_norm_sq hx0 hx1 henergy (Finset.range n)))

theorem tsum_weighted_norm_le {b : ℕ → ℂ} {R x : ℝ} (hx0 : 0 ≤ x) (hx1 : x<1)
    (henergy : ∀ s : Finset ℕ, (∑ n ∈ s, ‖b n‖^2) ≤ R) :
    ‖∑' n, weightedTerm b x n‖ ≤ Real.sqrt (R*(x^6/(1-x^2))) := by
  simpa using Real.sqrt_le_sqrt (tsum_weighted_norm_sq hx0 hx1 henergy)

end
end Erdos513.PlateauWeightedTail
