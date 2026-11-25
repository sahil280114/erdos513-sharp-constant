/-
Finite Fourier dual caps, positivity of their Fejer tests, and preservation
under coefficientwise limits. This is the norm-preserving limiting argument
used for bilateral profiles in Section11 of Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.FejerConvergence

namespace Erdos513.Fejer

open Filter
open scoped Topology

noncomputable section

def test {N : ℕ} (k : Fin N → ℤ) (τ : Fin N → ℂ) (θ : ℝ) : ℂ :=
  ∑ j, τ j*character (-(k j)) θ

def DualCap (a : ℤ → ℂ) (C : ℝ) : Prop :=
  ∀ (N : ℕ) (k : Fin N → ℤ) (τ : Fin N → ℂ),
    ‖∑ j, a (k j)*τ j‖ ≤ C*Mt51a.l1 (test k τ)

theorem DualCap.fintype {a : ℤ → ℂ} {C : ℝ} (h : DualCap a C)
    {ι : Type*} [Fintype ι] (k : ι → ℤ) (τ : ι → ℂ) :
    ‖∑ j, a (k j)*τ j‖ ≤ C*Mt51a.l1 (fun θ => ∑ j, τ j*character (-(k j)) θ) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have hh := h (Fintype.card ι) (fun j => k (e j)) (fun j => τ (e j))
  have hl := e.sum_comp (fun j => a (k j)*τ j)
  have hr : test (fun j => k (e j)) (fun j => τ (e j))=
      fun θ => ∑ j, τ j*character (-(k j)) θ := by
    funext θ
    exact e.sum_comp (fun j => τ j*character (-(k j)) θ)
  rw [hl,hr] at hh
  exact hh

theorem character_sub_argument (k : ℤ) (x θ : ℝ) :
    character k (x-θ)=character k x*character (-k) θ := by
  unfold character
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem kernel_neg (N : ℕ) (x : ℝ) : kernel N (-x)=kernel N x := by
  have he (i j : ℕ) : character ((i:ℤ)-j) (-x)=character ((j:ℤ)-i) x := by
    unfold character
    congr 1
    push_cast
    ring
  simp only [kernel,he]
  rw [Finset.sum_comm]

theorem kernel_sub_rev (N : ℕ) (x θ : ℝ) : kernel N (x-θ)=kernel N (θ-x) := by
  rw [show x-θ=-(θ-x) by ring,kernel_neg]

theorem sum_fin_pair_eq (N : ℕ) (g : ℕ → ℕ → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, g i j)=
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, g i j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin N, g i j) N]
  simp_rw [Fin.sum_univ_eq_sum_range]

theorem mean_eq_fintype (a : ℤ → ℂ) (N : ℕ) (x : ℝ) :
    mean a N x=∑ j : Fin N × Fin N,
      a ((j.1:ℤ)-(j.2:ℤ))*((N:ℂ)⁻¹*character ((j.1:ℤ)-(j.2:ℤ)) x) := by
  rw [Fintype.sum_prod_type]
  rw [sum_fin_pair_eq N (fun i j => a ((i:ℤ)-j)*
    ((N:ℂ)⁻¹*character ((i:ℤ)-j) x))]
  simp only [mean,doubleSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem kernel_eq_test (N : ℕ) (x θ : ℝ) :
    (∑ j : Fin N × Fin N, ((N:ℂ)⁻¹*character ((j.1:ℤ)-(j.2:ℤ)) x)*
      character (-((j.1:ℤ)-(j.2:ℤ))) θ)=kernel N (x-θ) := by
  rw [Fintype.sum_prod_type]
  rw [sum_fin_pair_eq N (fun i j => ((N:ℂ)⁻¹*character ((i:ℤ)-j) x)*
    character (-((i:ℤ)-j)) θ)]
  simp only [kernel,character_sub_argument,Finset.mul_sum,mul_assoc]

/-- Every Fejer mean obeys the same actual Fourier dual cap. -/
theorem norm_mean_le {a : ℤ → ℂ} {C : ℝ} (h : DualCap a C)
    (N : ℕ) (hN : N≠0) (x : ℝ) : ‖mean a N x‖ ≤ C := by
  have hh := h.fintype (fun j : Fin N × Fin N => (j.1:ℤ)-(j.2:ℤ))
    (fun j => (N:ℂ)⁻¹*character ((j.1:ℤ)-(j.2:ℤ)) x)
  rw [← mean_eq_fintype] at hh
  simp only [kernel_eq_test] at hh
  rw [show (fun θ => kernel N (x-θ))=(fun θ => kernel N (θ-x)) from
    funext (kernel_sub_rev N x)] at hh
  rwa [l1_kernel_shift N hN x,mul_one] at hh

/-- The cap survives an actual coefficientwise limit, without any claim
of uniform convergence for the approximating circle functions. -/
theorem dualCap_of_tendsto {a : ℕ → ℤ → ℂ} {b : ℤ → ℂ} {C : ℝ}
    (ha : ∀ m, DualCap (a m) C)
    (hab : ∀ k, Tendsto (fun m => a m k) atTop (𝓝 (b k))) : DualCap b C := by
  intro N k τ
  apply le_of_tendsto
    ((tendsto_finset_sum Finset.univ (fun j _ => (hab (k j)).mul_const (τ j))).norm)
  exact Filter.Eventually.of_forall (fun m => ha m N k τ)

/-- Positive Fourier tests bound the value of the genuinely convergent
bilateral series by the original cap. -/
theorem norm_sum_le_of_dualCap {a : ℤ → ℂ} {C : ℝ} (hcap : DualCap a C)
    {x : ℝ} {L : ℂ}
    (hs : HasSum (fun j : ℕ => a ((j:ℤ)+1)*character ((j:ℤ)+1) x+
      a (-(j:ℤ)-1)*character (-(j:ℤ)-1) x) L) : ‖a 0+L‖ ≤ C := by
  apply le_of_tendsto (tendsto_mean_of_hasSum hs).norm
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  exact norm_mean_le hcap N (Nat.ne_of_gt hN) x

end
end Erdos513.Fejer
