/- The finite negative-frequency deletion and its geometric cost in Section 6
of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.PlateauBoundaryOperations

namespace Erdos513.PlateauDeletion

open Complex PlateauFourier PlateauBoundaryOperations
open scoped Real BigOperators
noncomputable section

theorem periodic_deletion (F : ℝ → ℂ) (s : Finset ℤ) :
    Function.Periodic (deletion F s) (2*π) := by
  intro θ
  simp only [deletion,Fejer.periodic_character _ θ]

theorem periodic_remove {F : ℝ → ℂ} (hp : Function.Periodic F (2*π)) (s : Finset ℤ) :
    Function.Periodic (remove F s) (2*π) := by
  intro θ
  simp only [remove,hp θ,periodic_deletion F s θ]

theorem coeff_remove_below {F : ℝ → ℂ} (hF : Continuous F) (L K k : ℤ)
    (hzero : ∀ j, j<L → coeff F j=0) (hk : k<K) :
    coeff (remove F (Finset.Icc L (K-1))) k=0 := by
  rw [coeff_remove hF]
  by_cases hL : L ≤ k
  · simp [Finset.mem_Icc,hL,show k ≤ K-1 by omega]
  · simp [Finset.mem_Icc,hL,hzero k (by omega)]

theorem coeff_remove_above {F : ℝ → ℂ} (hF : Continuous F) (L K k : ℤ) (hk : K ≤ k) :
    coeff (remove F (Finset.Icc L (K-1))) k=coeff F k := by
  rw [coeff_remove hF]
  simp [Finset.mem_Icc,show ¬ k ≤ K-1 by omega]

theorem hasSum_positive_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q<1) :
    HasSum (fun n : ℕ => q^(n+1)) (q/(1-q)) := by
  simpa [pow_succ,mul_comm,div_eq_mul_inv] using
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left q

/-- A finite deleted set below any cutoff is dominated by one complete
positive geometric tail. The actual Fourier coefficients occur on the left. -/
theorem norm_deletion_geometric {F : ℝ → ℂ} (s : Finset ℤ) (K : ℤ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q<1) (hs : ∀ k ∈ s, k<K)
    (hbound : ∀ k ∈ s, ‖coeff F k‖ ≤ q^((K-k).toNat)) (θ : ℝ) :
    ‖deletion F s θ‖ ≤ q/(1-q) := by
  let f (k : ℤ) : ℕ := (K-k-1).toNat
  have hi : Set.InjOn f (↑s:Set ℤ) := by
    intro a ha b hb hab
    have hka := hs a ha
    have hkb := hs b hb
    dsimp [f] at hab
    omega
  calc
    _ ≤ ∑ k ∈ s, ‖coeff F k‖ := norm_deletion_le F s θ
    _ ≤ ∑ k ∈ s, q^((K-k).toNat) := Finset.sum_le_sum hbound
    _ = ∑ n ∈ s.image f, q^(n+1) := by
      rw [Finset.sum_image hi]
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      have h := hs k hk
      dsimp [f]
      omega
    _ ≤ q/(1-q) := sum_le_hasSum _ (fun n _ => pow_nonneg hq0 _) (hasSum_positive_geometric hq0 hq1)

theorem vector_sub_cap {a b e f : ℂ} {C α β : ℝ} (hC : 0 ≤ C)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hcap : ‖a‖^2+‖b‖^2 ≤ C^2)
    (he : ‖e‖ ≤ α) (hf : ‖f‖ ≤ β) :
    ‖a-e‖^2+‖b-f‖^2 ≤ (C+α+β)^2 := by
  have ha : ‖a‖ ≤ C := (sq_le_sq₀ (norm_nonneg _) hC).mp (by nlinarith [sq_nonneg ‖b‖])
  have hb : ‖b‖ ≤ C := (sq_le_sq₀ (norm_nonneg _) hC).mp (by nlinarith [sq_nonneg ‖a‖])
  have hae : ‖a-e‖ ≤ ‖a‖+α := (norm_sub_le a e).trans (by linarith)
  have hbf : ‖b-f‖ ≤ ‖b‖+β := (norm_sub_le b f).trans (by linarith)
  have hs1 := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg a) hα)).mpr hae
  have hs2 := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg b) hβ)).mpr hbf
  nlinarith [mul_nonneg hα (sub_nonneg.mpr ha),mul_nonneg hβ (sub_nonneg.mpr hb),mul_nonneg hα hβ]

theorem removed_two_cap {F G : ℝ → ℂ} {C q : ℝ} (hC : 0 ≤ C)
    (hq0 : 0 ≤ q) (hq1 : q<1)
    (hcap : ∀ θ, ‖F θ‖^2+‖G θ‖^2 ≤ C^2)
    (s t : Finset ℤ) (K L : ℤ) (hs : ∀ k ∈ s, k<K) (ht : ∀ k ∈ t, k<L)
    (hF : ∀ k ∈ s, ‖coeff F k‖ ≤ q^((K-k).toNat))
    (hG : ∀ k ∈ t, ‖coeff G k‖ ≤ q^((L-k).toNat)) (θ : ℝ) :
    ‖remove F s θ‖^2+‖remove G t θ‖^2 ≤ (C+2*q/(1-q))^2 := by
  have hq : 0 ≤ q/(1-q) := div_nonneg hq0 (sub_pos.mpr hq1).le
  have h := vector_sub_cap hC hq hq (hcap θ)
    (norm_deletion_geometric s K hq0 hq1 hs hF θ)
    (norm_deletion_geometric t L hq0 hq1 ht hG θ)
  change ‖F θ-deletion F s θ‖^2+‖G θ-deletion G t θ‖^2 ≤ _
  convert h using 1 <;> ring

def originalCap : ℝ := 85459/50000

theorem deletion_slack {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1/2500) :
    originalCap+2*q/(1-q)<PlateauP.cap := by
  have hq1 : q<1 := by linarith
  have h : 2*q/(1-q) ≤ 2/2499 := by
    apply (div_le_iff₀ (sub_pos.mpr hq1)).mpr
    linarith
  norm_num [originalCap,PlateauP.cap]
  linarith

theorem removed_two_cap_at_C1 {F G : ℝ → ℂ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1/2500)
    (hcap : ∀ θ, ‖F θ‖^2+‖G θ‖^2 ≤ originalCap^2)
    (s t : Finset ℤ) (K L : ℤ) (hs : ∀ k ∈ s, k<K) (ht : ∀ k ∈ t, k<L)
    (hF : ∀ k ∈ s, ‖coeff F k‖ ≤ q^((K-k).toNat))
    (hG : ∀ k ∈ t, ‖coeff G k‖ ≤ q^((L-k).toNat)) (θ : ℝ) :
    ‖remove F s θ‖^2+‖remove G t θ‖^2 ≤ PlateauP.cap^2 := by
  have hq1 : q<1 := by linarith
  have h := removed_two_cap (by norm_num [originalCap]) hq0 hq1 hcap s t K L hs ht hF hG θ
  refine h.trans ?_
  apply (sq_le_sq₀ _ (by norm_num [PlateauP.cap])).mpr (deletion_slack hq0 hq).le
  exact add_nonneg (by norm_num [originalCap])
    (div_nonneg (mul_nonneg (by norm_num) hq0) (sub_pos.mpr hq1).le)

end
end Erdos513.PlateauDeletion
