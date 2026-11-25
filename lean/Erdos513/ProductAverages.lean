/-
Finite averaged norm estimates for the ordered-product remainders in Section12
of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.

The factors may repeat. The only second-moment input is a bound for the actual
perturbation in each factor; cyclic shifts will supply that input by permutation.
New formalization prepared with AI assistance.
-/
import Erdos513.ProductExpansion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Erdos513.ProductAverages

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def l1 (f : ι → ℂ) : ℝ := ∑ i, ‖f i‖

noncomputable def l2 (f : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖f i‖^2)

theorem l1_nonneg (f : ι → ℂ) : 0 ≤ l1 f := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
theorem l2_nonneg (f : ι → ℂ) : 0 ≤ l2 f := Real.sqrt_nonneg _

theorem l2_sq (f : ι → ℂ) : l2 f ^ 2 = ∑ i, ‖f i‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

@[simp] theorem l1_zero : l1 (fun _ : ι => (0:ℂ)) = 0 := by simp [l1]
@[simp] theorem l2_zero : l2 (fun _ : ι => (0:ℂ)) = 0 := by simp [l2]

theorem cauchy (f g : ι → ℂ) : (∑ i, ‖f i‖*‖g i‖) ≤ l2 f * l2 g := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖)
  have hf := l2_sq f
  have hg := l2_sq g
  have hf0 := l2_nonneg f
  have hg0 := l2_nonneg g
  have hs0 : 0 ≤ ∑ i, ‖f i‖*‖g i‖ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hc' : (∑ i, ‖f i‖*‖g i‖)^2 ≤ (l2 f*l2 g)^2 := by
    simpa only [mul_pow,hf,hg] using hc
  exact (sq_le_sq₀ hs0 (mul_nonneg hf0 hg0)).mp hc'

theorem l1_add_le (f g : ι → ℂ) : l1 (fun i => f i+g i) ≤ l1 f+l1 g := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => norm_add_le _ _)

theorem l2_add_le (f g : ι → ℂ) : l2 (fun i => f i+g i) ≤ l2 f+l2 g := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact add_nonneg (l2_nonneg f) (l2_nonneg g)
  · have hs : (∑ i, ‖f i+g i‖^2) ≤ ∑ i, (‖f i‖+‖g i‖)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have heq : (∑ i, (‖f i‖+‖g i‖)^2) = l2 f^2+l2 g^2+2*(∑ i, ‖f i‖*‖g i‖) := by
      rw [l2_sq,l2_sq,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq] at hs
    nlinarith [cauchy f g]

theorem l1_mul_le (f g : ι → ℂ) : l1 (fun i => f i*g i) ≤ l2 f*l2 g := by
  simpa [l1,norm_mul] using cauchy f g

theorem l1_mul_le_left {f g : ι → ℂ} {a : ℝ} (ha : ∀ i, ‖f i‖ ≤ a) :
    l1 (fun i => f i*g i) ≤ a*l1 g := by
  unfold l1
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)

theorem l2_mul_le_left {f g : ι → ℂ} {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ i, ‖f i‖ ≤ a) :
    l2 (fun i => f i*g i) ≤ a*l2 g := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg ha0 (l2_nonneg g)
  · calc
      (∑ i, ‖f i*g i‖^2) ≤ ∑ i, a^2*‖g i‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)
      _ = (a*l2 g)^2 := by rw [← Finset.mul_sum,mul_pow,l2_sq]

theorem l2_mul_le_right {f g : ι → ℂ} {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ i, ‖g i‖ ≤ a) :
    l2 (fun i => f i*g i) ≤ a*l2 f := by
  simpa only [mul_comm] using l2_mul_le_left (f:=g) (g:=f) ha0 ha

open ProductExpansion

abbrev FamilyFactor (ι : Type*) := ι → Factor

def factorsAt (xs : List (FamilyFactor ι)) (i : ι) : List Factor := xs.map (fun p => p i)

noncomputable def remainderFamily (xs : List (FamilyFactor ι)) (r : ℕ) : ι → ℂ :=
  fun i => remainder (factorsAt xs i) r

def FamilyBounds (xs : List (FamilyFactor ι)) (R e d : ℝ) : Prop :=
  (∀ i, Bounds (factorsAt xs i) R e) ∧ (∀ p ∈ xs, l2 (fun i => (p i).2) ≤ d)

theorem familyBounds_cons {p : FamilyFactor ι} {xs : List (FamilyFactor ι)} {R e d : ℝ}
    (h : FamilyBounds (p::xs) R e d) :
    (∀ i, ‖(p i).1‖ ≤ R ∧ ‖(p i).1+(p i).2‖ ≤ R ∧ ‖(p i).2‖ ≤ e) ∧
      l2 (fun i => (p i).2) ≤ d ∧ FamilyBounds xs R e d := by
  refine ⟨?_,h.2 p (by simp),?_,?_⟩
  · intro i
    exact h.1 i (p i) (by simp [factorsAt])
  · intro i q hq
    exact h.1 i q (by simp [factorsAt] at hq ⊢; exact Or.inr hq)
  · intro q hq
    exact h.2 q (by simp [hq])

theorem norm_remainderFamily_le {xs : List (FamilyFactor ι)} {R e d : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hxs : FamilyBounds xs R e d) (r : ℕ) (i : ι) :
    ‖remainderFamily xs r i‖ ≤ weight R xs.length r*e^r := by
  simpa only [remainderFamily,factorsAt,List.length_map] using
    norm_remainder_le hR he (hxs.1 i) r

/-- Actual finite L2 remainder estimate; no moment hypothesis on the remainder
itself is assumed. In order two this has the required `e*d` scaling. -/
theorem l2_remainder_le {xs : List (FamilyFactor ι)} {R e d : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (_hd : 0 ≤ d) (hxs : FamilyBounds xs R e d) (r : ℕ) :
    l2 (remainderFamily xs (r+1)) ≤ weight R xs.length (r+1)*e^r*d := by
  induction xs with
  | nil => simp [l2,remainderFamily,factorsAt,remainder]
  | cons p xs ih =>
      obtain ⟨hp,hp2,hs⟩ := familyBounds_cons hxs
      have heq : remainderFamily (p::xs) (r+1) =
          fun i => (p i).1*remainderFamily xs (r+1) i + (p i).2*remainderFamily xs r i := rfl
      rw [heq]
      calc
        _ ≤ l2 (fun i => (p i).1*remainderFamily xs (r+1) i) +
            l2 (fun i => (p i).2*remainderFamily xs r i) := l2_add_le _ _
        _ ≤ R*l2 (remainderFamily xs (r+1)) +
            (weight R xs.length r*e^r)*l2 (fun i => (p i).2) := by
          apply add_le_add
          · exact l2_mul_le_left hR (fun i => (hp i).1)
          · exact l2_mul_le_right (mul_nonneg (weight_nonneg hR _ _) (pow_nonneg he _))
              (norm_remainderFamily_le hR he hs r)
        _ ≤ R*(weight R xs.length (r+1)*e^r*d) + (weight R xs.length r*e^r)*d := by
          exact add_le_add (mul_le_mul_of_nonneg_left (ih hs) hR)
            (mul_le_mul_of_nonneg_left hp2 (mul_nonneg (weight_nonneg hR _ _) (pow_nonneg he _)))
        _ = _ := by rw [List.length_cons,weight_succ_succ]; ring

/-- Actual finite L1 remainder estimate. At order three the right side is
`choose(m,3)*R^(m-3)*e*d^2`, obtained from Cauchy--Schwarz. -/
theorem l1_remainder_le {xs : List (FamilyFactor ι)} {R e d : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hd : 0 ≤ d) (hxs : FamilyBounds xs R e d) (r : ℕ) :
    l1 (remainderFamily xs (r+2)) ≤ weight R xs.length (r+2)*e^r*d^2 := by
  induction xs with
  | nil => simp [l1,remainderFamily,factorsAt,remainder]
  | cons p xs ih =>
      obtain ⟨hp,hp2,hs⟩ := familyBounds_cons hxs
      have heq : remainderFamily (p::xs) (r+2) =
          fun i => (p i).1*remainderFamily xs (r+2) i + (p i).2*remainderFamily xs (r+1) i := rfl
      rw [heq]
      calc
        _ ≤ l1 (fun i => (p i).1*remainderFamily xs (r+2) i) +
            l1 (fun i => (p i).2*remainderFamily xs (r+1) i) := l1_add_le _ _
        _ ≤ R*l1 (remainderFamily xs (r+2)) +
            l2 (fun i => (p i).2)*l2 (remainderFamily xs (r+1)) := by
          exact add_le_add (l1_mul_le_left (fun i => (hp i).1)) (l1_mul_le _ _)
        _ ≤ R*(weight R xs.length (r+2)*e^r*d^2) +
            d*(weight R xs.length (r+1)*e^r*d) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (ih hs) hR
          · exact mul_le_mul hp2 (l2_remainder_le hR he hd hs r) (l2_nonneg _) hd
        _ = _ := by
          rw [List.length_cons,show r+2=(r+1)+1 by omega,weight_succ_succ]
          ring

noncomputable def meanNorm (f : ι → ℂ) : ℝ := l1 f / Fintype.card ι

noncomputable def rms (f : ι → ℂ) : ℝ := l2 f / Real.sqrt (Fintype.card ι)

theorem rms_nonneg (f : ι → ℂ) : 0 ≤ rms f :=
  div_nonneg (l2_nonneg f) (Real.sqrt_nonneg _)

theorem l2_comp (f : ι → ℂ) (σ : ι ≃ ι) : l2 (fun i => f (σ i)) = l2 f := by
  exact congrArg Real.sqrt (σ.sum_comp (fun i => ‖f i‖^2))

theorem rms_comp (f : ι → ℂ) (σ : ι ≃ ι) : rms (fun i => f (σ i)) = rms f := by
  unfold rms
  rw [l2_comp]

section Nonempty

variable [Nonempty ι]

theorem card_pos : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

theorem root_card_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
  Real.sqrt_pos.mpr card_pos

theorem rms_sq (f : ι → ℂ) : rms f^2 = (∑ i, ‖f i‖^2)/(Fintype.card ι : ℝ) := by
  rw [rms,div_pow,l2_sq,Real.sq_sqrt (card_pos (ι:=ι)).le]

def NormalizedBounds (xs : List (FamilyFactor ι)) (R e Δ : ℝ) : Prop :=
  (∀ i, Bounds (factorsAt xs i) R e) ∧ (∀ p ∈ xs, rms (fun i => (p i).2) ≤ Δ)

theorem normalizedBounds_to_familyBounds {xs : List (FamilyFactor ι)} {R e Δ : ℝ}
    (hxs : NormalizedBounds xs R e Δ) :
    FamilyBounds xs R e (Real.sqrt (Fintype.card ι : ℝ)*Δ) := by
  refine ⟨hxs.1,?_⟩
  intro p hp
  have h := (div_le_iff₀ (root_card_pos (ι:=ι))).mp (hxs.2 p hp)
  simpa [mul_comm] using h

/-- The L2 estimate with the probability normalization used in the paper. -/
theorem rms_remainder_le {xs : List (FamilyFactor ι)} {R e Δ : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hΔ : 0 ≤ Δ) (hxs : NormalizedBounds xs R e Δ) (r : ℕ) :
    rms (remainderFamily xs (r+1)) ≤ weight R xs.length (r+1)*e^r*Δ := by
  apply (div_le_iff₀ (root_card_pos (ι:=ι))).mpr
  have h := l2_remainder_le hR he (mul_nonneg (Real.sqrt_nonneg _) hΔ)
    (normalizedBounds_to_familyBounds hxs) r
  convert h using 1 <;> ring

/-- The normalized L1 estimate, with no extraneous cardinality factor. -/
theorem meanNorm_remainder_le {xs : List (FamilyFactor ι)} {R e Δ : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hΔ : 0 ≤ Δ) (hxs : NormalizedBounds xs R e Δ) (r : ℕ) :
    meanNorm (remainderFamily xs (r+2)) ≤ weight R xs.length (r+2)*e^r*Δ^2 := by
  apply (div_le_iff₀ (card_pos (ι:=ι))).mpr
  have h := l1_remainder_le hR he (mul_nonneg (Real.sqrt_nonneg _) hΔ)
    (normalizedBounds_to_familyBounds hxs) r
  rw [mul_pow,Real.sq_sqrt (card_pos (ι:=ι)).le] at h
  convert h using 1 <;> ring

def permutedFactors (w : ℂ) (v : ι → ℂ) (σs : List (ι ≃ ι)) : List (FamilyFactor ι) :=
  σs.map (fun σ i => (w,v (σ i)))

/-- Every factor is an actual permutation of the one perturbation vector.
This covers cyclic shifts and any repetitions of them. -/
theorem permutedFactors_bounds {w : ℂ} {v : ι → ℂ} {R e : ℝ}
    (hw : ‖w‖ ≤ R) (hfull : ∀ i, ‖w+v i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ e)
    (σs : List (ι ≃ ι)) : NormalizedBounds (permutedFactors w v σs) R e (rms v) := by
  constructor
  · intro i p hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hf
    exact ⟨hw,hfull (σ i),hv (σ i)⟩
  · intro p hp
    obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hp
    exact (rms_comp v σ).le

theorem rms_permuted_remainder_le {w : ℂ} {v : ι → ℂ} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hw : ‖w‖ ≤ R)
    (hfull : ∀ i, ‖w+v i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ e)
    (σs : List (ι ≃ ι)) (r : ℕ) :
    rms (remainderFamily (permutedFactors w v σs) (r+1)) ≤
      weight R σs.length (r+1)*e^r*rms v := by
  simpa only [permutedFactors,List.length_map] using
    rms_remainder_le hR he (rms_nonneg v) (permutedFactors_bounds hw hfull hv σs) r

theorem meanNorm_permuted_remainder_le {w : ℂ} {v : ι → ℂ} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hw : ‖w‖ ≤ R)
    (hfull : ∀ i, ‖w+v i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ e)
    (σs : List (ι ≃ ι)) (r : ℕ) :
    meanNorm (remainderFamily (permutedFactors w v σs) (r+2)) ≤
      weight R σs.length (r+2)*e^r*(rms v)^2 := by
  simpa only [permutedFactors,List.length_map] using
    meanNorm_remainder_le hR he (rms_nonneg v) (permutedFactors_bounds hw hfull hv σs) r

end Nonempty

end Erdos513.ProductAverages
