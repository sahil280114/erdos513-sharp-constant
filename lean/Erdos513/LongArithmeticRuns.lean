/-
Construction of genuine capped bilateral curvature models from arbitrarily
long arithmetic runs of actual double maximum-term knots. Coefficient products,
angular gauges, compact extraction and the infinite cap passage are all proved
dependencies. Section11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.ArithmeticCoefficientCurvature
import Erdos513.FiniteArithmeticWindow

namespace Erdos513.LongArithmeticRuns

open CurvatureProfiles CurvatureCompactLimit ArithmeticCoefficientCurvature
open CurvatureCoefficientProducts CurvatureFourierLimit Filter
open scoped Topology

noncomputable section

def Window (m : ℕ) (k : ℤ) : Prop := -(m:ℤ) ≤ k ∧ k ≤ (m:ℤ)

theorem window_zero (m : ℕ) : Window m 0 := by unfold Window; omega

theorem neg_natAbs_le (k : ℤ) : -(k.natAbs:ℤ) ≤ k := by
  have h := Int.le_natAbs (a := -k)
  simp only [Int.natAbs_neg] at h
  omega

/-- Every field concerns actual finite entire-function knots. -/
structure Knots (C : ℝ) where
  function : ℕ → ℂ → ℂ
  entire : ∀ m, Differentiable ℂ (function m)
  base : ℕ → ℤ
  step : ℕ → ℕ
  step_pos : ∀ m, 0<step m
  radius : ℕ → ℤ → ℝ
  radius_pos : ∀ m k, Window m k → 0<radius m k
  index_nonneg : ∀ m k, Window m k → 0 ≤ base m+(step m:ℤ)*k
  lower_active : ∀ m k, Window m k →
    Mt51a.IsMax (function m) (radius m k) (base m+(step m:ℤ)*k).toNat
  upper_active : ∀ m k, Window m k →
    Mt51a.IsMax (function m) (radius m k) ((base m+(step m:ℤ)*k).toNat+step m)
  cap : ∀ m k, Window m k →
    Mt51a.maxModulus (function m) (radius m k)≤C*Mt51a.maxTerm (function m) (radius m k)

def Knots.index {C : ℝ} (a : Knots C) (m : ℕ) (k : ℤ) : ℕ :=
  (a.base m+(a.step m:ℤ)*k).toNat

def Knots.curvatures {C : ℝ} (a : Knots C) (m : ℕ) (k : ℤ) : ℂ := by
  classical
  exact if Window m k then
    Mt51a.coeff (a.function m) (a.index m k)*
      Mt51a.coeff (a.function m) (a.index m k+2*a.step m)/
        (Mt51a.coeff (a.function m) (a.index m k+a.step m))^2
  else 0

theorem Knots.curvatures_bounded {C : ℝ} (a : Knots C) (m : ℕ) :
    boundedBy (a.curvatures m) 1 := by
  intro k
  unfold Knots.curvatures
  split_ifs with hk
  · exact norm_coefficient_curvature_le_one (a.radius_pos m k hk)
      (a.lower_active m k hk) (a.upper_active m k hk)
  · simp

theorem Knots.index_shift {C : ℝ} (a : Knots C) (m : ℕ) (k i : ℤ)
    (hk : Window m k) (hi : Window m (k+i)) :
    (a.index m k:ℤ)+(a.step m:ℤ)*i=(a.index m (k+i):ℤ) := by
  simp only [Knots.index,Int.toNat_of_nonneg (a.index_nonneg m k hk),
    Int.toNat_of_nonneg (a.index_nonneg m (k+i) hi)]
  ring

/-- Outside the stipulated finite window any valid central sample suffices;
all fixed centers eventually enter the window. -/
theorem Knots.exists_samples {C : ℝ} (a : Knots C) :
    ∃ sample : ℕ → ℤ → Sample C, ∀ m k, Window m k → ∀ j,
      (sample m k).value j=gaugedCoefficient
        (arithmeticCoefficients (a.function m) (a.radius m k) (a.index m k) (a.step m)) 0 j := by
  have hs (m : ℕ) (k : ℤ) : ∃ s : Sample C, Window m k → ∀ j,
      s.value j=gaugedCoefficient
        (arithmeticCoefficients (a.function m) (a.radius m k) (a.index m k) (a.step m)) 0 j := by
    by_cases hk : Window m k
    · obtain ⟨s,_,_,_,_,he⟩ := exists_sample_of_tie (a.entire m) (a.radius_pos m k hk)
        (a.step_pos m) (a.lower_active m k hk) (a.upper_active m k hk) (a.cap m k hk)
      exact ⟨s,fun _ => he⟩
    · obtain ⟨s,_,_,_,_,_⟩ := exists_sample_of_tie (a.entire m)
        (a.radius_pos m 0 (window_zero m)) (a.step_pos m)
        (a.lower_active m 0 (window_zero m)) (a.upper_active m 0 (window_zero m))
        (a.cap m 0 (window_zero m))
      exact ⟨s,fun h => False.elim (hk h)⟩
  choose sample hsample using hs
  exact ⟨sample,hsample⟩

theorem window_of_large {m L : ℕ} {k i : ℤ}
    (hm : k.natAbs+L+1 ≤ m) (hi0 : -(L:ℤ) ≤ i) (hi1 : i ≤ (L:ℤ)+1) :
    Window m (k+i) := by
  have hk0 := neg_natAbs_le k
  have hk1 := Int.le_natAbs (a := k)
  have hm' : (k.natAbs:ℤ)+(L:ℤ)+1 ≤ (m:ℤ) := by exact_mod_cast hm
  unfold Window
  omega

/-- Each fixed Fourier coefficient eventually equals its actual finite
curvature product. The proof uses no limiting nonzero-curvature premise. -/
theorem Knots.sample_matches {C : ℝ} (a : Knots C)
    (sample : ℕ → ℤ → Sample C)
    (hsample : ∀ m k, Window m k → ∀ j,
      (sample m k).value j=gaugedCoefficient
        (arithmeticCoefficients (a.function m) (a.radius m k) (a.index m k) (a.step m)) 0 j)
    (k j : ℤ) : ∀ᶠ m in atTop, (sample m k).value j=coefficient (a.curvatures m) k j := by
  filter_upwards [Filter.eventually_ge_atTop (k.natAbs+j.natAbs+1)] with m hm
  let L := j.natAbs
  have hW (i : ℤ) (hi0 : -(L:ℤ) ≤ i) (hi1 : i ≤ (L:ℤ)+1) : Window m (k+i) :=
    window_of_large hm hi0 hi1
  have hk : Window m k := by simpa using hW 0 (by omega) (by omega)
  rw [hsample m k hk j]
  let b := arithmeticCoefficients (a.function m) (a.radius m k) (a.index m k) (a.step m)
  have hb : ∀ i : ℤ, -(L:ℤ) ≤ i → i ≤ (L:ℤ)+1 → b i≠0 := by
    intro i hi0 hi1
    exact arithmeticCoefficients_ne_zero (a.radius_pos m k hk).ne'
      (a.index m k) (a.index m (k+i)) (a.step m) i
      (a.index_shift m k i hk (hW i hi0 hi1)) (a.lower_active m (k+i) (hW i hi0 hi1)).1
  have hw : ∀ i : ℤ, -(L:ℤ) ≤ i → i ≤ (L:ℤ) → secondRatio b i=a.curvatures m (k+i) := by
    intro i hi0 hi1
    have hi := hW i hi0 (by omega)
    rw [Knots.curvatures,if_pos hi]
    exact secondRatio_arithmetic_shift (a.radius_pos m k hk).ne'
      (a.index m k) (a.index m (k+i)) (a.step m) i (a.index_shift m k i hk hi)
  exact FiniteArithmeticWindow.gauged_eq_coefficient b (a.curvatures m) k L hb hw j
    (neg_natAbs_le j) (by have h := Int.le_natAbs (a := j); dsimp [L]; omega)

/-- The full Section11 extraction from finite arithmetic double-knot data.
All Fourier, coefficient, compactness and infinite cap steps are discharged. -/
theorem Knots.exists_bilateral_model {C : ℝ} (a : Knots C) (hC : C^2<3) :
    ∃ w : Curvatures, boundedBy w (Real.sqrt (C^2-2)) ∧ ∀ k x, ‖profile w k x‖≤C := by
  obtain ⟨sample,hsample⟩ := a.exists_samples
  obtain ⟨w,hw,hcap,_,_,_⟩ := exists_capped_bilateral_limit hC a.curvatures
    a.curvatures_bounded sample (a.sample_matches sample hsample)
  exact ⟨w,hw,hcap⟩

/-- Natural-index production statement: arbitrarily long arithmetic runs
of actual double maximum-term knots yield a genuine capped bilateral model.
The step and starting index may vary with the run. -/
theorem exists_bilateral_of_arithmetic_runs {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C : ℝ} (hC : C^2<3)
    (hruns : ∀ m : ℕ, ∃ n d : ℕ, ∃ r : ℕ → ℝ, 0<d ∧
      ∀ j : ℕ, j ≤ 2*m → 0<r j ∧ Mt51a.IsMax f (r j) (n+d*j) ∧
        Mt51a.IsMax f (r j) (n+d*(j+1)) ∧
        Mt51a.maxModulus f (r j)≤C*Mt51a.maxTerm f (r j)) :
    ∃ w : Curvatures, boundedBy w (Real.sqrt (C^2-2)) ∧ ∀ k x, ‖profile w k x‖≤C := by
  choose n d r hd hknots using hruns
  let b (m : ℕ) : ℤ := (n m:ℤ)+(d m:ℤ)*(m:ℤ)
  have hj (m : ℕ) (k : ℤ) (hk : Window m k) :
      ((m:ℤ)+k).toNat ≤ 2*m := by
    dsimp [Window] at hk
    omega
  have he (m : ℕ) (k : ℤ) (hk : Window m k) :
      b m+(d m:ℤ)*k=((n m+d m*((m:ℤ)+k).toNat:ℕ):ℤ) := by
    have hmk : 0 ≤ (m:ℤ)+k := by dsimp [Window] at hk; omega
    push_cast
    rw [Int.toNat_of_nonneg hmk]
    dsimp [b]
    ring
  have hi (m : ℕ) (k : ℤ) (hk : Window m k) :
      (b m+(d m:ℤ)*k).toNat=n m+d m*((m:ℤ)+k).toNat := by
    rw [he m k hk,Int.toNat_natCast]
  let a : Knots C := {
    function := fun _ => f
    entire := fun _ => hf
    base := b
    step := d
    step_pos := hd
    radius := fun m k => r m (((m:ℤ)+k).toNat)
    radius_pos := fun m k hk => (hknots m _ (hj m k hk)).1
    index_nonneg := fun m k hk => by rw [he m k hk]; positivity
    lower_active := fun m k hk => by
      rw [hi m k hk]
      exact (hknots m _ (hj m k hk)).2.1
    upper_active := fun m k hk => by
      rw [hi m k hk]
      rw [show n m+d m*((m:ℤ)+k).toNat+d m=
        n m+d m*(((m:ℤ)+k).toNat+1) by ring]
      exact (hknots m _ (hj m k hk)).2.2.1
    cap := fun m k hk => (hknots m _ (hj m k hk)).2.2.2 }
  exact a.exists_bilateral_model hC

/-- The eventually constant-gap branch of the actual exposed sequence
supplies the long runs, with no additional compactness or approximation
hypothesis. All assertions concern the original entire function. -/
theorem exists_bilateral_of_constant_exposed_gap {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C : ℝ} (hC : C^2<3)
    (R : ℕ → ℝ) (N : ℕ → ℕ) (K d : ℕ) (hd : 0<d)
    (hstep : ∀ j, K ≤ j → N (j+1)=N j+d)
    (hknots : ∀ j, K ≤ j → 0<R j ∧ Mt51a.IsMax f (R j) (N j) ∧
      Mt51a.IsMax f (R j) (N (j+1)) ∧
      Mt51a.maxModulus f (R j)≤C*Mt51a.maxTerm f (R j)) :
    ∃ w : Curvatures, boundedBy w (Real.sqrt (C^2-2)) ∧ ∀ k x, ‖profile w k x‖≤C := by
  have hN (j : ℕ) : N (K+j)=N K+d*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show K+(j+1)=K+j+1 by omega,hstep (K+j) (by omega),ih]
      ring
  apply exists_bilateral_of_arithmetic_runs hf hC
  intro m
  refine ⟨N K,d,(fun j => R (K+j)),hd,fun j hj => ?_⟩
  have hk := hknots (K+j) (by omega)
  rw [hN j,show K+j+1=K+(j+1) by omega,hN (j+1)] at hk
  exact hk

end
end Erdos513.LongArithmeticRuns
