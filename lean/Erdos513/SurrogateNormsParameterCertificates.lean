/-
Sound parameter-box certificates for the actual angular means of the Section8
surrogates. All regularity is supplied as derivatives of concrete coefficient
curves; the circle-mean convexity and coefficient Lipschitz estimate are proved
in SurrogateNormsCoefficientMean, not assumed by the certificate.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsCoefficientMean

namespace Erdos513.SurrogateParameter

open Set SurrogateNorms SurrogateCoefficientMean
open scoped BigOperators Topology

noncomputable section

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ] {M : ℕ}

def coefficientMargin (F : MagnitudeNorm ι) (C : ℝ) (N : ℝ)
    (P : κ → Coefficients ι M) : ℝ := N-C*∑ k, value F (P k)

/-- The source's pure second-derivative energy bound supplies the actual
Euclidean norm bound required by parameter interpolation. -/
theorem coefficient_norm_le_sqrt (p : Coefficients ι M) {D : ℝ}
    (h : (∑ i, ∑ n, ‖p (i,n)‖^2) ≤ D) : ‖p‖ ≤ Real.sqrt D := by
  have hn : ‖p‖^2 ≤ D := by
    simpa only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type] using h
  have hD : 0 ≤ D := (sq_nonneg _).trans hn
  exact (Real.le_sqrt (norm_nonneg _) hD).mpr hn

/-- An actual one-coordinate S/D margin obeys the precise 1/8 interpolation
bound. DN bounds the numerator second derivative, while DK bounds squared
Euclidean coefficient second derivatives at each knot. -/
theorem coefficient_margin_line_lower (F : MagnitudeNorm ι)
    (N N' N'' : ℝ → ℝ) (P P' P'' : κ → ℝ → Coefficients ι M)
    (hN : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt N (N' t) t)
    (hN' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt N' (N'' t) t)
    (hcN : ContinuousOn N'' (Icc (0:ℝ) 1))
    (hP : ∀ k t, t ∈ Icc (0:ℝ) 1 → HasDerivAt (P k) (P' k t) t)
    (hP' : ∀ k t, t ∈ Icc (0:ℝ) 1 → HasDerivAt (P' k) (P'' k t) t)
    (hcP : ∀ k, ContinuousOn (P'' k) (Icc (0:ℝ) 1))
    {DN C s : ℝ} (DK : κ → ℝ) (hC : 0 ≤ C) (hs : s ∈ Icc (0:ℝ) 1)
    (hbN : ∀ t ∈ Icc (0:ℝ) 1, |N'' t| ≤ DN)
    (hbP : ∀ k t, t ∈ Icc (0:ℝ) 1 →
      (∑ i, ∑ n, ‖P'' k t (i,n)‖^2) ≤ DK k) :
    (1-s)*coefficientMargin F C (N 0) (fun k => P k 0)+
      s*coefficientMargin F C (N 1) (fun k => P k 1)-
      (DN+C*∑ k, Real.sqrt (DK k))/8 ≤
      coefficientMargin F C (N s) (fun k => P k s) := by
  exact margin_interpolation_lower (value_convex F) (value_sub_le_norm F)
    N N' N'' P P' P'' hN hN' hcN hP hP' hcP
    (fun k => Real.sqrt (DK k)) hC hs hbN
    (fun k t ht => coefficient_norm_le_sqrt _ (hbP k t ht))

/-- A semantic certificate over a closed parameter box. Its corner hypotheses
are on the actual circle-integral margin; directed angular certificates can
prove them. Tensor interpolation covers all shared faces and endpoints. -/
theorem coefficient_margin_box_lower [DecidableEq δ] (F : MagnitudeNorm ι)
    (C : ℝ) (N : (δ → ℝ) → ℝ) (P : (δ → ℝ) → κ → Coefficients ι M)
    (err : δ → ℝ) {m : ℝ}
    (hcorner : ∀ x, isCorner x → m ≤ coefficientMargin F C (N x) (P x))
    (hline : ∀ x, unitBox x → ∀ i,
      (1-x i)*coefficientMargin F C (N (Function.update x i 0)) (P (Function.update x i 0))+
        x i*coefficientMargin F C (N (Function.update x i 1)) (P (Function.update x i 1))-
          err i ≤ coefficientMargin F C (N x) (P x))
    (x : δ → ℝ) (hx : unitBox x) :
    m-(∑ i, err i) ≤ coefficientMargin F C (N x) (P x) :=
  tensor_lower_bound _ err hcorner hline x hx

/-- Strict positivity is preserved when the full tensor interpolation
allowance is smaller than every directed corner lower bound. -/
theorem coefficient_margin_box_pos [DecidableEq δ] (F : MagnitudeNorm ι)
    (C : ℝ) (N : (δ → ℝ) → ℝ) (P : (δ → ℝ) → κ → Coefficients ι M)
    (err : δ → ℝ) {m : ℝ}
    (hcorner : ∀ x, isCorner x → m ≤ coefficientMargin F C (N x) (P x))
    (hline : ∀ x, unitBox x → ∀ i,
      (1-x i)*coefficientMargin F C (N (Function.update x i 0)) (P (Function.update x i 0))+
        x i*coefficientMargin F C (N (Function.update x i 1)) (P (Function.update x i 1))-
          err i ≤ coefficientMargin F C (N x) (P x))
    (hm : (∑ i, err i)<m) (x : δ → ℝ) (hx : unitBox x) :
    0<coefficientMargin F C (N x) (P x) := by
  exact (sub_pos.mpr hm).trans_le (coefficient_margin_box_lower F C N P err hcorner hline x hx)

end
end Erdos513.SurrogateParameter
