/- Uniform Taylor truncation with exact retention of maximum terms.
Source application: finite-window reversal in Section 5 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedPolynomialReflection
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Erdos513.MixedTaylorTruncation

open Complex Polynomial Metric Filter
open MixedPolynomialReflection
open scoped Topology BigOperators

noncomputable def taylor (f : ℂ → ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range m, Polynomial.monomial n (Mt51a.coeff f n)

theorem coeff_taylor (f : ℂ → ℂ) (m n : ℕ) :
    (taylor f m).coeff n=if n<m then Mt51a.coeff f n else 0 := by
  simp [taylor,Polynomial.coeff_sum,Polynomial.coeff_monomial,eq_comm]

theorem eval_taylor (f : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    (taylor f m).eval z=∑ n ∈ Finset.range m, Mt51a.coeff f n*z^n := by
  simp [taylor,Polynomial.eval_finset_sum]

theorem natDegree_taylor_le (f : ℂ → ℂ) (m : ℕ) : (taylor f m).natDegree ≤ m := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_taylor,if_neg (by omega)]

theorem isMax_taylor {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) {n m : ℕ}
    (hn : Mt51a.IsMax f r n) (hnm : n<m) :
    Mt51a.IsMax (fun z => (taylor f m).eval z) r n := by
  refine ⟨?_,?_⟩
  · simpa only [coeff_eval,coeff_taylor,if_pos hnm] using hn.1
  · intro j
    simp only [Mt51a.term,coeff_eval,coeff_taylor,if_pos hnm]
    split_ifs with hj
    · exact hn.2 j
    · simp only [norm_zero,zero_mul]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

theorem maxTerm_taylor {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) {n m : ℕ}
    (hn : Mt51a.IsMax f r n) (hnm : n<m) :
    Mt51a.maxTerm (fun z => (taylor f m).eval z) r=Mt51a.maxTerm f r := by
  rw [Mt51a.maxTerm_eq_of_isMax (isMax_taylor hr hn hnm),Mt51a.maxTerm_eq_of_isMax hn]
  simp only [Mt51a.term,coeff_eval,coeff_taylor,if_pos hnm]

theorem geometric_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℝ} (hR : 0<R) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖Mt51a.coeff f n*z^n‖ ≤ Mt51a.maxModulus f (2*R)*(1/2:ℝ)^n := by
  calc
    _ = ‖Mt51a.coeff f n‖*‖z‖^n := by rw [norm_mul,norm_pow]
    _ ≤ ‖Mt51a.coeff f n‖*R^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
    _ = (‖Mt51a.coeff f n‖*(2*R)^n)*(1/2:ℝ)^n := by
      rw [mul_assoc,←mul_pow]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Mt51a.term_le_maxModulus hf (by positivity) n) (by positivity)

theorem taylor_uniform_on_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℝ} (hR : 0<R) :
    TendstoUniformlyOn (fun m z => (taylor f m).eval z) f atTop (closedBall 0 R) := by
  have hs : Summable (fun n : ℕ => Mt51a.maxModulus f (2*R)*(1/2:ℝ)^n) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)|<1)).mul_left _
  have h := tendstoUniformlyOn_tsum_nat hs (fun n (z : ℂ) (hz : z∈closedBall (0:ℂ) R) =>
    geometric_bound hf hR n (z := z) (by simpa only [mem_closedBall_zero_iff] using hz))
  simpa only [←eval_taylor,(Mt51a.hasSum_coeff hf _).tsum_eq] using h

theorem eventually_uniform_error {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R ε : ℝ} (hR : 0<R) (hε : 0<ε) :
    ∀ᶠ m in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖(taylor f m).eval z-f z‖<ε := by
  have h := (Metric.tendstoUniformlyOn_iff.mp (taylor_uniform_on_ball hf hR)) ε hε
  filter_upwards [h] with m hm z hz
  simpa only [dist_eq_norm,norm_sub_rev] using hm z (by simpa using hz)

theorem eventually_maxModulus_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r ε : ℝ} (hr : 0<r) (hε : 0<ε) :
    ∀ᶠ m in atTop, Mt51a.maxModulus (fun z => (taylor f m).eval z) r ≤
      Mt51a.maxModulus f r+ε := by
  filter_upwards [eventually_uniform_error hf hr hε] with m hm
  apply maxModulus_le_of_sphere hr.le
  intro z hz
  calc
    _ ≤ ‖(taylor f m).eval z-f z‖+‖f z‖ := norm_le_norm_sub_add _ _
    _ ≤ ε+Mt51a.maxModulus f r :=
      add_le_add (hm z hz.le).le (norm_le_maxModulus_of_sphere hf.continuous hz)
    _ = _ := add_comm _ _

theorem eventually_strict_cap {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r C D : ℝ} (hr : 0<r) (hCD : C<D) {n : ℕ}
    (hn : Mt51a.IsMax f r n)
    (hcap : Mt51a.maxModulus f r ≤ C*Mt51a.maxTerm f r) :
    ∀ᶠ m in atTop, n<m ∧
      Mt51a.maxModulus (fun z => (taylor f m).eval z) r ≤
        D*Mt51a.maxTerm (fun z => (taylor f m).eval z) r := by
  have hμ : 0<Mt51a.maxTerm f r := by
    rw [Mt51a.maxTerm_eq_of_isMax hn]
    exact Mt51a.term_pos hr hn.1
  have hε : 0<(D-C)*Mt51a.maxTerm f r := mul_pos (sub_pos.mpr hCD) hμ
  filter_upwards [eventually_maxModulus_le hf hr hε,eventually_gt_atTop n] with m hm hnm
  refine ⟨hnm,?_⟩
  rw [maxTerm_taylor hr.le hn hnm]
  nlinarith

end Erdos513.MixedTaylorTruncation
