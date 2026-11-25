/-
Genuine joint Fréchet derivatives of the six theta jets. The source
theta expression is from Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
-/
import Erdos513.ThetaJointJets
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

namespace Erdos513.ThetaJointAnalytic

open Set Complex ThetaJointJets
open scoped BigOperators Topology

noncomputable section

abbrev Joint := ℂ × ℂ

def complexPolynomial (kind : Kind) (n : ℕ) (z : ℂ) : ℂ :=
  match kind with
  | .Sy | .Swy => ThetaAngularJets.firstComplex n z
  | .Syy => ThetaAngularJets.secondComplex n z
  | _ => Theta.oddCosineComplex n z

def cterm (kind : Kind) (n : ℕ) (p : Joint) : ℂ :=
  (curvatureCoeff kind n:ℂ)*p.1^(Theta.triangular n-degreeLoss kind)*complexPolynomial kind n p.2

def cfull (kind : Kind) (p : Joint) : ℂ := ∑' n : ℕ, cterm kind n p

theorem complexPolynomial_ofReal (kind : Kind) (n : ℕ) (y : ℝ) :
    complexPolynomial kind n (y:ℂ) = (ThetaAngularJets.polynomial (angularOrder kind) n y:ℂ) := by
  cases kind <;> simp [complexPolynomial,angularOrder,ThetaAngularJets.polynomial]

theorem cfull_ofReal (kind : Kind) (w : ℂ) (y : ℝ) :
    cfull kind (w,(y:ℂ)) = full kind w y := by
  simp only [cfull,full,cterm,term,complexPolynomial_ofReal]

def jointDerivative (a b : ℂ) : Joint →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ+b • ContinuousLinearMap.snd ℂ ℂ ℂ

@[simp] theorem jointDerivative_apply (a b : ℂ) (p : Joint) :
    jointDerivative a b p = a*p.1+b*p.2 := by
  simp [jointDerivative]

theorem norm_jointDerivative_le (a b : ℂ) : ‖jointDerivative a b‖ ≤ ‖a‖+‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [jointDerivative_apply]
  calc
    _ ≤ ‖a*p.1‖+‖b*p.2‖ := norm_add_le _ _
    _ ≤ ‖a‖*‖p‖+‖b‖*‖p‖ := by
      simp only [norm_mul]
      gcongr
      · exact norm_fst_le p
      · exact norm_snd_le p
    _ = (‖a‖+‖b‖)*‖p‖ := by ring

theorem degreeLoss_le_two (kind : Kind) : degreeLoss kind ≤ 2 := by cases kind <;> decide

theorem curvatureCoeff_le_four_pow (kind : Kind) (n : ℕ) : curvatureCoeff kind n ≤ 4^n := by
  have ht : Theta.triangular n ≤ 2^n := Nat.choose_succ_le_two_pow n 2
  have ht4 : Theta.triangular n ≤ 4^n := ht.trans (by gcongr <;> norm_num)
  have hs : Theta.triangular n*(Theta.triangular n-1) ≤ 4^n := by
    calc
      _ ≤ (2^n)*(2^n) := Nat.mul_le_mul ht ((Nat.sub_le _ _).trans ht)
      _ = _ := by rw [← mul_pow]; norm_num
  have ho : 1 ≤ 4^n := by
    have hp : 0 < (4:ℕ)^n := by positivity
    omega
  cases kind <;> simp only [curvatureCoeff] <;> assumption

theorem norm_complexPolynomial_le (kind : Kind) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖complexPolynomial kind n z‖ ≤ 2*(15:ℝ)^n := by
  have h0 : ‖Theta.oddCosineComplex n z‖ ≤ 2*(15:ℝ)^n := by
    have h := Theta.norm_oddCosineComplex_le (by norm_num : (0:ℝ) ≤ 2) hz n
    norm_num at h
    have hp : (11:ℝ)^n ≤ (15:ℝ)^n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    exact h.trans (by nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 15) n])
  have h1 : ‖ThetaAngularJets.firstComplex n z‖ ≤ 2*(15:ℝ)^n := by
    have h := ThetaAngularJets.norm_firstComplex_le (by norm_num : (0:ℝ) ≤ 2) hz n
    norm_num at h
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 15) n]
  have h2 : ‖ThetaAngularJets.secondComplex n z‖ ≤ 2*(15:ℝ)^n := by
    have h := ThetaAngularJets.norm_secondComplex_le (by norm_num : (0:ℝ) ≤ 2) hz n
    norm_num at h
    exact h
  cases kind <;> simp only [complexPolynomial] <;> assumption

def majorant (n : ℕ) : ℝ := 100*((3/10:ℝ)^Theta.triangular n*(60:ℝ)^n)

theorem summable_majorant : Summable majorant :=
  (Theta.summable_gaussian_weight (3/10) 60 (by norm_num) (by norm_num) (by norm_num)).mul_left 100

theorem norm_cterm_le (kind : Kind) (n : ℕ) {p : Joint}
    (hw : ‖p.1‖ ≤ 3/10) (hz : ‖p.2‖ ≤ 2) : ‖cterm kind n p‖ ≤ majorant n := by
  have hc : (curvatureCoeff kind n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast curvatureCoeff_le_four_pow kind n
  have hp : (3/10:ℝ)^(Theta.triangular n-degreeLoss kind) ≤
      (100/9:ℝ)*(3/10:ℝ)^Theta.triangular n := by
    have hexp : Theta.triangular n ≤ (Theta.triangular n-degreeLoss kind)+2 := by
      have h := degreeLoss_le_two kind
      omega
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num : (3/10:ℝ) ≤ 1) hexp
    rw [pow_add] at h
    norm_num at h
    linarith
  have hpow : ‖p.1‖^(Theta.triangular n-degreeLoss kind) ≤
      (100/9:ℝ)*(3/10:ℝ)^Theta.triangular n :=
    (pow_le_pow_left₀ (norm_nonneg _) hw _).trans hp
  rw [cterm,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (4:ℝ)^n*((100/9)*(3/10:ℝ)^Theta.triangular n)*(2*(15:ℝ)^n) := by
      exact mul_le_mul (mul_le_mul hc hpow (by positivity) (by positivity))
        (norm_complexPolynomial_le kind n hz) (norm_nonneg _) (by positivity)
    _ = (200/9:ℝ)*(3/10:ℝ)^Theta.triangular n*(60:ℝ)^n := by
      rw [show (60:ℝ)=4*15 by norm_num,mul_pow]
      ring
    _ ≤ majorant n := by
      unfold majorant
      have hn : 0 ≤ (3/10:ℝ)^Theta.triangular n*(60:ℝ)^n := by positivity
      nlinarith

def domain : Set Joint := Metric.ball (0:ℂ) (3/10) ×ˢ Metric.ball (0:ℂ) 2

theorem domain_open : IsOpen domain := Metric.isOpen_ball.prod Metric.isOpen_ball

theorem domain_preconnected : IsPreconnected domain :=
  ((convex_ball (0:ℂ) (3/10)).prod (convex_ball (0:ℂ) 2)).isPreconnected

theorem norm_cterm_le_of_mem (kind : Kind) (n : ℕ) {p : Joint} (hp : p ∈ domain) :
    ‖cterm kind n p‖ ≤ majorant n := by
  apply norm_cterm_le
  · exact (by simpa only [Metric.mem_ball,dist_zero_right] using hp.1 : ‖p.1‖ < 3/10).le
  · exact (by simpa only [Metric.mem_ball,dist_zero_right] using hp.2 : ‖p.2‖ < 2).le

theorem summable_cterm (kind : Kind) {p : Joint} (hp : p ∈ domain) : Summable (fun n => cterm kind n p) :=
  summable_majorant.of_norm_bounded (fun n => norm_cterm_le_of_mem kind n hp)

theorem full_S_eq_innerSeries (q t y : ℝ) :
    full .S ((q:ℂ)*Theta.arc t) y = Theta.innerSeries q t y := by
  rw [← Theta.curvatureSeries_eq_innerSeries]
  simp only [full,term,curvatureCoeff,degreeLoss,angularOrder,ThetaAngularJets.polynomial,
    Nat.sub_zero,Nat.cast_one,one_mul,ite_true,Theta.curvatureSeries]

theorem cterm_hasFDerivAt_S (n : ℕ) (p : Joint) :
    HasFDerivAt (cterm .S n) (jointDerivative (cterm .Sw n p) (cterm .Sy n p)) p := by
  have hw := (hasDerivAt_pow (Theta.triangular n) p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜:=ℂ))
  have hz := (ThetaAngularJets.oddCosine_hasDerivAt n p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜:=ℂ))
  convert! hw.mul hz using 1
  · funext q
    simp [cterm,curvatureCoeff,degreeLoss,complexPolynomial]
  · apply ContinuousLinearMap.ext
    intro q
    simp [cterm,curvatureCoeff,degreeLoss,complexPolynomial,jointDerivative]
    ring

theorem cterm_hasFDerivAt_Sw (n : ℕ) (p : Joint) :
    HasFDerivAt (cterm .Sw n) (jointDerivative (cterm .Sww n p) (cterm .Swy n p)) p := by
  have hw := ((hasDerivAt_pow (Theta.triangular n-1) p.1).comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜:=ℂ))).const_mul (Theta.triangular n:ℂ)
  have hz := (ThetaAngularJets.oddCosine_hasDerivAt n p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜:=ℂ))
  convert! hw.mul hz using 1
  · apply ContinuousLinearMap.ext
    intro q
    simp [cterm,curvatureCoeff,degreeLoss,complexPolynomial,jointDerivative,Nat.sub_sub]
    ring

theorem cterm_hasFDerivAt_Sy (n : ℕ) (p : Joint) :
    HasFDerivAt (cterm .Sy n) (jointDerivative (cterm .Swy n p) (cterm .Syy n p)) p := by
  have hw := (hasDerivAt_pow (Theta.triangular n) p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜:=ℂ))
  have hz := (ThetaAngularJets.first_hasDerivAt n p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜:=ℂ))
  convert! hw.mul hz using 1
  · funext q
    simp [cterm,curvatureCoeff,degreeLoss,complexPolynomial]
  · apply ContinuousLinearMap.ext
    intro q
    simp [cterm,curvatureCoeff,degreeLoss,complexPolynomial,jointDerivative]
    ring

theorem norm_jointDerivative_terms_le (ka kb : Kind) (n : ℕ) {p : Joint}
    (hp : p ∈ domain) :
    ‖jointDerivative (cterm ka n p) (cterm kb n p)‖ ≤ 2*majorant n := by
  calc
    _ ≤ ‖cterm ka n p‖+‖cterm kb n p‖ := norm_jointDerivative_le _ _
    _ ≤ majorant n+majorant n := add_le_add (norm_cterm_le_of_mem ka n hp)
      (norm_cterm_le_of_mem kb n hp)
    _ = _ := by ring

theorem summable_jointDerivative (ka kb : Kind) {p : Joint} (hp : p ∈ domain) :
    Summable (fun n => jointDerivative (cterm ka n p) (cterm kb n p)) :=
  (summable_majorant.mul_left 2).of_norm_bounded
    (fun n => norm_jointDerivative_terms_le ka kb n hp)

theorem tsum_jointDerivative (ka kb : Kind) {p : Joint} (hp : p ∈ domain) :
    (∑' n, jointDerivative (cterm ka n p) (cterm kb n p)) =
      jointDerivative (cfull ka p) (cfull kb p) := by
  apply ContinuousLinearMap.ext
  intro q
  rw [tsum_apply (summable_jointDerivative ka kb hp) q]
  simp only [jointDerivative_apply]
  rw [((summable_cterm ka hp).mul_right q.1).tsum_add
    ((summable_cterm kb hp).mul_right q.2)]
  simp only [tsum_mul_right,cfull]

theorem hasFDerivAt_cfull_of_terms (kind ka kb : Kind)
    (hf : ∀ n p, HasFDerivAt (cterm kind n)
      (jointDerivative (cterm ka n p) (cterm kb n p)) p)
    {p : Joint} (hp : p ∈ domain) :
    HasFDerivAt (cfull kind) (jointDerivative (cfull ka p) (cfull kb p)) p := by
  have h := hasFDerivAt_tsum_of_isPreconnected (summable_majorant.mul_left 2)
    domain_open domain_preconnected (fun n x _ => hf n x)
    (fun n x hx => norm_jointDerivative_terms_le ka kb n hx)
    hp (summable_cterm kind hp) hp
  rw [tsum_jointDerivative ka kb hp] at h
  exact h

/-- The theta sum is jointly holomorphic in its curvature and angular arguments
on a complex neighborhood of the complete source parameter box. -/
theorem hasFDerivAt_cfull_S {p : Joint} (hp : p ∈ domain) :
    HasFDerivAt (cfull .S) (jointDerivative (cfull .Sw p) (cfull .Sy p)) p :=
  hasFDerivAt_cfull_of_terms .S .Sw .Sy cterm_hasFDerivAt_S hp

/-- Differentiating the curvature jet produces the two actual second jets. -/
theorem hasFDerivAt_cfull_Sw {p : Joint} (hp : p ∈ domain) :
    HasFDerivAt (cfull .Sw) (jointDerivative (cfull .Sww p) (cfull .Swy p)) p :=
  hasFDerivAt_cfull_of_terms .Sw .Sww .Swy cterm_hasFDerivAt_Sw hp

/-- Differentiating the angular jet produces the mixed and second angular jets. -/
theorem hasFDerivAt_cfull_Sy {p : Joint} (hp : p ∈ domain) :
    HasFDerivAt (cfull .Sy) (jointDerivative (cfull .Swy p) (cfull .Syy p)) p :=
  hasFDerivAt_cfull_of_terms .Sy .Swy .Syy cterm_hasFDerivAt_Sy hp

theorem mem_domain_ofReal {w : ℂ} {y : ℝ} (hw : ‖w‖ < 3/10) (hy : |y| < 2) :
    (w,(y:ℂ)) ∈ domain := by
  constructor
  · simpa only [Metric.mem_ball,dist_zero_right] using hw
  · simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hy

end
end Erdos513.ThetaJointAnalytic
