/-
Actual reflected-profile pairing underlying Table A1. The real lower
expression in ArithmeticA1 is bounded by the genuine profile cap: coefficient
majorants, positive weighted moments and the infinite tail are all discharged.
Section11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.ArithmeticRowsAlgebra
import Erdos513.CurvatureSymmetricSeries

namespace Erdos513.ArithmeticA1Analytic

open ArithmeticRows ArithmeticRowsAlgebra ArithmeticA1
open CurvatureProfiles CurvatureSymmetric CurvatureSymmetricSeries CurvaturePairProducts
open scoped BigOperators

noncomputable section

theorem average_truncation (rows : List Row) (hr : ∀ r ∈ rows,r.group=0)
    (w : Curvatures) (k : ℤ) (x : ℝ) (ξ : ℂ) :
    complexAverage rows (fun z => truncation w k x ξ z 6)=
      (moment rows 0 0+ξ*pair (moment rows 0) x 1)+
        ∑ i : Fin 5, (outwardMean w k (i.val+1)*ξ^(i.val+2))*pair (moment rows 0) x (i.val+2) := by
  have h := pair_laurentPolynomial rows hr
    (fun n => outwardMean w k n*ξ^(n+1)) x 6
  change complexAverage rows (fun z => truncation w k x ξ z 6)=_ at h
  rw [show (6:ℕ)=5+1 by omega,Finset.sum_range_succ'] at h
  simp only [outwardMean_zero,zero_add,pow_one,one_mul,Nat.add_assoc,Nat.reduceAdd] at h
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    (outwardMean w k (n+1)*ξ^(n+2))*pair (moment rows 0) x (n+2)) 5]
  rw [h]
  ring

theorem real_pair_lower {a D : ℂ} {b : ℝ} (hb : ‖a‖ ≤ b) :
    -b*‖D‖ ≤ (a*D).re := by
  have hr := (abs_le.mp (Complex.abs_re_le_norm (a*D))).1
  rw [norm_mul] at hr
  nlinarith [norm_nonneg D]

/-- Every valid A1 row list has its exact lower expression at most the
actual cap whenever its central curvature belongs to the stated phase. -/
theorem rowLower_le_cap {w : Curvatures} {R x t : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ cap) (k : ℤ)
    (hx : x ∈ Set.Icc 0 1) (hu : w (k-1)=(x:ℂ)*(chi t)^2)
    (rows : List Row) (hr : Valid rows) : rowLower rows x t ≤ cap := by
  have hxnorm : ‖w (k-1)‖=x := by
    rw [hu,norm_mul,norm_pow,norm_chi,one_pow,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  have hb (n : ℕ) (hn : 1 ≤ n) : ‖outwardMean w k n‖ ≤ rho x*pairCap^(n^2/4) :=
    outwardMean_pair_bound_of_cap hR hR1 hw hcap k hxnorm n hn
  let δ : ℝ := 2*rho x*pairCap^9/(1-pairCap^3)
  have ht (z : ℂ) (hz : ‖z‖=1) :
      ‖symmetric w k (chi t) z-truncation w k x (chi t) z 6‖ ≤ δ :=
    norm_symmetric_sub_truncation_six_le hR hR1 hw pairCap_pos.le pairCap_lt_one
      (Real.sqrt_nonneg _) k hb hx (norm_chi t) hz hu
  have hs (z : ℂ) (hz : ‖z‖=1) : ‖symmetric w k (chi t) z‖ ≤ cap := by
    have h := norm_virtualSymmetric_le hR hR1 hw hcap k 0 (norm_chi t) hz
    simpa [virtualSymmetric] using h
  have hp (z : ℂ) (hz : ‖z‖=1) : ‖truncation w k x (chi t) z 6‖ ≤ cap+δ := by
    calc
      _ = ‖symmetric w k (chi t) z-
          (symmetric w k (chi t) z-truncation w k x (chi t) z 6)‖ := by congr 1; ring
      _ ≤ ‖symmetric w k (chi t) z‖+
          ‖symmetric w k (chi t) z-truncation w k x (chi t) z 6‖ := norm_sub_le _ _
      _ ≤ cap+δ := add_le_add (hs z hz) (ht z hz)
  have havg := complexAverage_re_le rows hr.1
    (fun z => truncation w k x (chi t) z 6) hp
  rw [average_truncation rows hr.2] at havg
  have hRe (f : Fin 5 → ℂ) : (∑ i,f i).re=∑ i,(f i).re := by
    change (Complex.reAddGroupHom (∑ i,f i))=∑ i,Complex.reAddGroupHom (f i)
    exact map_sum Complex.reAddGroupHom f Finset.univ
  rw [Complex.add_re,hRe] at havg
  have hterm (i : Fin 5) :
      -(rho x*pairCap^((i.val+1)^2/4))*‖pair (moment rows 0) x (i.val+2)‖ ≤
        ((outwardMean w k (i.val+1)*(chi t)^(i.val+2))*
          pair (moment rows 0) x (i.val+2)).re := by
    apply real_pair_lower
    simpa only [norm_mul,norm_pow,norm_chi,one_pow,mul_one] using hb (i.val+1) (by omega)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => hterm i)
  have he : (∑ i : Fin 5,-(rho x*pairCap^((i.val+1)^2/4))*
      ‖pair (moment rows 0) x (i.val+2)‖)=
      -(rho x*(∑ i : Fin 5,pairCap^((i.val+1)^2/4)*
        ‖pair (moment rows 0) x (i.val+2)‖)) := by
    simp only [Finset.mul_sum,Finset.sum_neg_distrib,neg_mul,mul_assoc]
  rw [he] at hsum
  unfold rowLower lower
  simp only [Complex.add_re]
  dsimp [δ] at havg
  linarith

end
end Erdos513.ArithmeticA1Analytic
