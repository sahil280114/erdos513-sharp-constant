/- The actual scalar transport obstruction in Section 6 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
This connects Fourier inversion, two-component Bessel, the infinite weighted
tail, and the exact scalar certificate P. Prepared with AI assistance. -/
import Erdos513.PlateauWeightedTail
import Erdos513.PlateauRadialMonotonicity
import Erdos513.Certificates.PlateauP

namespace Erdos513.PlateauScalarTransport

open Complex PlateauFourier PlateauFourierExpansion PlateauWeightedTail
open PlateauTailEnergy PlateauSchur PlateauRadialMonotonicity
open scoped Real BigOperators
noncomputable section

def testPoint : ℂ := (3+4*I)/5
def testPhase : ℂ := (24-7*I)/25

theorem norm_testPoint : ‖testPoint‖=1 := by
  have h : ‖testPoint‖^2=1 := by
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [testPoint,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  nlinarith [norm_nonneg testPoint]

theorem norm_testPhase : ‖testPhase‖=1 := by
  have h : ‖testPhase‖^2=1 := by
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [testPhase,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  nlinarith [norm_nonneg testPhase]

theorem character_nat (n : ℕ) (θ : ℝ) :
    Fejer.character (n:ℤ) θ=(Fejer.character 1 θ)^n := by
  simp only [Fejer.character,Int.cast_natCast,Int.cast_one,one_mul,
    ← Complex.exp_nat_mul]
  congr 1
  ring

theorem character_testPoint : Fejer.character 1 testPoint.arg=testPoint := by
  have h := Complex.norm_mul_exp_arg_mul_I testPoint
  simpa [norm_testPoint,Fejer.character] using h

theorem initial_test_re (c u : ℝ) :
    (testPhase*(1+testPoint+(c:ℂ)*testPoint^2+(u:ℂ)*testPoint^3)).re=44/25-(4/5)*u := by
  norm_num [testPhase,testPoint,pow_succ,Complex.mul_re,Complex.mul_im,
    Complex.div_re,Complex.div_im]
  ring

theorem phased_tail_energy {H J : ℝ → ℂ} (hH : Continuous H) (hJ : Continuous J)
    {x c u : ℝ} (hcap : ∀ θ, ‖H θ‖^2+‖J θ‖^2 ≤ PlateauP.cap^2)
    (hc : TransportCoefficients H J x c u) (θ : ℝ) (s : Finset ℕ) :
    (∑ n ∈ s, ‖coeff H ((n:ℤ)+4)*Fejer.character ((n:ℤ)+4) θ‖^2) ≤
      PlateauTailEnergy.remainder PlateauP.cap x c u := by
  simpa only [norm_mul,Fejer.norm_character,mul_one] using tail_energy hH hJ hcap hc s

theorem actual_tail_expansion {G H J : ℝ → ℂ} (hG : Continuous G)
    (hH : Continuous H) (hJ : Continuous J) (hp : Function.Periodic G (2*π))
    (hn : ∀ k : ℤ, k<0 → coeff G k=0)
    {x c u : ℝ} (hx0 : 0 ≤ x) (hx1 : x<1)
    (hcap : ∀ θ, ‖H θ‖^2+‖J θ‖^2 ≤ PlateauP.cap^2)
    (hcG : InitialCoefficients G c u) (hcH : TransportCoefficients H J x c u)
    (ht : ∀ n : ℕ, coeff G ((n:ℤ)+4)=coeff H ((n:ℤ)+4)*(x:ℂ)^(n+3)) (θ : ℝ) :
    G θ=1+Fejer.character 1 θ+(c:ℂ)*(Fejer.character 1 θ)^2+
      (u:ℂ)*(Fejer.character 1 θ)^3+
      ∑' n, weightedTerm (fun n => coeff H ((n:ℤ)+4)*Fejer.character ((n:ℤ)+4) θ) x n := by
  have he := tail_energy hH hJ hcap hcH
  have hs := summable_weightedTerm hx0 hx1 he
  have hsg : Summable (fun n : ℕ => coeff G (n:ℤ)) := by
    apply (summable_nat_add_iff 4).mp
    convert hs using 1
    funext n
    simpa only [Nat.cast_add,Nat.cast_ofNat,weightedTerm] using ht n
  have hg := hasSum_nonnegative_fourier hG hp hn hsg θ
  rw [← hg.tsum_eq,← hg.summable.sum_add_tsum_nat_add 4]
  have htail : (fun n : ℕ => coeff G ((n+4:ℕ):ℤ)*Fejer.character ((n+4:ℕ):ℤ) θ)=
      fun n => weightedTerm (fun n => coeff H ((n:ℤ)+4)*Fejer.character ((n:ℤ)+4) θ) x n := by
    funext n
    simp only [Nat.cast_add,Nat.cast_ofNat,ht,weightedTerm]
    ring
  rw [htail]
  congr 1
  norm_num [Finset.sum_range_succ,hcG.zero,hcG.one,hcG.two,hcG.three]
  rw [show Fejer.character 2 θ=(Fejer.character 1 θ)^2 by simpa using character_nat 2 θ,
    show Fejer.character 3 θ=(Fejer.character 1 θ)^3 by simpa using character_nat 3 θ]

/-- The source scalar inequality at z=(3+4i)/5 is derived from the actual
bounded boundary value and the transported infinite tail. -/
theorem scalar_transport_bound {G H J : ℝ → ℂ} (hG : Continuous G)
    (hH : Continuous H) (hJ : Continuous J) (hp : Function.Periodic G (2*π))
    (hn : ∀ k : ℤ, k<0 → coeff G k=0)
    {x c u : ℝ} (hx0 : 0 ≤ x) (hx1 : x<1)
    (hcapG : ∀ θ, ‖G θ‖ ≤ PlateauP.cap)
    (hcap : ∀ θ, ‖H θ‖^2+‖J θ‖^2 ≤ PlateauP.cap^2)
    (hcG : InitialCoefficients G c u) (hcH : TransportCoefficients H J x c u)
    (ht : ∀ n : ℕ, coeff G ((n:ℤ)+4)=coeff H ((n:ℤ)+4)*(x:ℂ)^(n+3)) :
    PlateauP.linearTest u ≤ Real.sqrt
      (PlateauTailEnergy.remainder PlateauP.cap x c u*(x^6/(1-x^2))) := by
  let T := ∑' n, weightedTerm
    (fun n => coeff H ((n:ℤ)+4)*Fejer.character ((n:ℤ)+4) testPoint.arg) x n
  have hv := actual_tail_expansion hG hH hJ hp hn hx0 hx1 hcap hcG hcH ht testPoint.arg
  rw [character_testPoint] at hv
  have hr := congrArg (fun z : ℂ => (testPhase*z).re) hv
  rw [mul_add,Complex.add_re,initial_test_re] at hr
  have hgv : (testPhase*G testPoint.arg).re ≤ PlateauP.cap := by
    apply (Complex.re_le_norm _).trans
    simpa [norm_mul,norm_testPhase] using hcapG testPoint.arg
  have htv : -‖T‖ ≤ (testPhase*T).re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (testPhase*T))).1
    simpa only [norm_mul,norm_testPhase,one_mul] using h
  have hlinear : PlateauP.linearTest u ≤ ‖T‖ := by
    change (testPhase*G testPoint.arg).re=44/25-(4/5)*u+(testPhase*T).re at hr
    change (testPhase*G testPoint.arg).re ≤ 171/100 at hgv
    unfold PlateauP.linearTest
    linarith
  exact hlinear.trans (tsum_weighted_norm_le hx0 hx1 (phased_tail_energy hH hJ hcap hcH _))

/-- The complete scalar P exclusion now applies to actual capped boundary
functions and their transported Taylor/Fourier coefficients. Every numerical,
Schur, Parseval, infinite-tail and monotonicity premise is discharged here. -/
theorem x_gt_lower_of_boundary_profiles {G H J : ℝ → ℂ} (hG : Continuous G)
    (hH : Continuous H) (hJ : Continuous J) (hp : Function.Periodic G (2*π))
    (hn : ∀ k : ℤ, k<0 → coeff G k=0)
    {x c u : ℝ} (hx0 : 0<x) (hx1 : x<1)
    (hcapG : ∀ θ, ‖G θ‖ ≤ PlateauP.cap)
    (hcap : ∀ θ, ‖H θ‖^2+‖J θ‖^2 ≤ PlateauP.cap^2)
    (hcG : InitialCoefficients G c u) (hcH : TransportCoefficients H J x c u)
    (ht : ∀ n : ℕ, coeff G ((n:ℤ)+4)=coeff H ((n:ℤ)+4)*(x:ℂ)^(n+3))
    (hu : u ∈ Set.Icc (-1:ℝ) 1) : 41/100<x := by
  obtain ⟨hxi,hschur⟩ := schur_of_boundary_cap hG hcapG hcG
  have hc := PlateauParameterBounds.c_mem_certificate_domain hxi
  have hr := remainder_nonneg hH hJ hcap hcH
  have ht0 := scalar_transport_bound hG hH hJ hp hn hx0.le hx1 hcapG hcap hcG hcH ht
  by_contra hnlt
  have hxl : x ≤ (41/100:ℝ) := le_of_not_gt hnlt
  have hp : x^2 ≤ PlateauP.cutoff :=
    (sq_le_sq₀ hx0.le (by norm_num)).mpr hxl
  have hx2 := sq_pos_of_pos hx0
  have her : 0 ≤ energy (x^2) c u := by simpa only [energy_at_square] using hr
  have hm := energy_le_cutoff (u:=u) hx2 hp hxi
  have hb := tail_square_le_cutoff hx2 hp hxi her
  rw [energy_at_square,show (x^2)^3=x^6 by ring] at hb
  exact Certificates.PlateauP.square_root_inequalities_impossible c u hc hu hxi hschur
    (her.trans hm) (ht0.trans (Real.sqrt_le_sqrt hb))

end
end Erdos513.PlateauScalarTransport
