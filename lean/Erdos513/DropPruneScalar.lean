/- Scalar inequalities behind the known-test prune of Section 10: the
quadratic part of the three Table D model norms, the square-root tangent
identity, and the resulting pointwise majorant of a two-component sample.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10 (tex 570-575). Reused Lean foundations:
Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropPruneBasic

namespace Erdos513.DropPrune
open SurrogateDModels SurrogateNorms
noncomputable section

/-- `N=2+X²+Y²`: the real pairing lower bound and the mean square of the test. -/
def knownN (X Y : ℝ) : ℝ := 2+X^2+Y^2
/-- `M=(2+X)²+Y²`: the pointwise upper bound of the squared test norm. -/
def knownM (X Y : ℝ) : ℝ := (2+X)^2+Y^2
/-- `V=2(1+2X²+2Xc)`: the variance of the squared test norm, `c=cos(πt)`. -/
def knownV (X c : ℝ) : ℝ := 2*(1+2*X^2+2*X*c)
/-- The paper's bound of the angular test mean (tex 571-574):
`√N-V/(2√N(√M+√N)²)-η(2+X²)Y²/M^{3/2}`. -/
def knownBound (η X Y c : ℝ) : ℝ :=
  Real.sqrt (knownN X Y)-
    knownV X c/(2*Real.sqrt (knownN X Y)*(Real.sqrt (knownM X Y)+Real.sqrt (knownN X Y))^2)-
    η*(2+X^2)*Y^2/(knownM X Y*Real.sqrt (knownM X Y))

theorem knownN_pos (X Y : ℝ) : 0<knownN X Y := by
  unfold knownN
  positivity

theorem knownM_pos {X : ℝ} (hX : 0≤X) (Y : ℝ) : 0<knownM X Y := by
  unfold knownM
  positivity

/-- Each model norm is at most the Euclidean norm minus its quadratic
correction with weight `η` (the `ζ` term of the extra norm is dropped). -/
theorem sampleNorm_complex_le (m : Model) (z : Fin 2 → ℂ) :
    (sampleNorm m).complex z≤Real.sqrt (‖z 0‖^2+‖z 1‖^2)-
      (eta m:ℝ)*(‖z 0‖^2*‖z 1‖^2)/(Real.sqrt (‖z 0‖^2+‖z 1‖^2))^3 := by
  have he : euclidean z=Real.sqrt (‖z 0‖^2+‖z 1‖^2) := by
    simp only [euclidean,Fin.sum_univ_two]
  cases m
  · have e : ((eta .order2:ℚ):ℝ)=0 := by norm_num [eta]
    refine le_of_eq ?_
    change complexSurrogate completeKernel 0 z=_
    rw [completeGraph_two_formula,he,e]
  · have e : ((eta .orders3to5:ℚ):ℝ)=1/5 := by norm_num [eta]
    refine le_of_eq ?_
    change complexSurrogate completeKernel (1/5) z=_
    rw [completeGraph_two_formula,he,e]
  · have e : ((eta .order6up:ℚ):ℝ)=1/4 := by norm_num [eta]
    change complexExtra z≤_
    rw [complexExtra_formula,e]
    have h : 0≤15*(‖z 0‖^2*‖z 1‖^2)^2/(64*(Real.sqrt (‖z 0‖^2+‖z 1‖^2))^7) := by positivity
    have e2 : (1/4:ℝ)*(‖z 0‖^2*‖z 1‖^2)/(Real.sqrt (‖z 0‖^2+‖z 1‖^2))^3=
        ‖z 0‖^2*‖z 1‖^2/(4*(Real.sqrt (‖z 0‖^2+‖z 1‖^2))^3) := by ring
    rw [e2]
    linarith

/-- Square-root tangent identity with the remainder bounded through `S≤M`. -/
theorem sqrt_tangent_le {S N M : ℝ} (hS : 0≤S) (hN : 0<N) (hSM : S≤M) :
    Real.sqrt S≤Real.sqrt N+(S-N)/(2*Real.sqrt N)-
      (S-N)^2/(2*Real.sqrt N*(Real.sqrt M+Real.sqrt N)^2) := by
  have hs0 : 0≤Real.sqrt S := Real.sqrt_nonneg S
  have hn0 : 0<Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsμ : Real.sqrt S≤Real.sqrt M := Real.sqrt_le_sqrt hSM
  have hS2 : S=Real.sqrt S^2 := (Real.sq_sqrt hS).symm
  have hN2 : N=Real.sqrt N^2 := (Real.sq_sqrt hN.le).symm
  generalize Real.sqrt S=s at hs0 hsμ hS2 ⊢
  generalize Real.sqrt N=n at hn0 hN2 ⊢
  generalize Real.sqrt M=μ at hsμ ⊢
  subst hS2 hN2
  have hμ0 : 0≤μ := hs0.trans hsμ
  have hD : 0<2*n*(μ+n)^2 := by positivity
  have key : (s^2-n^2)^2/(2*n*(μ+n)^2)≤(s-n)^2/(2*n) := by
    rw [div_le_div_iff₀ hD (by positivity)]
    have h1 : (s+n)^2≤(μ+n)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : 0≤(s-n)^2*(2*n) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hid : (s^2-n^2)/(2*n)-(s-n)^2/(2*n)=s-n := by
    rw [←sub_div,div_eq_iff (by positivity)]
    ring
  linarith

/-- The quadratic correction only gets smaller when `S^{3/2}` is replaced by
the upper bound `M^{3/2}`. -/
theorem correction_le {η g Y M : ℝ} (hη : 0≤η) (hg : 0≤g) (hM : g+Y^2≤M) :
    η*g*Y^2/(M*Real.sqrt M)≤η*(g*Y^2)/(Real.sqrt (g+Y^2))^3 := by
  have hS0 : 0≤g+Y^2 := add_nonneg hg (sq_nonneg Y)
  rcases eq_or_lt_of_le hS0 with h0|hpos
  · have hg0 : g=0 := by nlinarith [sq_nonneg Y]
    rw [hg0]
    simp
  · have hs : 0<Real.sqrt (g+Y^2) := Real.sqrt_pos.mpr hpos
    have hMpos : 0<M := hpos.trans_le hM
    have hle : (Real.sqrt (g+Y^2))^3≤M*Real.sqrt M := by
      have h1 : Real.sqrt (g+Y^2)≤Real.sqrt M := Real.sqrt_le_sqrt hM
      have h2 : (Real.sqrt M)^3=M*Real.sqrt M := by
        rw [pow_succ,Real.sq_sqrt hMpos.le]
      rw [←h2]
      exact pow_le_pow_left₀ hs.le h1 3
    rw [show η*g*Y^2=η*(g*Y^2) by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg hη (mul_nonneg hg (sq_nonneg Y)))
      (pow_pos hs 3) hle

/-- Pointwise majorant of the model norm of a sample whose first component is
bounded by `2+X` and whose second component has modulus `Y`. It is a quadratic
polynomial in `‖z 0‖²`. -/
theorem pointwise_le (m : Model) {X Y : ℝ} (z : Fin 2 → ℂ)
    (hz0 : ‖z 0‖≤2+X) (hz1 : ‖z 1‖=Y) :
    (sampleNorm m).complex z≤
      Real.sqrt (knownN X Y)+(‖z 0‖^2-(2+X^2))/(2*Real.sqrt (knownN X Y))-
      (‖z 0‖^2-(2+X^2))^2/
        (2*Real.sqrt (knownN X Y)*(Real.sqrt (knownM X Y)+Real.sqrt (knownN X Y))^2)-
      (eta m:ℝ)*‖z 0‖^2*Y^2/(knownM X Y*Real.sqrt (knownM X Y)) := by
  have h := sampleNorm_complex_le m z
  rw [hz1] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg (z 0)) hz0 2
  have hg0 : 0≤‖z 0‖^2 := sq_nonneg _
  generalize ‖z 0‖^2=g at h h2 hg0 ⊢
  have hgM : g+Y^2≤knownM X Y := by
    unfold knownM
    linarith
  have ht := sqrt_tangent_le (add_nonneg hg0 (sq_nonneg Y)) (knownN_pos X Y) hgM
  rw [show g+Y^2-knownN X Y=g-(2+X^2) by unfold knownN; ring] at ht
  have hc := correction_le (eta_nonneg m) hg0 hgM
  linarith

/-- The majorant of `pointwise_le` as an explicit quadratic in `g=‖z 0‖²`. -/
def domC0 (X n μ : ℝ) : ℝ := n-(2+X^2)/(2*n)-(2+X^2)^2/(2*n*(μ+n)^2)
def domC1 (η X Y M n μ : ℝ) : ℝ := 1/(2*n)+2*(2+X^2)/(2*n*(μ+n)^2)-η*Y^2/(M*μ)
def domC2 (n μ : ℝ) : ℝ := -(1/(2*n*(μ+n)^2))

theorem dominating_eq (η X Y M n μ g : ℝ) :
    n+(g-(2+X^2))/(2*n)-(g-(2+X^2))^2/(2*n*(μ+n)^2)-η*g*Y^2/(M*μ)=
      domC0 X n μ+domC1 η X Y M n μ*g+domC2 n μ*g^2 := by
  unfold domC0 domC1 domC2
  ring

/-- Inserting the second and fourth moments of `|X+z+ξz²|` gives the paper's bound. -/
theorem dominating_mean (η X Y M n μ c : ℝ) :
    domC0 X n μ+domC1 η X Y M n μ*(X^2+1+1)+
      domC2 n μ*(X^4+4*X^2+(4*X^2+1+4*X*c)+4+1)=
    n-2*(1+2*X^2+2*X*c)/(2*n*(μ+n)^2)-η*(2+X^2)*Y^2/(M*μ) := by
  unfold domC0 domC1 domC2
  ring

end
end Erdos513.DropPrune
