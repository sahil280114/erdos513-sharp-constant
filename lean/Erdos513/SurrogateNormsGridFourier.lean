/-
Exact finite Fourier energy for the shifted angular grid. The injection
condition is precisely the no-aliasing condition implied by a grid size
larger than the frequency span. Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsFiniteGrid
import Erdos513.CyclicFourier
import Erdos513.FejerBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Erdos513.SurrogateGrid

open Set MeasureTheory Complex
open scoped BigOperators Topology Real

noncomputable section

variable {N : ℕ} [NeZero N]
variable {α ι : Type*} [Fintype α] [Fintype ι]

theorem sum_character_mul (r : ZMod N) :
    (∑ k : ZMod N, ZMod.stdAddChar (r*k))=if r=0 then (N:ℂ) else 0 := by
  classical
  split_ifs with hr
  · simp [hr,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hr)

def discretePolynomial (c : α → ℂ) (frequency : α → ZMod N) (k : ZMod N) : ℂ :=
  ∑ a, c a*ZMod.stdAddChar (frequency a*k)

theorem discretePolynomial_mul_star (c : α → ℂ) (frequency : α → ZMod N) (k : ZMod N) :
    discretePolynomial c frequency k*star (discretePolynomial c frequency k)=
      ∑ a, ∑ b, (c a*star (c b))*ZMod.stdAddChar ((frequency a-frequency b)*k) := by
  unfold discretePolynomial
  rw [star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,star_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  simp only [Complex.star_def]
  ring

/-- Discrete Parseval with arbitrary distinct frequencies and coefficients. -/
theorem discretePolynomial_energy (c : α → ℂ) (frequency : α → ZMod N)
    (hfreq : Function.Injective frequency) :
    (∑ k : ZMod N, ‖discretePolynomial c frequency k‖^2)=
      (N:ℝ)*∑ a, ‖c a‖^2 := by
  classical
  have h : (∑ k : ZMod N, discretePolynomial c frequency k*star (discretePolynomial c frequency k))=
      (N:ℂ)*∑ a, (Complex.normSq (c a):ℂ) := by
    simp only [discretePolynomial_mul_star]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s:=Finset.univ (α:=ZMod N)),← Finset.mul_sum,sum_character_mul]
    have he (a b : α) : frequency a-frequency b=0 ↔ a=b := by
      rw [sub_eq_zero,hfreq.eq_iff]
    simp_rw [he]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.star_def,Complex.mul_conj]
    ring
  simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

def gridStep (N : ℕ) : ℝ := 2*π/N

def frequencyPhase (h : ℝ) (n : ℤ) (t : ℝ) : ℂ := Fejer.character n (h*t)

theorem continuous_frequencyPhase (h : ℝ) (n : ℤ) : Continuous (frequencyPhase h n) :=
  (Fejer.continuous_character n).comp (continuous_const.mul continuous_id)

@[simp] theorem norm_frequencyPhase (h : ℝ) (n : ℤ) (t : ℝ) :
    ‖frequencyPhase h n t‖=1 := Fejer.norm_character _ _

@[simp] theorem frequencyPhase_zero (h : ℝ) (n : ℤ) : frequencyPhase h n 0=1 := by
  simp [frequencyPhase,Fejer.character]

theorem frequencyPhase_one (n : ℤ) :
    frequencyPhase (gridStep N) n 1=ZMod.stdAddChar (n:ZMod N) := by
  rw [ZMod.stdAddChar_coe]
  unfold frequencyPhase Fejer.character gridStep
  congr 1
  push_cast
  ring

theorem frequencyPhase_hasDerivAt (h : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (frequencyPhase h n)
      (((h:ℂ)*(n:ℂ)*I)*frequencyPhase h n t) t := by
  have hd := ((((hasDerivAt_id t).const_mul h).const_mul (n:ℝ)).ofReal_comp.mul_const I).cexp
  convert! hd using 1
  · funext s
    unfold frequencyPhase Fejer.character
    congr 1
    push_cast
    simp only [id_eq] <;> ring
  · unfold frequencyPhase Fejer.character
    push_cast
    simp only [id_eq,mul_one]
    ring

def shiftedGrid (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (t : ℝ) (p : ZMod N × ι) : ℂ :=
  ∑ a, c p.2 a*frequencyPhase (gridStep N) (frequency p.2 a) t*
    ZMod.stdAddChar ((frequency p.2 a:ZMod N)*p.1)

def shiftedGridD (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (t : ℝ) (p : ZMod N × ι) : ℂ :=
  ∑ a, (((gridStep N:ℝ):ℂ)*(frequency p.2 a:ℂ)*I)*
    (c p.2 a*frequencyPhase (gridStep N) (frequency p.2 a) t*
      ZMod.stdAddChar ((frequency p.2 a:ZMod N)*p.1))

def shiftedGridD2 (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (t : ℝ) (p : ZMod N × ι) : ℂ :=
  ∑ a, (-((gridStep N:ℝ):ℂ)^2*(frequency p.2 a:ℂ)^2)*
    (c p.2 a*frequencyPhase (gridStep N) (frequency p.2 a) t*
      ZMod.stdAddChar ((frequency p.2 a:ZMod N)*p.1))

theorem shiftedGrid_hasDerivAt (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (t : ℝ) (p : ZMod N × ι) :
    HasDerivAt (fun s => shiftedGrid (N:=N) c frequency s p) (shiftedGridD (N:=N) c frequency t p) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ =>
    ((frequencyPhase_hasDerivAt (gridStep N) (frequency p.2 a) t).const_mul (c p.2 a)).mul_const
      (ZMod.stdAddChar ((frequency p.2 a:ZMod N)*p.1)))
  convert! h using 1
  unfold shiftedGridD
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem shiftedGridD_hasDerivAt (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (t : ℝ) (p : ZMod N × ι) :
    HasDerivAt (fun s => shiftedGridD (N:=N) c frequency s p) (shiftedGridD2 (N:=N) c frequency t p) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ =>
    (((frequencyPhase_hasDerivAt (gridStep N) (frequency p.2 a) t).const_mul (c p.2 a)).mul_const
      (ZMod.stdAddChar ((frequency p.2 a:ZMod N)*p.1))).const_mul
      (((gridStep N:ℝ):ℂ)*(frequency p.2 a:ℂ)*I))
  convert! h using 1
  unfold shiftedGridD2
  apply Finset.sum_congr rfl
  intro a _
  linear_combination -(gridStep N:ℂ)^2*(frequency p.2 a:ℂ)^2*
    (c p.2 a*frequencyPhase (gridStep N) (frequency p.2 a) t*
      ZMod.stdAddChar ((frequency p.2 a:ZMod N)*p.1))*Complex.I_sq

theorem continuous_shiftedGridD2 (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (p : ZMod N × ι) : Continuous (fun t => shiftedGridD2 (N:=N) c frequency t p) := by
  unfold shiftedGridD2
  exact continuous_finsetSum _ (fun a _ => continuous_const.mul
    ((continuous_const.mul (continuous_frequencyPhase _ _)).mul continuous_const))

/-- Increasing the grid offset by one permutes the actual samples. -/
theorem shiftedGrid_closed (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (k : ZMod N) (i : ι) : shiftedGrid (N:=N) c frequency 1 (k,i)=shiftedGrid (N:=N) c frequency 0 (k+1,i) := by
  unfold shiftedGrid
  simp only [frequencyPhase_one,frequencyPhase_zero,mul_one]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_add,mul_one,AddChar.map_add_eq_mul]
  ring

def spectralEnergy (c : ι → α → ℂ) (frequency : ι → α → ℤ) : ℝ :=
  ∑ i, ∑ a, ‖c i a‖^2*(frequency i a:ℝ)^4

theorem spectralEnergy_nonneg (c : ι → α → ℂ) (frequency : ι → α → ℤ) :
    0 ≤ spectralEnergy c frequency := by
  unfold spectralEnergy
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => by positivity

theorem derivative_coefficient_norm_sq (h : ℝ) (n : ℤ) (c : ℂ) (t : ℝ) :
    ‖(-((h:ℂ)^2)*(n:ℂ)^2)*c*frequencyPhase h n t‖^2=h^4*‖c‖^2*(n:ℝ)^4 := by
  simp only [norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_intCast,norm_frequencyPhase,mul_one,mul_pow,sq_abs]
  ring

/-- Exact RMS energy of the actual second derivatives, for every offset. -/
theorem shiftedGridD2_energy (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (hfreq : ∀ i, Function.Injective (fun a => (frequency i a:ZMod N))) (t : ℝ) :
    (∑ p : ZMod N × ι, ‖shiftedGridD2 (N:=N) c frequency t p‖^2)=
      (N:ℝ)*(gridStep N)^4*spectralEnergy c frequency := by
  have hi (i : ι) : (∑ k : ZMod N, ‖shiftedGridD2 (N:=N) c frequency t (k,i)‖^2)=
      (N:ℝ)*(gridStep N)^4*∑ a, ‖c i a‖^2*(frequency i a:ℝ)^4 := by
    have hp := discretePolynomial_energy
      (fun a => (-((gridStep N:ℝ):ℂ)^2*(frequency i a:ℂ)^2)*c i a*
        frequencyPhase (gridStep N) (frequency i a) t)
      (fun a => (frequency i a:ZMod N)) (hfreq i)
    have he (k : ZMod N) : shiftedGridD2 (N:=N) c frequency t (k,i)=
        discretePolynomial
          (fun a => (-((gridStep N:ℝ):ℂ)^2*(frequency i a:ℂ)^2)*c i a*
            frequencyPhase (gridStep N) (frequency i a) t)
          (fun a => (frequency i a:ZMod N)) k := by
      unfold shiftedGridD2 discretePolynomial
      apply Finset.sum_congr rfl
      intro a _
      ring
    simp_rw [he,derivative_coefficient_norm_sq] at *
    rw [hp]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [hi]
  simp only [spectralEnergy,Finset.mul_sum]

theorem injective_mod_of_span (frequency : α → ℤ) (hinj : Function.Injective frequency)
    (lo hi : ℤ) (hb : ∀ a, lo ≤ frequency a ∧ frequency a ≤ hi) (hspan : hi-lo<(N:ℤ)) :
    Function.Injective (fun a => (frequency a:ZMod N)) := by
  intro a b hab
  apply hinj
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (frequency a) (frequency b) N).mp hab
  have he : (frequency b-frequency a).natAbs < (N:ℤ).natAbs := by
    have ha := hb a
    have hb' := hb b
    rw [Int.natAbs_natCast]
    omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd he
  omega

/-- The quadrature bound for the genuine finite Fourier samples. Its error is
exactly h²/12 times the square root of the fourth frequency moment. -/
theorem shiftedGrid_integral_bound (F : SurrogateNorms.MagnitudeNorm ι)
    (c : ι → α → ℂ) (frequency : ι → α → ℤ)
    (hfreq : ∀ i, Function.Injective (fun a => (frequency i a:ZMod N))) :
    (∫ t : ℝ in 0..1, mean F (WithLp.toLp 2 (shiftedGrid (N:=N) c frequency t))) ≤
      mean F (WithLp.toLp 2 (shiftedGrid (N:=N) c frequency 0))+
        (gridStep N)^2*Real.sqrt (spectralEnergy c frequency)/12 := by
  apply integral_closed_grid_le (σ:=Equiv.addRight (1:ZMod N)) F (shiftedGrid (N:=N) c frequency)
    (shiftedGridD (N:=N) c frequency) (shiftedGridD2 (N:=N) c frequency)
    (fun t _ p => shiftedGrid_hasDerivAt c frequency t p)
    (fun t _ p => shiftedGridD_hasDerivAt c frequency t p)
    (fun p => (continuous_shiftedGridD2 (N:=N) c frequency p).continuousOn)
    (by positivity)
  · intro t _
    rw [shiftedGridD2_energy c frequency hfreq t,ZMod.card,mul_pow,
      Real.sq_sqrt (spectralEnergy_nonneg c frequency)]
    ring_nf
    exact le_rfl
  · rw [ZMod.card]
    exact Nat.pos_of_ne_zero (NeZero.ne N)
  · intro k i
    exact shiftedGrid_closed c frequency k i

end
end Erdos513.SurrogateGrid
