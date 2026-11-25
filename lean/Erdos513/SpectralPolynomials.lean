/-
The angular and frequency polynomials in Section12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
These definitions are shared by the finite certificate and infinite series.
New formalization prepared with AI assistance.
-/
import Erdos513.ThetaTrigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Bounds

namespace Erdos513.SpectralPolynomials

open scoped BigOperators

noncomputable section

def oddSine : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => 4*y-1
  | n+2, y => (4*y-2)*oddSine (n+1) y - oddSine n y

def frequencyCos : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, X => 2*X-1
  | n+2, X => 2*X*frequencyCos (n+1) X - frequencyCos n X

def frequencySin : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, X => 2*X+1
  | n+2, X => 2*X*frequencySin (n+1) X - frequencySin n X

def chebyshev : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, X => X
  | n+2, X => 2*X*chebyshev (n+1) X - chebyshev n X

def pCoeff (n : ℕ) (X : ℝ) : ℝ :=
  ∑ r ∈ Finset.range n, (n-r : ℕ) * frequencyCos r X

def sCoeff (n : ℕ) (X : ℝ) : ℝ :=
  ∑ r ∈ Finset.range n, (n-r : ℕ) * frequencySin r X

def kCoeff (n : ℕ) (X : ℝ) : ℝ :=
  (∑ r ∈ Finset.range n, ((n-r).choose 2 : ℝ)) +
  ∑ r ∈ Finset.range n, ∑ s ∈ Finset.Ico (r+1) n,
    (n-r : ℕ) * (n-s : ℕ) * chebyshev (s-r) X

def cosTerm (n : ℕ) (y : ℝ) : ℝ := Real.sqrt y * Theta.oddCosine n y

def sinTerm (n : ℕ) (y : ℝ) : ℝ := Real.sqrt (1-y) * oddSine n y

theorem sin_add_sub_recurrence (a b : ℝ) :
    Real.sin (a+b) = 2 * Real.sin a * Real.cos b - Real.sin (a-b) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

theorem sin_odd (n : ℕ) (x : ℝ) :
    Real.sin ((2*(n:ℝ)+1)*x) = Real.sin x * oddSine n (Real.cos x^2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [oddSine]
  | one =>
      norm_num [oddSine]
      rw [Real.sin_three_mul]
      have h := congrArg (fun z : ℝ => Real.sin x * z) (Real.sin_sq_add_cos_sq x)
      nlinarith
  | more n h0 h1 =>
      have hrec := sin_add_sub_recurrence ((2*((n:ℝ)+1)+1)*x) (2*x)
      have ha : (2*((n:ℝ)+1)+1)*x+2*x = (2*((n:ℝ)+2)+1)*x := by ring
      have hb : (2*((n:ℝ)+1)+1)*x-2*x = (2*(n:ℝ)+1)*x := by ring
      rw [ha, hb, Real.cos_two_mul, h0] at hrec
      push_cast at h1 ⊢
      rw [h1] at hrec
      rw [oddSine]
      nlinarith [hrec]

theorem chebyshev_cos (n : ℕ) (x : ℝ) :
    chebyshev n (Real.cos x) = Real.cos ((n:ℝ)*x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebyshev]
  | one => simp [chebyshev]
  | more n h0 h1 =>
      have hrec := Theta.cos_add_sub_recurrence (((n:ℝ)+1)*x) x
      have ha : ((n:ℝ)+1)*x+x = ((n:ℝ)+2)*x := by ring
      have hb : ((n:ℝ)+1)*x-x = (n:ℝ)*x := by ring
      rw [ha,hb] at hrec
      simp only [chebyshev, h0, h1]
      push_cast
      nlinarith [hrec]

theorem abs_chebyshev_le_one (n : ℕ) {X : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) :
    |chebyshev n X| ≤ 1 := by
  rw [← Real.cos_arccos hX.1 hX.2, chebyshev_cos]
  exact Real.abs_cos_le_one _

theorem frequencyCos_add (n : ℕ) (X : ℝ) :
    frequencyCos (n+1) X + frequencyCos n X = 2 * chebyshev (n+1) X := by
  induction n using Nat.twoStepInduction with
  | zero => simp [frequencyCos,chebyshev]
  | one => simp [frequencyCos,chebyshev]; ring
  | more n h0 h1 =>
      change (2*X*frequencyCos (n+2) X-frequencyCos (n+1) X) + frequencyCos (n+2) X =
        2*(2*X*chebyshev (n+2) X-chebyshev (n+1) X)
      have hc : frequencyCos (n+2) X = 2*X*frequencyCos (n+1) X-frequencyCos n X := rfl
      simp only [Nat.add_assoc, Nat.reduceAdd] at h1
      linear_combination 2*X*h1+hc-h0

theorem frequencySin_sub (n : ℕ) (X : ℝ) :
    frequencySin (n+1) X - frequencySin n X = 2 * chebyshev (n+1) X := by
  induction n using Nat.twoStepInduction with
  | zero => simp [frequencySin,chebyshev]
  | one => simp [frequencySin,chebyshev]; ring
  | more n h0 h1 =>
      change (2*X*frequencySin (n+2) X-frequencySin (n+1) X) - frequencySin (n+2) X =
        2*(2*X*chebyshev (n+2) X-chebyshev (n+1) X)
      have hc : frequencySin (n+2) X = 2*X*frequencySin (n+1) X-frequencySin n X := rfl
      simp only [Nat.add_assoc, Nat.reduceAdd] at h1
      linear_combination 2*X*h1-hc-h0

theorem abs_frequencyCos_le (n : ℕ) {X : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) :
    |frequencyCos n X| ≤ 2*(n:ℝ)+1 := by
  induction n with
  | zero => norm_num [frequencyCos]
  | succ n ih =>
      have heq : frequencyCos (n+1) X = 2*chebyshev (n+1) X-frequencyCos n X := by
        linarith [frequencyCos_add n X]
      rw [heq]
      have ht := abs_chebyshev_le_one (n+1) hX
      have ha : |2*chebyshev (n+1) X-frequencyCos n X| ≤
          |2*chebyshev (n+1) X|+|frequencyCos n X| :=
        by simpa only [Real.norm_eq_abs] using norm_sub_le (2*chebyshev (n+1) X) (frequencyCos n X)
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
      push_cast
      linarith

theorem abs_frequencySin_le (n : ℕ) {X : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) :
    |frequencySin n X| ≤ 2*(n:ℝ)+1 := by
  induction n with
  | zero => norm_num [frequencySin]
  | succ n ih =>
      have heq : frequencySin (n+1) X = 2*chebyshev (n+1) X+frequencySin n X := by
        linarith [frequencySin_sub n X]
      rw [heq]
      have ht := abs_chebyshev_le_one (n+1) hX
      have ha := abs_add_le (2*chebyshev (n+1) X) (frequencySin n X)
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
      push_cast
      linarith

theorem cosTerm_eq_cos (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    cosTerm n y = Real.cos ((2*(n:ℝ)+1)*Real.arccos (Real.sqrt y)) := by
  have hs0 := Real.sqrt_nonneg y
  have hs1 : Real.sqrt y ≤ 1 := (Real.sqrt_le_one).mpr hy.2
  rw [Theta.cos_odd, Real.cos_arccos (by linarith) hs1, Real.sq_sqrt hy.1]
  rfl

theorem sinTerm_eq_sin (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    sinTerm n y = Real.sin ((2*(n:ℝ)+1)*Real.arccos (Real.sqrt y)) := by
  have hs0 := Real.sqrt_nonneg y
  have hs1 : Real.sqrt y ≤ 1 := (Real.sqrt_le_one).mpr hy.2
  rw [sin_odd, Real.cos_arccos (by linarith) hs1, Real.sin_arccos, Real.sq_sqrt hy.1]
  rfl

theorem abs_cosTerm_le_one (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |cosTerm n y| ≤ 1 := by
  rw [cosTerm_eq_cos n hy]
  exact Real.abs_cos_le_one _

theorem abs_sinTerm_le_one (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |sinTerm n y| ≤ 1 := by
  rw [sinTerm_eq_sin n hy]
  exact Real.abs_sin_le_one _

theorem weighted_frequency_bound (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ r < n, |f r| ≤ 2*(r:ℝ)+1) :
    |∑ r ∈ Finset.range n, (n-r : ℕ)*f r| ≤ ((n:ℝ)+1)^3 := by
  calc
    _ ≤ ∑ r ∈ Finset.range n, |(n-r : ℕ)*f r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range n, ((n:ℝ)+1)^2 := by
      apply Finset.sum_le_sum
      intro r hr
      have hrn := Finset.mem_range.mp hr
      have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (n-r))]
      calc
        _ ≤ (n-r : ℕ)*(2*(r:ℝ)+1) :=
          mul_le_mul_of_nonneg_left (hf r hrn) (Nat.cast_nonneg (n-r))
        _ ≤ _ := by
          rw [Nat.cast_sub hrn.le]
          nlinarith [sq_nonneg ((n:ℝ)-(r:ℝ)), sq_nonneg (r:ℝ)]
    _ = (n:ℝ)*((n:ℝ)+1)^2 := by simp
    _ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^2 := by gcongr; linarith
    _ = _ := by ring

theorem abs_pCoeff_le (n : ℕ) {X : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) :
    |pCoeff n X| ≤ ((n:ℝ)+1)^3 :=
  weighted_frequency_bound n (fun r => frequencyCos r X) (fun r _ => abs_frequencyCos_le r hX)

theorem abs_sCoeff_le (n : ℕ) {X : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) :
    |sCoeff n X| ≤ ((n:ℝ)+1)^3 :=
  weighted_frequency_bound n (fun r => frequencySin r X) (fun r _ => abs_frequencySin_le r hX)

theorem abs_kCoeff_le (n : ℕ) {X : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) :
    |kCoeff n X| ≤ ((n:ℝ)+1)^6 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hnat (r : ℕ) : ((n-r : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
  have hfirst : |∑ r ∈ Finset.range n, ((n-r).choose 2 : ℝ)| ≤ (n:ℝ)^3 := by
    calc
      _ ≤ ∑ r ∈ Finset.range n, |((n-r).choose 2 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range n, (n:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro r _
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          _ ≤ ((n-r : ℕ):ℝ)^2 := by exact_mod_cast Nat.choose_le_pow (n-r) 2
          _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (hnat r) 2
      _ = _ := by simp; ring
  have hrow (r : ℕ) :
      |∑ s ∈ Finset.Ico (r+1) n, (n-r : ℕ)*(n-s : ℕ)*chebyshev (s-r) X| ≤ (n:ℝ)^3 := by
    calc
      _ ≤ ∑ s ∈ Finset.Ico (r+1) n, |(n-r : ℕ)*(n-s : ℕ)*chebyshev (s-r) X| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.Ico (r+1) n, (n:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro s _
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (n-r)),
          abs_of_nonneg (Nat.cast_nonneg (n-s))]
        calc
          _ ≤ (n:ℝ)*(n:ℝ)*1 := by
            gcongr
            · exact Nat.sub_le n r
            · exact Nat.sub_le n s
            · exact abs_chebyshev_le_one (s-r) hX
          _ = _ := by ring
      _ = ((n-(r+1):ℕ):ℝ)*(n:ℝ)^2 := by simp
      _ ≤ (n:ℝ)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right (hnat (r+1)) (sq_nonneg _)
      _ = _ := by ring
  have hsecond : |∑ r ∈ Finset.range n, ∑ s ∈ Finset.Ico (r+1) n,
      (n-r : ℕ)*(n-s : ℕ)*chebyshev (s-r) X| ≤ (n:ℝ)^4 := by
    calc
      _ ≤ ∑ r ∈ Finset.range n, |∑ s ∈ Finset.Ico (r+1) n,
          (n-r : ℕ)*(n-s : ℕ)*chebyshev (s-r) X| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range n, (n:ℝ)^3 := Finset.sum_le_sum (fun r _ => hrow r)
      _ = _ := by simp; ring
  have hlast : (n:ℝ)^3+(n:ℝ)^4 ≤ ((n:ℝ)+1)^6 := by
    have h : 0 ≤ (n:ℝ)^6+6*(n:ℝ)^5+14*(n:ℝ)^4+19*(n:ℝ)^3+
        15*(n:ℝ)^2+6*(n:ℝ)+1 := by positivity
    nlinarith
  exact (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans hlast)

theorem frequencyCos_eq_oddCosine (n : ℕ) (X : ℝ) :
    frequencyCos n X = Theta.oddCosine n ((X+1)/2) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [frequencyCos,Theta.oddCosine]; ring
  | more n h0 h1 =>
      simp only [frequencyCos,Theta.oddCosine,h0,h1]
      ring

theorem frequencySin_eq_oddSine (n : ℕ) (X : ℝ) :
    frequencySin n X = oddSine n ((X+1)/2) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [frequencySin,oddSine]; ring
  | more n h0 h1 =>
      simp only [frequencySin,oddSine,h0,h1]
      ring

/-- Half-angle quotient identity without division, valid at both endpoints. -/
theorem frequencyCos_half_angle (n : ℕ) (ω : ℝ) :
    Real.cos (ω/2)*frequencyCos n (Real.cos ω) = Real.cos (((n:ℝ)+1/2)*ω) := by
  have hsq : (Real.cos ω+1)/2 = Real.cos (ω/2)^2 := by
    have h := Real.cos_two_mul (ω/2)
    rw [show 2*(ω/2)=ω by ring] at h
    linarith
  rw [frequencyCos_eq_oddCosine,hsq,← Theta.cos_odd]
  congr 1
  ring

/-- The sine counterpart is also valid at a vanishing half-angle sine. -/
theorem frequencySin_half_angle (n : ℕ) (ω : ℝ) :
    Real.sin (ω/2)*frequencySin n (Real.cos ω) = Real.sin (((n:ℝ)+1/2)*ω) := by
  have hsq : (Real.cos ω+1)/2 = Real.cos (ω/2)^2 := by
    have h := Real.cos_two_mul (ω/2)
    rw [show 2*(ω/2)=ω by ring] at h
    linarith
  rw [frequencySin_eq_oddSine,hsq,← sin_odd]
  congr 1
  ring

@[simp] theorem frequencyCos_at_one (n : ℕ) : frequencyCos n 1 = 1 := by
  simpa using frequencyCos_half_angle n 0

end
end Erdos513.SpectralPolynomials
