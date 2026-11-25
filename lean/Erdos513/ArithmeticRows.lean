/-
The actual positive angular rows and Gaussian-rational moments of Tables A/K
in Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. These definitions
retain the original integer weights and sample parameters. Prepared with AI
assistance.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Erdos513.ArithmeticRows
open scoped BigOperators

noncomputable def chi (t : ℝ) : ℂ :=
  ⟨(1-t^2)/(1+t^2),2*t/(1+t^2)⟩

theorem normSq_chi (t : ℝ) : Complex.normSq (chi t)=1 := by
  have h : (1+t^2:ℝ)≠0 := ne_of_gt (by positivity)
  rw [Complex.normSq_apply]
  dsimp [chi]
  field_simp [h]
  ring

@[simp] theorem norm_chi (t : ℝ) : ‖chi t‖=1 := by
  have h := normSq_chi t
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (chi t)]

theorem chi_ne_zero (t : ℝ) : chi t≠0 := by
  intro h
  simpa [h] using norm_chi t

noncomputable def sample : Option ℤ → ℂ
  | none => -1
  | some v => chi ((v:ℝ)/262144)

@[simp] theorem norm_sample (v : Option ℤ) : ‖sample v‖=1 := by
  cases v <;> simp [sample]

theorem sample_ne_zero (v : Option ℤ) : sample v≠0 := by
  intro h
  simpa [h] using norm_sample v

structure Row where
  group : ℕ
  weight : ℕ
  point : Option ℤ
  direction : Option ℤ
  deriving Repr, Inhabited, DecidableEq

def total (rows : List Row) : ℕ := (rows.map Row.weight).sum

noncomputable def normalizedWeight (d : ℕ) (row : Row) : ℝ := (row.weight:ℝ)/d

noncomputable def momentAt (d g : ℕ) (n : ℤ) (rows : List Row) : ℂ :=
  (rows.map fun r => if r.group=g then
    (normalizedWeight d r:ℂ)*star (sample r.direction)*(sample r.point)^n else 0).sum

noncomputable def moment (rows : List Row) (g : ℕ) (n : ℤ) : ℂ :=
  momentAt (total rows) g n rows

noncomputable def mass (rows : List Row) (g : ℕ) : ℝ :=
  (rows.map fun r => if r.group=g then normalizedWeight (total rows) r else 0).sum

noncomputable def average (rows : List Row) (f : Row → ℝ) : ℝ :=
  (rows.map fun r => normalizedWeight (total rows) r*f r).sum

theorem normalizedWeight_nonneg (d : ℕ) (r : Row) : 0 ≤ normalizedWeight d r := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sum_normalizedWeight (d : ℕ) (rows : List Row) :
    (rows.map (normalizedWeight d)).sum=(total rows:ℝ)/d := by
  induction rows with
  | nil => simp [total]
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons,ih,total,normalizedWeight,Nat.cast_add]
    rw [add_div]

theorem sum_normalizedWeight_eq_one (rows : List Row) (h : 0<total rows) :
    (rows.map (normalizedWeight (total rows))).sum=1 := by
  rw [sum_normalizedWeight,div_self]
  exact_mod_cast h.ne'

theorem average_le (rows : List Row) (h : 0<total rows) (f : Row → ℝ) (C : ℝ)
    (hf : ∀ r ∈ rows, f r ≤ C) : average rows f ≤ C := by
  have haux (rs : List Row) (hr : ∀ r ∈ rs, f r ≤ C) :
      (rs.map fun r => normalizedWeight (total rows) r*f r).sum ≤
        C*(rs.map (normalizedWeight (total rows))).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,mul_add]
      have hh := mul_le_mul_of_nonneg_left (hr r (by simp))
        (normalizedWeight_nonneg (total rows) r)
      have hi := ih (fun r hh => hr r (by simp [hh]))
      nlinarith
  simpa [average,sum_normalizedWeight_eq_one rows h] using haux rows hf

end Erdos513.ArithmeticRows
