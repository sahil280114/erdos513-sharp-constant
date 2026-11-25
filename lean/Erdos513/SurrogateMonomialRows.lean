/- Exact transported monomial rows for the finite S/D parameter models.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateNormsTransport
import Erdos513.SurrogateIntegerQuadrature

namespace Erdos513.SurrogateMonomialRows
open Complex SurrogateNorms SurrogateSamples SurrogateCoefficientMean SurrogateTransport
open scoped BigOperators Real

structure Column where
  pivot : Fin 3
  powers : Fin 3 → ℕ × ℕ
  known : Bool
  phase : Bool

def factorsQ (c : Column) (a b : ℚ) (k : Fin 3) : ℚ := a^(c.powers k).1*b^(c.powers k).2
noncomputable def factors (c : Column) (a b : ℝ) (k : Fin 3) : ℝ := a^(c.powers k).1*b^(c.powers k).2
noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((π*t:ℝ)*I)
noncomputable def column (c : Column) (a b t : ℝ) (raw : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  testColumn (factors c a b) c.pivot c.known (if c.phase then phase t else 1) raw k

def pointScale (r : ℚ) (z : QPoint) : QPoint := (r*z.1,r*z.2)

theorem pointValue_scale (r : ℚ) (z : QPoint) :
    pointValue (pointScale r z)=(r:ℂ)*pointValue z := by
  apply Complex.ext <;> simp [pointScale,pointValue,mul_re,mul_im]

theorem pointValue_neg (z : QPoint) : pointValue (-z) = -pointValue z := by
  apply Complex.ext <;> simp [pointValue]

theorem pointValue_sub (z w : QPoint) : pointValue (z-w)=pointValue z-pointValue w := by
  apply Complex.ext <;> simp [pointValue]

def rationalColumn (c : Column) (a b : ℚ) (ph : QPoint) (raw : Fin 3 → QPoint) (k : Fin 3) : QPoint :=
  if c.known then pointMul (if c.phase then ph else (1,0)) (raw k)
  else if k=c.pivot then -(∑ l,if l=c.pivot then (0,0) else pointScale (factorsQ c a b l) (raw l))
  else raw k

theorem factors_cast (c : Column) (a b : ℚ) (k : Fin 3) :
    (factorsQ c a b k:ℝ)=factors c a b k := by simp [factorsQ,factors]

/-- Exact interpretation of rational transport, before the single phase is
replaced by a Taylor enclosure. -/
theorem rationalColumn_value (c : Column) (a b : ℚ) (ph : QPoint)
    (raw : Fin 3 → QPoint) (k : Fin 3) :
    pointValue (rationalColumn c a b ph raw k)=
      testColumn (factors c a b) c.pivot c.known
        (if c.phase then pointValue ph else 1) (fun l => pointValue (raw l)) k := by
  cases hk : c.known
  · simp only [rationalColumn,testColumn,hk,Bool.false_eq_true,ite_false,cancelColumn]
    by_cases hp : k=c.pivot
    · simp only [hp,ite_true,pointValue_neg,pointValue_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l=c.pivot
      · simp [hl,pointValue,Complex.ext_iff]
      · simp only [hl,ite_false,pointValue_scale]
        rw [←factors_cast]
        push_cast
        ring
    · simp only [hp,ite_false]
  · cases hp : c.phase <;>
      simp only [rationalColumn,testColumn,hk,hp,Bool.true_eq,Bool.false_eq_true,
        ite_true,ite_false,pointValue_mul] <;>
      simp [pointValue,Complex.ext_iff,Complex.mul_re,Complex.mul_im]

theorem column_phase_error (c : Column) (a b t : ℝ) (ph : ℂ)
    (raw : Fin 3 → ℂ) (k : Fin 3) {e : ℝ} (he : ‖phase t-ph‖≤e) :
    ‖column c a b t raw k-testColumn (factors c a b) c.pivot c.known
      (if c.phase then ph else 1) raw k‖≤
      if c.known && c.phase then ‖raw k‖*e else 0 := by
  by_cases hk : c.known=true
  · by_cases hp : c.phase=true
    · simp only [column,testColumn,hk,hp,ite_true,Bool.true_and]
      rw [←sub_mul,norm_mul]
      exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (mul_comm _ _)
    · simp [column,testColumn,hk,hp]
  · simp [column,testColumn,hk]

variable {ι : Type*} [Fintype ι] {M : ℕ}

noncomputable def coefficients (cs : ι × Fin M → Column) (a b t : ℝ)
    (raw : Fin 3 → ι × Fin M → ℂ) (k : Fin 3) : Coefficients ι M :=
  WithLp.toLp 2 (fun v => column (cs v) a b t (fun l => raw l v) k)

noncomputable def numerator (cs : ι × Fin M → Column) (a b : ℝ)
    (raw : Fin 3 → ι × Fin M → ℂ) : ℝ :=
  SurrogateTransport.numerator (fun v => factors (cs v) a b) (fun v => (cs v).known) raw

end Erdos513.SurrogateMonomialRows
