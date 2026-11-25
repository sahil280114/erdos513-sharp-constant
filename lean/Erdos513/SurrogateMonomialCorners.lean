/- Phase and coefficient-rounding errors for the actual S/D corner models.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateMonomialRows

namespace Erdos513.SurrogateMonomialCorners
open Complex SurrogateNorms SurrogateSamples SurrogateCoefficientMean
open SurrogateMonomialRows
open scoped BigOperators

def columnError (c : Column) (a b : ℚ) (ph : QPoint) (e : ℚ)
    (raw : Fin 3 → QPoint) (k : Fin 3) (rounded : QPoint) : ℚ :=
  (if c.known && c.phase then pointL1 (raw k)*e else 0)+
    pointL1 (rationalColumn c a b ph raw k-rounded)

theorem column_rounding_error (c : Column) (a b : ℚ) (t : ℝ) (ph : QPoint) (e : ℚ)
    (raw : Fin 3 → QPoint) (k : Fin 3) (rounded : QPoint)
    (he : ‖phase t-pointValue ph‖≤(e:ℝ)) :
    ‖column c a b t (fun l => pointValue (raw l)) k-pointValue rounded‖≤
      (columnError c a b ph e raw k rounded:ℝ) := by
  have he0 : (0:ℝ)≤e := (norm_nonneg _).trans he
  have h := column_phase_error c a b t (pointValue ph) (fun l => pointValue (raw l)) k he
  rw [←rationalColumn_value] at h
  have hb : ‖column c a b t (fun l => pointValue (raw l)) k-
      pointValue (rationalColumn c a b ph raw k)‖≤
        ((if c.known && c.phase then pointL1 (raw k)*e else 0:ℚ):ℝ) := by
    apply h.trans
    split_ifs
    · simpa only [Rat.cast_mul] using mul_le_mul_of_nonneg_right (pointValue_norm_le (raw k)) he0
    · simp
  have hr : ‖pointValue (rationalColumn c a b ph raw k)-pointValue rounded‖≤
      (pointL1 (rationalColumn c a b ph raw k-rounded):ℝ) := by
    rw [←pointValue_sub]
    exact pointValue_norm_le _
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (by simpa only [columnError,Rat.cast_add] using add_le_add hb hr)

variable {ι : Type*} [Fintype ι] {M : ℕ}

theorem coefficient_norm_le_l1 (p : Coefficients ι M) : ‖p‖≤∑ v,‖p v‖ := by
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun v _ => norm_nonneg _),
    Finset.sum_sq_le_sq_sum_of_nonneg (fun v _ => norm_nonneg (p v))⟩

def error (cs : ι × Fin M → Column) (a b : ℚ) (ph : QPoint) (e : ℚ)
    (raw : Fin 3 → ι × Fin M → QPoint) (rounded : ι → Fin M → QPoint) (k : Fin 3) : ℚ :=
  ∑ v,columnError (cs v) a b ph e (fun l => raw l v) k (rounded v.1 v.2)

def numeratorQ (cs : ι × Fin M → Column) (a b : ℚ)
    (raw : Fin 3 → ι × Fin M → QPoint) : ℚ :=
  ∑ v,if (cs v).known then ∑ k,(raw k v).1*factorsQ (cs v) a b k else 0

theorem numerator_cast (cs : ι × Fin M → Column) (a b : ℚ)
    (raw : Fin 3 → ι × Fin M → QPoint) :
    (numeratorQ cs a b raw:ℝ)=
      SurrogateMonomialRows.numerator cs a b (fun k v => pointValue (raw k v)) := by
  simp only [numeratorQ,SurrogateMonomialRows.numerator,SurrogateTransport.numerator,
    Rat.cast_sum,apply_ite,Rat.cast_mul,Rat.cast_zero,factors_cast,pointValue]

/-- Explicit phase and coefficient errors bound the genuine coefficient mean. -/
theorem value_le_rounded (F : MagnitudeNorm ι) (cs : ι × Fin M → Column)
    (a b : ℚ) (t : ℝ) (ph : QPoint) (e : ℚ)
    (raw : Fin 3 → ι × Fin M → QPoint) (rounded : ι → Fin M → QPoint) (k : Fin 3)
    (he : ‖phase t-pointValue ph‖≤(e:ℝ)) :
    value F (coefficients cs a b t (fun l v => pointValue (raw l v)) k)≤
      value F (coefficientVector rounded)+(error cs a b ph e raw rounded k:ℝ) := by
  have h := value_sub_le_norm F
    (coefficients cs a b t (fun l v => pointValue (raw l v)) k) (coefficientVector rounded)
  have hn := coefficient_norm_le_l1
    (coefficients cs a b t (fun l v => pointValue (raw l v)) k-coefficientVector rounded)
  have he' : ‖coefficients cs a b t (fun l v => pointValue (raw l v)) k-
      coefficientVector rounded‖≤(error cs a b ph e raw rounded k:ℝ) := by
    apply hn.trans
    simp only [error,Rat.cast_sum]
    apply Finset.sum_le_sum
    intro v _
    exact column_rounding_error (cs v) a b t ph e (fun l => raw l v) k (rounded v.1 v.2) he
  linarith

end Erdos513.SurrogateMonomialCorners
