/- Margin-level gauge reductions: a transported margin inequality valid for all
raw rows with anchor phases `u·phase` (`u` a rotation times unit component
constants) holds with anchor phases `phase`; likewise for conjugated phases.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8 and 10. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropModelGauge

namespace Erdos513.DropModelGauge
open Complex SurrogateNorms SurrogateCoefficientMean SurrogateTransport
open scoped BigOperators Real
noncomputable section

variable {ι : Type*} [Fintype ι] {M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem toLp_testRows_twist (g : ι × Fin M → κ → ℝ) (pivot : ι × Fin M → κ)
    (known : ι × Fin M → Bool) (phase : ι × Fin M → ℂ) (c : ι → ℂ) (θ₀ : ℝ)
    (raw : κ → ι × Fin M → ℂ) (k : κ) :
    (WithLp.toLp 2 (testRows g pivot known
        (fun v => c v.1*Fejer.character (v.2.val:ℤ) θ₀*phase v)
        (fun j v => if known v then raw j v else
          c v.1*Fejer.character (v.2.val:ℤ) θ₀*raw j v) k) : Coefficients ι M)=
      twist c θ₀ (WithLp.toLp 2 (testRows g pivot known phase raw k)) := by
  unfold twist
  congr 1
  funext v
  exact testRows_twist g pivot known phase
    (fun v => c v.1*Fejer.character (v.2.val:ℤ) θ₀) raw k v

theorem toLp_testRows_conj (g : ι × Fin M → κ → ℝ) (pivot : ι × Fin M → κ)
    (known : ι × Fin M → Bool) (phase : ι × Fin M → ℂ)
    (raw : κ → ι × Fin M → ℂ) (k : κ) :
    (WithLp.toLp 2 (testRows g pivot known (fun v => (starRingEnd ℂ) (phase v))
        (fun j v => (starRingEnd ℂ) (raw j v)) k) : Coefficients ι M)=
      conjugate (WithLp.toLp 2 (testRows g pivot known phase raw k)) := by
  unfold conjugate
  congr 1
  funext v
  exact testRows_conj g pivot known phase raw k v

/-- Gauge reduction. If the margin is nonpositive for every raw row when the
anchor phases are `c i·e^{inθ₀}·phase`, it is nonpositive for every raw row
with anchor phases `phase`. -/
theorem margin_twist (F : MagnitudeNorm ι) (C : ℝ) (g : ι × Fin M → κ → ℝ)
    (pivot : ι × Fin M → κ) (known : ι × Fin M → Bool) (phase : ι × Fin M → ℂ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖=1) (θ₀ : ℝ)
    (h : ∀ raw : κ → ι × Fin M → ℂ, numerator g known raw-
      C*∑ l, value F (WithLp.toLp 2 (testRows g pivot known
        (fun v => c v.1*Fejer.character (v.2.val:ℤ) θ₀*phase v) raw l))≤0)
    (raw : κ → ι × Fin M → ℂ) :
    numerator g known raw-
      C*∑ l, value F (WithLp.toLp 2 (testRows g pivot known phase raw l))≤0 := by
  have h1 := h (fun j v => if known v then raw j v else
    c v.1*Fejer.character (v.2.val:ℤ) θ₀*raw j v)
  have e1 : numerator g known (fun j v => if known v then raw j v else
      c v.1*Fejer.character (v.2.val:ℤ) θ₀*raw j v)=numerator g known raw :=
    numerator_twist g known (fun v => c v.1*Fejer.character (v.2.val:ℤ) θ₀) raw
  have e2 : (∑ l, value F (WithLp.toLp 2 (testRows g pivot known
      (fun v => c v.1*Fejer.character (v.2.val:ℤ) θ₀*phase v)
      (fun j v => if known v then raw j v else
        c v.1*Fejer.character (v.2.val:ℤ) θ₀*raw j v) l)))=
      ∑ l, value F (WithLp.toLp 2 (testRows g pivot known phase raw l)) :=
    Finset.sum_congr rfl (fun l _ => by rw [toLp_testRows_twist,value_twist F c hc])
  rw [e1,e2] at h1
  exact h1

/-- Conjugation reduction: the same statement for conjugated anchor phases. -/
theorem margin_conj (F : MagnitudeNorm ι) (C : ℝ) (g : ι × Fin M → κ → ℝ)
    (pivot : ι × Fin M → κ) (known : ι × Fin M → Bool) (phase : ι × Fin M → ℂ)
    (h : ∀ raw : κ → ι × Fin M → ℂ, numerator g known raw-
      C*∑ l, value F (WithLp.toLp 2 (testRows g pivot known phase raw l))≤0)
    (raw : κ → ι × Fin M → ℂ) :
    numerator g known raw-
      C*∑ l, value F (WithLp.toLp 2 (testRows g pivot known
        (fun v => (starRingEnd ℂ) (phase v)) raw l))≤0 := by
  have h1 := h (fun j v => (starRingEnd ℂ) (raw j v))
  have e1 : numerator g known (fun j v => (starRingEnd ℂ) (raw j v))=numerator g known raw :=
    numerator_conj g known raw
  have e2 : (∑ l, value F (WithLp.toLp 2 (testRows g pivot known phase
      (fun j v => (starRingEnd ℂ) (raw j v)) l)))=
      ∑ l, value F (WithLp.toLp 2 (testRows g pivot known
        (fun v => (starRingEnd ℂ) (phase v)) raw l)) := by
    apply Finset.sum_congr rfl
    intro l _
    have e3 : (WithLp.toLp 2 (testRows g pivot known (fun v => (starRingEnd ℂ) (phase v))
        raw l) : Coefficients ι M)=
        conjugate (WithLp.toLp 2 (testRows g pivot known phase
          (fun j v => (starRingEnd ℂ) (raw j v)) l)) := by
      have h3 := toLp_testRows_conj g pivot known phase
        (fun j v => (starRingEnd ℂ) (raw j v)) l
      simpa only [Complex.conj_conj] using h3
    rw [e3,value_conjugate]
  rw [e1,e2] at h1
  exact h1

end
end Erdos513.DropModelGauge
