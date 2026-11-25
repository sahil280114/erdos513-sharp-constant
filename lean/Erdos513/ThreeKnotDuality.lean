/- Transported surrogate rows applied to the actual entire-function profiles.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ThreeKnotTransport
import Erdos513.SurrogateNormsTransport

namespace Erdos513.ThreeKnotDuality
open Complex MixedTransport ThreeKnotTransport ThreeKnotProfiles
open SurrogateNorms SurrogateCoefficientMean SurrogateTransport SurrogateFourierDuality
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {M D : ℕ} [NeZero D]

def frequencies (r : ι → ℤ) (v : ι × Fin M) : ℤ := r v.1+(D:ℤ)*(v.2.val:ℤ)
def radialFactors {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (r : ι → ℤ)
    (v : ι × Fin M) : Fin 3 → ℝ :=
  factors (a.radius k/a.radius (k+1)) (a.radius (k+1)/a.radius (k+2))
    (a.gap (k+1)) (frequencies (D:=D) r v)
def pivots {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (r : ι → ℤ) (v : ι × Fin M) : Fin 3 :=
  pivot (a.gap (k+1)) (frequencies (D:=D) r v)
def amplitudes {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (r : ι → ℤ) (v : ι × Fin M) : ℂ :=
  knotCoefficients a k (frequencies (D:=D) r v) (pivots (D:=D) a k r v)
def rows {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (r : ι → ℤ)
    (known : ι × Fin M → Bool) (phase : ι × Fin M → ℂ)
    (raw : Fin 3 → ι × Fin M → ℂ) (l : Fin 3) : Coefficients ι M :=
  WithLp.toLp 2 (testRows (radialFactors (D:=D) a k r) (pivots (D:=D) a k r) known phase raw l)

/-- Every actual capped three-knot configuration has nonpositive transported
margin. The only row-specific hypotheses identify its known unit anchors and
the cyclic surrogate; the analytic duality is discharged here. -/
theorem actual_margin_nonpos {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f)
    (k : ℕ) (r : ι → ℤ) (F : MagnitudeNorm ι) (hcyclic : CyclicCap (D:=D) F r)
    (known : ι × Fin M → Bool) (phase : ι × Fin M → ℂ)
    (raw : Fin 3 → ι × Fin M → ℂ)
    (hphase : ∀ v,‖phase v‖=1)
    (hknown : ∀ v,known v=true → amplitudes (D:=D) a k r v=phase v)
    {C : ℝ} (hcap : ∀ l : Fin 3,Mt51a.maxModulus f (a.radius (k+l.val))≤
      C*Mt51a.maxTerm f (a.radius (k+l.val))) :
    numerator (radialFactors (D:=D) a k r) known raw-
      C*∑ l,value F (rows (D:=D) a k r known phase raw l)≤0 := by
  apply transported_margin_nonpos _ _ known phase (amplitudes (D:=D) a k r) raw
    (fun v => factor_pivot _ _ _ _) hphase hknown
  intro l
  have h := SurrogateFourierDuality.re_pairing_le F (rows (D:=D) a k r known phase raw l)
    r hcyclic (continuous_profile hf.continuous _ (a.index (k+1)))
    (profile_cap hf.continuous (a.radius_pos (k+l.val)) (a.lower_active (k+l.val))
      (hcap l) (a.index (k+1)))
  simp only [coeff_profile hf (a.radius_pos (k+l.val))] at h
  simp only [Fintype.sum_prod_type]
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro n _
  change star (testRows _ _ known phase raw l (i,n))*
      (knotCoefficients a k (frequencies (D:=D) r (i,n)) (pivots (D:=D) a k r (i,n))*
        (radialFactors (D:=D) a k r (i,n) l:ℂ))=
    star (testRows _ _ known phase raw l (i,n))*
      knotCoefficients a k (frequencies (D:=D) r (i,n)) l
  rw [actual_transport a k (frequencies (D:=D) r (i,n)) l]
  rfl

end
end Erdos513.ThreeKnotDuality
