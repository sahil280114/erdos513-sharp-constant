/- Sound finite certificates for the genuine Table D corner margins.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateDModels

namespace Erdos513.Certificates.SurrogateDCorner
open SurrogateDModels SurrogateMonomialRows SurrogateMonomialCorners
open SurrogateSamples SurrogateCoefficientMean SurrogateIntegerQuadrature
open SurrogateParameter IntervalKernel
open scoped BigOperators

def roundError (m : Model) (raw : Raw) (p : Fin 3 → ℚ) (ph : QPoint)
    (rounded : Fin 3 → Fin 2 → Fin 19 → GI) (k : Fin 3) : ℚ :=
  error (columns m) (p 0) (p 1) ph (1/2^37) (rawPoints raw)
    (fun i n => point 40 (rounded k i n)) k

structure Data (m : Model) (raw : Raw) (p : Fin 3 → ℚ) where
  rounded : Fin 3 → Fin 2 → Fin 19 → GI
  ph : QPoint
  shifts : Fin 3 → Fin 2 → ℤ
  moments : Fin 3 → ℚ
  uppers : Fin 3 → ℚ
  phase_degree : 2*|(piApprox*p 2).num|≤(49:ℤ)*(piApprox*p 2).den
  phase_exact : phasePoint 40 48 (p 2)=ph
  phase_error : phaseError 40 48 (p 2)≤1/2^37
  moment_checks : ∀ k,0≤moments k ∧
    rationalMoment (fun i n => point 40 (rounded k i n)) (shifts k)≤(moments k)^2
  upper_checks : ∀ k,upper 40 (rounded k) SurrogateRoots512.roots (sampleBound m)
    (1/2^37) (moments k)≤uppers k

def Data.lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : Data m raw p) : ℚ :=
  numeratorQ (columns m) (p 0) (p 1) (rawPoints raw)-
    (85459/50000:ℚ)*∑ k,(d.uppers k+roundError m raw p d.ph d.rounded k)

theorem Data.margin_lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : Data m raw p) :
    (d.lower:ℝ)≤margin m raw (fun i => (p i:ℝ)) := by
  have hp : ‖phase (p 2)-pointValue d.ph‖≤((1/2^37:ℚ):ℝ) := by
    have h := (phasePoint_error 40 48 (p 2) (by decide) d.phase_degree).trans
      ((Rat.cast_le (K:=ℝ)).mpr d.phase_error)
    rw [d.phase_exact] at h
    exact h
  have hm (k : Fin 3) : value (sampleNorm m) (actualCoefficients m raw (fun i => (p i:ℝ)) k)≤
      ((d.uppers k+roundError m raw p d.ph d.rounded k:ℚ):ℝ) := by
    have h := mean_le_upper (sampleNorm m) 40 48 (d.rounded k) SurrogateRoots512.roots
      (sampleBound m) (sample_bound m) (by decide) SurrogateRoots512.phase_checked
      SurrogateRoots512.roots_checked (1/2^37) (d.moments k) SurrogateRoots512.errors_checked
      (d.shifts k) (d.moment_checks k).1 (d.moment_checks k).2
    have hu := h.trans ((Rat.cast_le (K:=ℝ)).mpr (d.upper_checks k))
    have he := value_le_rounded (sampleNorm m) (columns m) (p 0) (p 1) (p 2) d.ph
      (1/2^37) (rawPoints raw) (fun i n => point 40 (d.rounded k i n)) k hp
    exact he.trans (by simpa only [Rat.cast_add,roundError] using
      (add_le_add hu (le_refl (roundError m raw p d.ph d.rounded k:ℝ))))
  have h := directed_margin_lower (sampleNorm m) (actualCoefficients m raw (fun i => (p i:ℝ)))
    (C:=85459/50000) (N:=actualNumerator m raw (fun i => (p i:ℝ)))
    (lower:=(numeratorQ (columns m) (p 0) (p 1) (rawPoints raw):ℝ))
    (by norm_num) (by rw [numerator_cast]; exact le_rfl)
    (fun k => ((d.uppers k+roundError m raw p d.ph d.rounded k:ℚ):ℝ)) hm
  simpa only [Data.lower,margin,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_sum] using h

end Erdos513.Certificates.SurrogateDCorner
