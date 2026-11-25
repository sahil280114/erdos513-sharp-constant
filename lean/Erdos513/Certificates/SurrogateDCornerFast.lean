/- Sound finite certificates for the genuine Table D corner margins, with the
integer sample total evaluated once by lists and the constant root-error
allowance separated from it. Semantics are those of `SurrogateDCorner`.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.Certificates.SurrogateDCorner
import Erdos513.SurrogateFastSamples

namespace Erdos513.Certificates.SurrogateDCornerFast
open SurrogateDModels SurrogateMonomialRows SurrogateMonomialCorners
open SurrogateSamples SurrogateCoefficientMean SurrogateIntegerQuadrature
open SurrogateParameter IntervalKernel SurrogateDCorner
open scoped BigOperators

/-- Rounded coefficients stored as lists; missing entries read as zero. -/
def roundedOf (coeffs : Fin 3 → Fin 2 → List GI) (k : Fin 3) (i : Fin 2) (n : Fin 19) : GI :=
  (coeffs k i).getD n.val GI.zero

structure FastData (m : Model) (raw : Raw) (p : Fin 3 → ℚ) where
  coeffs : Fin 3 → Fin 2 → List GI
  ph : QPoint
  shifts : Fin 3 → Fin 2 → ℤ
  moments : Fin 3 → ℚ
  totals : Fin 3 → ℤ
  uppers : Fin 3 → ℚ
  coeffs_ok : ∀ k i,List.ofFn (roundedOf coeffs k i)=coeffs k i
  phase_degree : 2*|(piApprox*p 2).num|≤(49:ℤ)*(piApprox*p 2).den
  phase_exact : phasePoint 40 48 (p 2)=ph
  phase_error : phaseError 40 48 (p 2)≤1/2^37
  moment_checks : ∀ k,0≤moments k ∧
    rationalMoment (fun i n => point 40 (roundedOf coeffs k i n)) (shifts k)≤(moments k)^2
  sum_checks : ∀ k,SurrogateFastSamples.total (sampleBound m) (coeffs k)≤totals k
  upper_checks : ∀ k,fastUpper (J:=512) 40 (roundedOf coeffs k) (totals k)
    (1/2^37) (moments k)≤uppers k

def FastData.lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : FastData m raw p) : ℚ :=
  numeratorQ (columns m) (p 0) (p 1) (rawPoints raw)-
    (85459/50000:ℚ)*∑ k,(d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k)

theorem FastData.margin_lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : FastData m raw p) :
    (d.lower:ℝ)≤margin m raw (fun i => (p i:ℝ)) := by
  have hp : ‖phase (p 2)-pointValue d.ph‖≤((1/2^37:ℚ):ℝ) := by
    have h := (phasePoint_error 40 48 (p 2) (by decide) d.phase_degree).trans
      ((Rat.cast_le (K:=ℝ)).mpr d.phase_error)
    rw [d.phase_exact] at h
    exact h
  have hm (k : Fin 3) : value (sampleNorm m) (actualCoefficients m raw (fun i => (p i:ℝ)) k)≤
      ((d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k:ℚ):ℝ) := by
    have h := mean_le_upper (sampleNorm m) 40 48 (roundedOf d.coeffs k) SurrogateRoots512.roots
      (sampleBound m) (sample_bound m) (by decide) SurrogateRoots512.phase_checked
      SurrogateRoots512.roots_checked (1/2^37) (d.moments k) SurrogateRoots512.errors_checked
      (d.shifts k) (d.moment_checks k).1 (d.moment_checks k).2
    have hs : sampleSum (roundedOf d.coeffs k) SurrogateRoots512.roots (sampleBound m)≤d.totals k := by
      rw [←SurrogateFastSamples.total_eq]
      have he : (fun i => List.ofFn (roundedOf d.coeffs k i))=d.coeffs k := by
        funext i
        exact d.coeffs_ok k i
      rw [he]
      exact d.sum_checks k
    have hf := (upper_le_fast (J:=512) (E:=40) hs (1/2^37) (d.moments k)).trans (d.upper_checks k)
    have hu := h.trans ((Rat.cast_le (K:=ℝ)).mpr hf)
    have he := value_le_rounded (sampleNorm m) (columns m) (p 0) (p 1) (p 2) d.ph
      (1/2^37) (rawPoints raw) (fun i n => point 40 (roundedOf d.coeffs k i n)) k hp
    exact he.trans (by simpa only [Rat.cast_add,roundError] using
      (add_le_add hu (le_refl (roundError m raw p d.ph (roundedOf d.coeffs) k:ℝ))))
  have h := directed_margin_lower (sampleNorm m) (actualCoefficients m raw (fun i => (p i:ℝ)))
    (C:=85459/50000) (N:=actualNumerator m raw (fun i => (p i:ℝ)))
    (lower:=(numeratorQ (columns m) (p 0) (p 1) (rawPoints raw):ℝ))
    (by norm_num) (by rw [numerator_cast]; exact le_rfl)
    (fun k => ((d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k:ℚ):ℝ)) hm
  simpa only [FastData.lower,margin,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_sum] using h

end Erdos513.Certificates.SurrogateDCornerFast
