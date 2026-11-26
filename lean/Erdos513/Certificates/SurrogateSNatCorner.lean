/- Table S corner certificates in the production format of Table D: integer
sample totals are evaluated by Kronecker-packed natural-number products against
the shared root-row table (512 grid, 19 modes), for the eight integer-exponent
models of `SurrogateSModels` with cap `171/100`. `Three` covers the six
three-component models, `Two` the coincident models of order two and three.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.Certificates.SurrogateDCornerFast
import Erdos513.Certificates.SurrogateRootRows
import Erdos513.SurrogateSNatBounds

namespace Erdos513.Certificates.SurrogateSNatCorner
open SurrogateMonomialRows SurrogateMonomialCorners
open SurrogateSamples SurrogateCoefficientMean SurrogateIntegerQuadrature
open SurrogateParameter IntervalKernel SurrogateKronecker
open scoped BigOperators

/-! ### Three components -/

namespace Three
open SurrogateSModels.Three

/-- Rounded coefficients stored as lists; missing entries read as zero. -/
def roundedOf (coeffs : Fin 3 → Fin 3 → List GI) (k : Fin 3) (i : Fin 3) (n : Fin 19) : GI :=
  (coeffs k i).getD n.val GI.zero

def roundError (m : Model) (raw : Raw) (p : Fin 3 → ℚ) (ph : QPoint)
    (rounded : Fin 3 → Fin 3 → Fin 19 → GI) (k : Fin 3) : ℚ :=
  error (columns m) (p 0) (p 1) ph (1/2^37) (rawPoints raw)
    (fun i n => point 40 (rounded k i n)) k

/-- The integer-valued sample bound induced by the natural-number bound. -/
def intBound (m : Model) (z : Fin 3 → GI) : ℤ :=
  ((SurrogateSNatBounds.Three.natBound m (fun i => energyNat (z i)):ℕ):ℤ)

theorem intBound_sound (m : Model) (z : Fin 3 → GI) :
    (sampleNorm m).complex (fun i => (z i).toC)≤(intBound m z:ℝ) := by
  have h := SurrogateSNatBounds.Three.natBound_sound m z
  unfold intBound
  exact_mod_cast h

structure NatData (m : Model) (raw : Raw) (p : Fin 3 → ℚ) where
  coeffs : Fin 3 → Fin 3 → List GI
  ph : QPoint
  shifts : Fin 3 → Fin 3 → ℤ
  moments : Fin 3 → ℚ
  totals : Fin 3 → ℕ
  uppers : Fin 3 → ℚ
  coeffs_ok : ∀ k i,List.ofFn (roundedOf coeffs k i)=coeffs k i
  digits_ok : ∀ k i,∀ x∈coeffDigits (coeffs k i),x≤2^64
  phase_degree : 2*|(piApprox*p 2).num|≤(49:ℤ)*(piApprox*p 2).den
  phase_exact : phasePoint 40 48 (p 2)=ph
  phase_error : phaseError 40 48 (p 2)≤1/2^37
  moment_checks : ∀ k,0≤moments k ∧
    rationalMoment (fun i n => point 40 (roundedOf coeffs k i n)) (shifts k)≤(moments k)^2
  sum_checks : ∀ k,natTotal SurrogateRootRows.rows (SurrogateSNatBounds.Three.natBound m)
    (fun i => packL (coeffDigits (coeffs k i)))≤totals k
  upper_checks : ∀ k,fastUpper (J:=512) 40 (roundedOf coeffs k) ((totals k:ℕ):ℤ)
    (1/2^37) (moments k)≤uppers k

def NatData.lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p) : ℚ :=
  numeratorQ (columns m) (p 0) (p 1) (rawPoints raw)-
    (171/100:ℚ)*∑ k,(d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k)

theorem NatData.sample_total {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p)
    (k : Fin 3) :
    sampleSum (roundedOf d.coeffs k) SurrogateRoots512.roots (intBound m)≤((d.totals k:ℕ):ℤ) := by
  have he := natTotal_eq (SurrogateSNatBounds.Three.natBound m) (roundedOf d.coeffs k)
    (fun i => by rw [d.coeffs_ok k i]; exact d.digits_ok k i)
  have hp : (fun i => packL (coeffDigits (List.ofFn (roundedOf d.coeffs k i))))=
      (fun i => packL (coeffDigits (d.coeffs k i))) := by
    funext i
    rw [d.coeffs_ok k i]
  rw [hp,←SurrogateRootRows.rows_ok] at he
  have hi : intBound m=fun z =>
      ((SurrogateSNatBounds.Three.natBound m (fun i => energyNat (z i)):ℕ):ℤ) := rfl
  rw [hi,←he]
  exact_mod_cast d.sum_checks k

theorem NatData.margin_lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p) :
    (d.lower:ℝ)≤margin m raw (fun i => (p i:ℝ)) := by
  have hp : ‖phase (p 2)-pointValue d.ph‖≤((1/2^37:ℚ):ℝ) := by
    have h := (phasePoint_error 40 48 (p 2) (by decide) d.phase_degree).trans
      ((Rat.cast_le (K:=ℝ)).mpr d.phase_error)
    rw [d.phase_exact] at h
    exact h
  have hm (k : Fin 3) : value (sampleNorm m) (actualCoefficients m raw (fun i => (p i:ℝ)) k)≤
      ((d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k:ℚ):ℝ) := by
    have h := mean_le_upper (sampleNorm m) 40 48 (roundedOf d.coeffs k) SurrogateRoots512.roots
      (intBound m) (intBound_sound m) (by decide) SurrogateRoots512.phase_checked
      SurrogateRoots512.roots_checked (1/2^37) (d.moments k) SurrogateRoots512.errors_checked
      (d.shifts k) (d.moment_checks k).1 (d.moment_checks k).2
    have hf := (upper_le_fast (J:=512) (E:=40) (d.sample_total k) (1/2^37)
      (d.moments k)).trans (d.upper_checks k)
    have hu := h.trans ((Rat.cast_le (K:=ℝ)).mpr hf)
    have he := value_le_rounded (sampleNorm m) (columns m) (p 0) (p 1) (p 2) d.ph
      (1/2^37) (rawPoints raw) (fun i n => point 40 (roundedOf d.coeffs k i n)) k hp
    exact he.trans (by simpa only [Rat.cast_add,roundError] using
      (add_le_add hu (le_refl (roundError m raw p d.ph (roundedOf d.coeffs) k:ℝ))))
  have h := directed_margin_lower (sampleNorm m) (actualCoefficients m raw (fun i => (p i:ℝ)))
    (C:=171/100) (N:=actualNumerator m raw (fun i => (p i:ℝ)))
    (lower:=(numeratorQ (columns m) (p 0) (p 1) (rawPoints raw):ℝ))
    (by norm_num) (by rw [numerator_cast]; exact le_rfl)
    (fun k => ((d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k:ℚ):ℝ)) hm
  simpa only [NatData.lower,margin,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_sum] using h

end Three

/-! ### Two components (coincident classes) -/

namespace Two
open SurrogateSModels.Two SurrogateDCornerFast

def roundError (m : Model) (raw : Raw) (p : Fin 3 → ℚ) (ph : QPoint)
    (rounded : Fin 3 → Fin 2 → Fin 19 → GI) (k : Fin 3) : ℚ :=
  error (columns m) (p 0) (p 1) ph (1/2^37) (rawPoints raw)
    (fun i n => point 40 (rounded k i n)) k

/-- The integer-valued sample bound induced by the natural-number bound. -/
def intBound (m : Model) (z : Fin 2 → GI) : ℤ :=
  ((SurrogateSNatBounds.Two.natBound m (fun i => energyNat (z i)):ℕ):ℤ)

theorem intBound_sound (m : Model) (z : Fin 2 → GI) :
    (sampleNorm m).complex (fun i => (z i).toC)≤(intBound m z:ℝ) := by
  have h := SurrogateSNatBounds.Two.natBound_sound m z
  unfold intBound
  exact_mod_cast h

structure NatData (m : Model) (raw : Raw) (p : Fin 3 → ℚ) where
  coeffs : Fin 3 → Fin 2 → List GI
  ph : QPoint
  shifts : Fin 3 → Fin 2 → ℤ
  moments : Fin 3 → ℚ
  totals : Fin 3 → ℕ
  uppers : Fin 3 → ℚ
  coeffs_ok : ∀ k i,List.ofFn (roundedOf coeffs k i)=coeffs k i
  digits_ok : ∀ k i,∀ x∈coeffDigits (coeffs k i),x≤2^64
  phase_degree : 2*|(piApprox*p 2).num|≤(49:ℤ)*(piApprox*p 2).den
  phase_exact : phasePoint 40 48 (p 2)=ph
  phase_error : phaseError 40 48 (p 2)≤1/2^37
  moment_checks : ∀ k,0≤moments k ∧
    rationalMoment (fun i n => point 40 (roundedOf coeffs k i n)) (shifts k)≤(moments k)^2
  sum_checks : ∀ k,natTotal SurrogateRootRows.rows (SurrogateSNatBounds.Two.natBound m)
    (fun i => packL (coeffDigits (coeffs k i)))≤totals k
  upper_checks : ∀ k,fastUpper (J:=512) 40 (roundedOf coeffs k) ((totals k:ℕ):ℤ)
    (1/2^37) (moments k)≤uppers k

def NatData.lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p) : ℚ :=
  numeratorQ (columns m) (p 0) (p 1) (rawPoints raw)-
    (171/100:ℚ)*∑ k,(d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k)

theorem NatData.sample_total {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p)
    (k : Fin 3) :
    sampleSum (roundedOf d.coeffs k) SurrogateRoots512.roots (intBound m)≤((d.totals k:ℕ):ℤ) := by
  have he := natTotal_eq (SurrogateSNatBounds.Two.natBound m) (roundedOf d.coeffs k)
    (fun i => by rw [d.coeffs_ok k i]; exact d.digits_ok k i)
  have hp : (fun i => packL (coeffDigits (List.ofFn (roundedOf d.coeffs k i))))=
      (fun i => packL (coeffDigits (d.coeffs k i))) := by
    funext i
    rw [d.coeffs_ok k i]
  rw [hp,←SurrogateRootRows.rows_ok] at he
  have hi : intBound m=fun z =>
      ((SurrogateSNatBounds.Two.natBound m (fun i => energyNat (z i)):ℕ):ℤ) := rfl
  rw [hi,←he]
  exact_mod_cast d.sum_checks k

theorem NatData.margin_lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p) :
    (d.lower:ℝ)≤margin m raw (fun i => (p i:ℝ)) := by
  have hp : ‖phase (p 2)-pointValue d.ph‖≤((1/2^37:ℚ):ℝ) := by
    have h := (phasePoint_error 40 48 (p 2) (by decide) d.phase_degree).trans
      ((Rat.cast_le (K:=ℝ)).mpr d.phase_error)
    rw [d.phase_exact] at h
    exact h
  have hm (k : Fin 3) : value (sampleNorm m) (actualCoefficients m raw (fun i => (p i:ℝ)) k)≤
      ((d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k:ℚ):ℝ) := by
    have h := mean_le_upper (sampleNorm m) 40 48 (roundedOf d.coeffs k) SurrogateRoots512.roots
      (intBound m) (intBound_sound m) (by decide) SurrogateRoots512.phase_checked
      SurrogateRoots512.roots_checked (1/2^37) (d.moments k) SurrogateRoots512.errors_checked
      (d.shifts k) (d.moment_checks k).1 (d.moment_checks k).2
    have hf := (upper_le_fast (J:=512) (E:=40) (d.sample_total k) (1/2^37)
      (d.moments k)).trans (d.upper_checks k)
    have hu := h.trans ((Rat.cast_le (K:=ℝ)).mpr hf)
    have he := value_le_rounded (sampleNorm m) (columns m) (p 0) (p 1) (p 2) d.ph
      (1/2^37) (rawPoints raw) (fun i n => point 40 (roundedOf d.coeffs k i n)) k hp
    exact he.trans (by simpa only [Rat.cast_add,roundError] using
      (add_le_add hu (le_refl (roundError m raw p d.ph (roundedOf d.coeffs) k:ℝ))))
  have h := directed_margin_lower (sampleNorm m) (actualCoefficients m raw (fun i => (p i:ℝ)))
    (C:=171/100) (N:=actualNumerator m raw (fun i => (p i:ℝ)))
    (lower:=(numeratorQ (columns m) (p 0) (p 1) (rawPoints raw):ℝ))
    (by norm_num) (by rw [numerator_cast]; exact le_rfl)
    (fun k => ((d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k:ℚ):ℝ)) hm
  simpa only [NatData.lower,margin,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_sum] using h

end Two

end Erdos513.Certificates.SurrogateSNatCorner
