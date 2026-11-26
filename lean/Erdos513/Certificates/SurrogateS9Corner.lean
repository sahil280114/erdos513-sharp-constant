/- Corner certificates of the ninth Table S model (coincident classes, order at
least four) at rational corners `p=(a,b,u,t)`, in the production format of the
Table D certificates: rational enclosures of `a^(±8u)`, `b^(±8u)`, interval
transport to rounded coefficients at scale `2^40` whose error bound includes the
enclosure widths, and integer sample totals on the 512-point grid evaluated by
Kronecker-packed natural-number products with the bound `graphNat 1 4`.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8 and 9. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.SurrogateS9Transport
import Erdos513.Certificates.SurrogateDCornerNat

namespace Erdos513.Certificates.SurrogateS9Corner
open SurrogateS9Model SurrogateS9Transport SurrogateS9Powers
open SurrogateNorms SurrogateSamples SurrogateCoefficientMean SurrogateIntegerQuadrature
open SurrogateParameter IntervalKernel SurrogateKronecker SurrogateNatBounds
open SurrogateDCornerFast (roundedOf)
open SurrogateMonomialRows (phase)
open scoped BigOperators

/-- The natural-number sample bound is sound for the model norm. -/
theorem natBound_sound (z : Fin 2 → GI) :
    sampleNorm.complex (fun i => (z i).toC)≤
      ((graphNat 1 4 (fun i => energyNat (z i)):ℕ):ℝ) := by
  have h := graphNat_sound 1 4 z
  simpa only [sampleNorm,graphMagnitudeNorm,MagnitudeNorm.complex,complexSurrogate,
    Nat.cast_one,Nat.cast_ofNat] using h

/-- The integer-valued sample bound induced by the natural-number bound. -/
def intBound (z : Fin 2 → GI) : ℤ := ((graphNat 1 4 (fun i => energyNat (z i)):ℕ):ℤ)

theorem intBound_sound (z : Fin 2 → GI) :
    sampleNorm.complex (fun i => (z i).toC)≤(intBound z:ℝ) := by
  have h := natBound_sound z
  unfold intBound
  exact_mod_cast h

structure NatData (raw : Raw) (p : Fin 4 → ℚ) where
  encA : Encl
  encB : Encl
  coeffs : Fin 3 → Fin 2 → List GI
  ph : QPoint
  shifts : Fin 3 → Fin 2 → ℤ
  moments : Fin 3 → ℚ
  totals : Fin 3 → ℕ
  uppers : Fin 3 → ℚ
  base_pos : 0<p 0 ∧ 0<p 1
  power_checks : encA.check (p 0) (p 2)=true ∧ encB.check (p 1) (p 2)=true
  coeffs_ok : ∀ k i,List.ofFn (roundedOf coeffs k i)=coeffs k i
  digits_ok : ∀ k i,∀ x∈coeffDigits (coeffs k i),x≤2^64
  phase_degree : 2*|(piApprox*p 3).num|≤(49:ℤ)*(piApprox*p 3).den
  phase_exact : phasePoint 40 48 (p 3)=ph
  phase_error : phaseError 40 48 (p 3)≤1/2^37
  moment_checks : ∀ k,0≤moments k ∧
    rationalMoment (fun i n => point 40 (roundedOf coeffs k i n)) (shifts k)≤(moments k)^2
  sum_checks : ∀ k,natTotal SurrogateRootRows.rows (graphNat 1 4)
    (fun i => packL (coeffDigits (coeffs k i)))≤totals k
  upper_checks : ∀ k,fastUpper (J:=512) 40 (roundedOf coeffs k) ((totals k:ℕ):ℤ)
    (1/2^37) (moments k)≤uppers k

variable {raw : Raw} {p : Fin 4 → ℚ}

/-- The rational enclosure of every transport factor. -/
def NatData.enc (d : NatData raw p) (v : Index) (k : Fin 3) : ℚ × ℚ :=
  factorEncl (p 0) (p 1) d.encA d.encB ((columns v).exps k)

theorem NatData.enc_sound (d : NatData raw p) (v : Index) (k : Fin 3) :
    ((d.enc v k).1:ℝ)≤factors (columns v) (p 0) (p 1) (p 2) k ∧
      factors (columns v) (p 0) (p 1) (p 2) k≤((d.enc v k).2:ℝ) :=
  factorEncl_sound d.base_pos.1 d.base_pos.2 d.power_checks.1 d.power_checks.2 (columns v) k
    (Checks.exps_shape v k)

/-- Transport, phase and rounding error of knot `k`. -/
def NatData.roundError (d : NatData raw p) (k : Fin 3) : ℚ :=
  error d.enc d.ph (1/2^37) (rawPoints raw) (fun i n => point 40 (roundedOf d.coeffs k i n)) k

def NatData.lower (d : NatData raw p) : ℚ :=
  numeratorLo d.enc (rawPoints raw)-(171/100:ℚ)*∑ k,(d.uppers k+d.roundError k)

theorem NatData.sample_total (d : NatData raw p) (k : Fin 3) :
    sampleSum (roundedOf d.coeffs k) SurrogateRoots512.roots intBound≤((d.totals k:ℕ):ℤ) := by
  have he := natTotal_eq (graphNat 1 4) (roundedOf d.coeffs k)
    (fun i => by rw [d.coeffs_ok k i]; exact d.digits_ok k i)
  have hp : (fun i => packL (coeffDigits (List.ofFn (roundedOf d.coeffs k i))))=
      (fun i => packL (coeffDigits (d.coeffs k i))) := by
    funext i
    rw [d.coeffs_ok k i]
  rw [hp,←SurrogateRootRows.rows_ok] at he
  have hi : intBound=fun z => ((graphNat 1 4 (fun i => energyNat (z i)):ℕ):ℤ) := rfl
  rw [hi,←he]
  exact_mod_cast d.sum_checks k

/-- An accepted certificate bounds the genuine model margin at its corner. -/
theorem NatData.margin_lower (d : NatData raw p) :
    (d.lower:ℝ)≤margin9 raw (fun i => (p i:ℝ)) := by
  have hp : ‖phase (p 3)-pointValue d.ph‖≤((1/2^37:ℚ):ℝ) := by
    have h := (phasePoint_error 40 48 (p 3) (by decide) d.phase_degree).trans
      ((Rat.cast_le (K:=ℝ)).mpr d.phase_error)
    rw [d.phase_exact] at h
    exact h
  have hm (k : Fin 3) : value sampleNorm (coefficients (p 0) (p 1) (p 2) (p 3)
      (fun k v => pointValue (rawPoints raw k v)) k)≤((d.uppers k+d.roundError k:ℚ):ℝ) := by
    have h := mean_le_upper sampleNorm 40 48 (roundedOf d.coeffs k) SurrogateRoots512.roots
      intBound intBound_sound (by decide) SurrogateRoots512.phase_checked
      SurrogateRoots512.roots_checked (1/2^37) (d.moments k) SurrogateRoots512.errors_checked
      (d.shifts k) (d.moment_checks k).1 (d.moment_checks k).2
    have hf := (upper_le_fast (J:=512) (E:=40) (d.sample_total k) (1/2^37)
      (d.moments k)).trans (d.upper_checks k)
    have hu := h.trans ((Rat.cast_le (K:=ℝ)).mpr hf)
    have he := value_le_rounded (p 0) (p 1) (p 2) (p 3) d.enc d.ph (1/2^37) (rawPoints raw)
      (fun i n => point 40 (roundedOf d.coeffs k i n)) k d.enc_sound hp
    exact he.trans (by simpa only [Rat.cast_add,NatData.roundError] using
      (add_le_add hu (le_refl (d.roundError k:ℝ))))
  have h := directed_margin_lower sampleNorm
    (coefficients (p 0) (p 1) (p 2) (p 3) (fun k v => pointValue (rawPoints raw k v)))
    (C:=171/100) (N:=numerator (p 0) (p 1) (p 2) (fun k v => pointValue (rawPoints raw k v)))
    (lower:=(numeratorLo d.enc (rawPoints raw):ℝ))
    (by norm_num) (numeratorLo_le (p 0) (p 1) (p 2) d.enc (rawPoints raw) d.enc_sound)
    (fun k => ((d.uppers k+d.roundError k:ℚ):ℝ)) hm
  simpa only [NatData.lower,margin9,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_sum] using h

end Erdos513.Certificates.SurrogateS9Corner
