/-
The actual real first-variation value and derivative square forms.
Source: Section 12 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CurvatureQuadraticFourier
import Erdos513.Certificates.SpectralFormulas
import Erdos513.ActiveAngles

namespace Erdos513.CyclicFourier

open Complex
open scoped BigOperators
open CurvatureVariations CyclicProducts VariationSeries RawSpectralAnalytic
local notation "cj" => (starRingEnd ℂ)

variable {N : ℕ} [NeZero N]

theorem phase_conj (n : ℕ) (x : ℝ) :
    cj (CurvatureProfiles.phase n x) = CurvatureProfiles.phase n (-x) := by
  simp only [CurvatureProfiles.phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,Complex.ofReal_neg]
  congr 1
  ring

theorem linearTerm_conj (w : ℂ) (v : ZMod N → ℂ) (n : ℕ) (x : ℝ) (k : ZMod N) :
    cj (linearTerm w v forward backward n x k) =
      linearTerm (cj w) (fun j => cj (v j)) forward backward n (-x) k := by
  simp only [linearTerm,plusWeight,minusWeight,pow_zero,one_mul,map_add,map_mul,phase_conj,
    neg_neg,weightedLinear_eq,map_pow,map_sum,map_natCast]

theorem linearSeries_conj (w : ℂ) (v : ZMod N → ℂ) (x : ℝ) (k : ZMod N) :
    cj (linearSeries w v forward backward x k) =
      linearSeries (cj w) (fun j => cj (v j)) forward backward (-x) k := by
  simp only [linearSeries,Complex.conj_tsum,linearTerm_conj]

theorem cosineSeries_conj (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    cosineSeries (cj w) loss a x = cj (cosineSeries w loss a x) := by
  simp only [cosineSeries,Complex.conj_tsum,cosineTerm,map_mul,map_pow,Complex.conj_ofReal]

theorem sineSeries_conj (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    sineSeries (cj w) loss a x = cj (sineSeries w loss a x) := by
  simp only [sineSeries,Complex.conj_tsum,sineTerm,map_mul,map_pow,Complex.conj_ofReal]

theorem coefficient_conj_components (v : ZMod N → ℂ) (ω : ZMod N) :
    coefficient (fun k => cj (v k)) ω = coefficient (fun k => ((v k).re:ℂ)) ω-
      Complex.I*coefficient (fun k => ((v k).im:ℂ)) ω := by
  rw [coefficient_conj,coefficient_components,real_coefficient_neg,real_coefficient_neg]
  simp [map_add,map_mul]
  ring

noncomputable def rowAction (z a b : ℂ) : ℂ := (z.re:ℂ)*a-(z.im:ℂ)*b

theorem rowAction_neg (z a b : ℂ) : rowAction (-z) a b = -rowAction z a b := by
  simp [rowAction]
  ring

theorem normSq_rowAction (z a b : ℂ) :
    normSq (rowAction z a b) =
      hermitianQuadratic (SpectralFormulas.rowOuter z).a (SpectralFormulas.rowOuter z).b
        (SpectralFormulas.rowOuter z).c a b := by
  simp only [rowAction,SpectralFormulas.rowOuter,hermitianQuadratic,normSq_apply,
    sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im]
  ring

theorem pairing_symbol_algebra (H U V a b φ : ℂ) (c s : ℝ) :
    cj H*(φ*((c:ℂ)*U-(s:ℂ)*V)*(a+Complex.I*b))+
      H*(φ*((c:ℂ)*cj U+(s:ℂ)*cj V)*(a-Complex.I*b)) =
      φ*((c:ℂ)*rowAction (2*cj H*U) a b+
        Complex.I*(s:ℂ)*rowAction ((2*cj H*V)*Complex.I) a b) := by
  apply Complex.ext <;>
    simp [rowAction,mul_re,mul_im,add_re,add_im,sub_re,sub_im] <;> ring

/-- The exact real-linear Fourier row for the production first variation.
Conjugation is handled at the same frequency, so no opposite-angle branch or
nonzero-frequency assumption is needed. -/
theorem coefficient_pairing_linearSeries {w : ℂ} {v : ZMod N → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (H : ℂ) (x : ℝ) (ω : ZMod N) :
    coefficient (fun k => (MeanTest.pairing H (linearSeries w v forward backward x k):ℂ)) ω =
      Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        ((Real.cos (frequencyAngle ω/2):ℂ)*rowAction
          (2*cj H*cosineSeries w 1 (fun n => 2*SpectralPolynomials.pCoeff n (ZMod.stdAddChar ω).re) x)
          (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω)+
         Complex.I*(Real.sin (frequencyAngle ω/2):ℂ)*rowAction
          ((2*cj H*sineSeries w 1 (fun n => 2*SpectralPolynomials.sCoeff n (ZMod.stdAddChar ω).re) x)*Complex.I)
          (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω)) := by
  have hconj : ∀ k, ‖cj w+cj (v k)‖ ≤ SpectralTail.radius := by
    intro k
    simpa only [← map_add,Complex.norm_conj] using hfull k
  have heq : (fun k => (MeanTest.pairing H (linearSeries w v forward backward x k):ℂ)) =
      fun k => cj H*linearSeries w v forward backward x k+
        H*linearSeries (cj w) (fun j => cj (v j)) forward backward (-x) k := by
    funext k
    rw [← linearSeries_conj]
    simp only [MeanTest.pairing,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have h := Complex.add_conj (cj H*linearSeries w v forward backward x k)
    simpa [Complex.star_def] using h.symm
  rw [heq,coefficient_add,coefficient_const_mul,coefficient_const_mul]
  rw [coefficient_linearSeries he hw hfull hv,
    coefficient_linearSeries he (by simpa only [Complex.norm_conj] using hw) hconj
      (fun k => by simpa only [Complex.norm_conj] using hv k)]
  rw [cosineSeries_neg,sineSeries_neg,cosineSeries_conj,sineSeries_conj,
    coefficient_conj_components,coefficient_components v ω]
  simp only [mul_neg,sub_neg_eq_add]
  exact pairing_symbol_algebra _ _ _ _ _ _ _ _

theorem realMean_sq_parseval (v : ZMod N → ℝ) :
    realMean (fun k => (v k)^2) = ∑ ω, normSq (coefficient (fun k => (v k:ℂ)) ω) := by
  have h := parseval_normSq (fun k => (v k:ℂ))
  simpa only [normSq_ofReal,pow_two] using h

theorem reflected_rowAction_energy (θ : ℝ) (u v a b : ℂ) :
    (normSq ((Real.cos (θ/2):ℂ)*rowAction u a b+
        Complex.I*(Real.sin (θ/2):ℂ)*rowAction v a b)+
      normSq ((Real.cos (θ/2):ℂ)*rowAction u a b-
        Complex.I*(Real.sin (θ/2):ℂ)*rowAction v a b))/2 =
      hermitianQuadratic (SpectralFormulas.rowMatrix (Real.cos θ) u v).a
        (SpectralFormulas.rowMatrix (Real.cos θ) u v).b
        (SpectralFormulas.rowMatrix (Real.cos θ) u v).c a b := by
  have he : Complex.I*(Real.sin (θ/2):ℂ)*rowAction v a b =
      (Real.sin (θ/2):ℂ)*(Complex.I*rowAction v a b) := by ring
  rw [he]
  have h := reflected_square_identity θ (rowAction u a b) (Complex.I*rowAction v a b)
  rw [normSq_mul] at h
  simp only [Complex.normSq_I,one_mul] at h
  calc
    _ = normSq (rowAction u a b)*((1+Real.cos θ)/2)+
        normSq (rowAction v a b)*((1-Real.cos θ)/2) := by linarith only [h]
    _ = _ := by
      rw [normSq_rowAction,normSq_rowAction]
      simp only [SpectralFormulas.rowMatrix,SpectralFormulas.SymmetricForm.add,
        SpectralFormulas.SymmetricForm.scale,hermitianQuadratic]
      ring

/-- Reflection-averaged square of the actual real linear value, for any
constant base pairing value. -/
theorem reflected_pairing_linearSeries_square {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (H : ℂ) :
    (realMean (fun k => (MeanTest.pairing H
        (linearSeries w v forward backward (Real.arccos (Real.sqrt y)) k))^2)+
      realMean (fun k => (MeanTest.pairing H
        (linearSeries w v forward backward (-Real.arccos (Real.sqrt y)) k))^2))/2 =
      ∑ ω, hermitianQuadratic
        (SpectralFormulas.rowMatrix (ZMod.stdAddChar ω).re
          (2*cj H*RawSpectral.full .U w (ZMod.stdAddChar ω).re y)
          ((2*cj H*RawSpectral.full .V w (ZMod.stdAddChar ω).re y)*Complex.I)).a
        (SpectralFormulas.rowMatrix (ZMod.stdAddChar ω).re
          (2*cj H*RawSpectral.full .U w (ZMod.stdAddChar ω).re y)
          ((2*cj H*RawSpectral.full .V w (ZMod.stdAddChar ω).re y)*Complex.I)).b
        (SpectralFormulas.rowMatrix (ZMod.stdAddChar ω).re
          (2*cj H*RawSpectral.full .U w (ZMod.stdAddChar ω).re y)
          ((2*cj H*RawSpectral.full .V w (ZMod.stdAddChar ω).re y)*Complex.I)).c
        (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω) := by
  rw [realMean_sq_parseval,realMean_sq_parseval]
  simp_rw [coefficient_pairing_linearSeries he hw hfull hv,cosineSeries_neg,sineSeries_neg,
    mul_neg,neg_mul,rowAction_neg,mul_neg,← sub_eq_add_neg,
    normSq_mul,normSq_half_phase,one_mul]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← raw_U_eq_cosineSeries w _ hy,← raw_V_eq_sineSeries w _ hy]
  rw [reflected_rowAction_energy,← character_re_eq_cos]

theorem reflected_linearValue_square {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (realMean (fun k => (CurvatureMeanTest.linearValue w v (Real.arccos (Real.sqrt y)) k)^2)+
      realMean (fun k => (CurvatureMeanTest.linearValue w v (-Real.arccos (Real.sqrt y)) k)^2))/2 =
      ∑ ω, hermitianQuadratic
        (SpectralFormulas.rowMatrix (ZMod.stdAddChar ω).re
          (2*cj (CurvatureMeanTest.baseProfile w (Real.arccos (Real.sqrt y)))*RawSpectral.full .U w (ZMod.stdAddChar ω).re y)
          ((2*cj (CurvatureMeanTest.baseProfile w (Real.arccos (Real.sqrt y)))*RawSpectral.full .V w (ZMod.stdAddChar ω).re y)*Complex.I)).a
        (SpectralFormulas.rowMatrix (ZMod.stdAddChar ω).re
          (2*cj (CurvatureMeanTest.baseProfile w (Real.arccos (Real.sqrt y)))*RawSpectral.full .U w (ZMod.stdAddChar ω).re y)
          ((2*cj (CurvatureMeanTest.baseProfile w (Real.arccos (Real.sqrt y)))*RawSpectral.full .V w (ZMod.stdAddChar ω).re y)*Complex.I)).b
        (SpectralFormulas.rowMatrix (ZMod.stdAddChar ω).re
          (2*cj (CurvatureMeanTest.baseProfile w (Real.arccos (Real.sqrt y)))*RawSpectral.full .U w (ZMod.stdAddChar ω).re y)
          ((2*cj (CurvatureMeanTest.baseProfile w (Real.arccos (Real.sqrt y)))*RawSpectral.full .V w (ZMod.stdAddChar ω).re y)*Complex.I)).c
        (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω) := by
  unfold CurvatureMeanTest.linearValue CurvatureMeanTest.firstVariation
  rw [ActiveAngles.baseProfile_even]
  exact reflected_pairing_linearSeries_square he hw hfull hv hy _

theorem coefficient_hasDerivAt {f : ℝ → ZMod N → ℂ} {f' : ZMod N → ℂ} {x : ℝ}
    (h : ∀ k, HasDerivAt (fun z => f z k) (f' k) x) (ω : ZMod N) :
    HasDerivAt (fun z => coefficient (f z) ω) (coefficient f' ω) x := by
  simp only [coefficient_apply]
  simpa only [Finset.sum_apply] using
    (HasDerivAt.sum (u:=Finset.univ) (fun k _ =>
      (h k).const_mul (ZMod.stdAddChar (-(k*ω))))).const_mul (N:ℂ)⁻¹

theorem hasDerivAt_rowAction {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (h : HasDerivAt f f' x) (a b : ℂ) :
    HasDerivAt (fun z => rowAction (f z) a b) (rowAction f' a b) x := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  exact (hr.ofReal_comp.mul_const a).sub (hi.ofReal_comp.mul_const b)

/-- Differentiating the actual real first-variation Fourier identity. The
three derivative hypotheses concern only ordinary scalar series and the base
profile; the production variation derivative is obtained from its proved
convergent product series. -/
theorem coefficient_deriv_pairing_linearSeries {w : ℂ} {v : ZMod N → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (H : ℝ → ℂ) (H' U' V' : ℂ) (x : ℝ) (ω : ZMod N)
    (hH : HasDerivAt H H' x)
    (hU : HasDerivAt (cosineSeries w 1 (fun n => 2*SpectralPolynomials.pCoeff n (ZMod.stdAddChar ω).re)) U' x)
    (hV : HasDerivAt (sineSeries w 1 (fun n => 2*SpectralPolynomials.sCoeff n (ZMod.stdAddChar ω).re)) V' x) :
    coefficient (fun k => ((deriv (fun z => MeanTest.pairing (H z)
      (linearSeries w v forward backward z k)) x:ℝ):ℂ)) ω =
      Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        ((Real.cos (frequencyAngle ω/2):ℂ)*rowAction
          (2*(cj H'*cosineSeries w 1 (fun n => 2*SpectralPolynomials.pCoeff n (ZMod.stdAddChar ω).re) x+
            cj (H x)*U'))
          (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω)+
         Complex.I*(Real.sin (frequencyAngle ω/2):ℂ)*rowAction
          ((2*(cj H'*sineSeries w 1 (fun n => 2*SpectralPolynomials.sCoeff n (ZMod.stdAddChar ω).re) x+
            cj (H x)*V'))*Complex.I)
          (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω)) := by
  let a := coefficient (fun k => ((v k).re:ℂ)) ω
  let b := coefficient (fun k => ((v k).im:ℂ)) ω
  have hleft := coefficient_hasDerivAt (fun k =>
    ((MeanTest.hasDerivAt_pairing hH (CurvatureMeanTest.hasDerivAt_firstVariation he hw hfull hv x k)).differentiableAt.hasDerivAt).ofReal_comp) ω
  have hright := (((hasDerivAt_rowAction ((hH.star.mul hU).const_mul (2:ℂ)) a b).const_mul
      (Real.cos (frequencyAngle ω/2):ℂ)).add
    ((hasDerivAt_rowAction (((hH.star.mul hV).const_mul (2:ℂ)).mul_const Complex.I) a b).const_mul
      (Complex.I*(Real.sin (frequencyAngle ω/2):ℂ)))).const_mul
        (Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I))
  have hf : (fun z => coefficient (fun k =>
      (MeanTest.pairing (H z) (CurvatureMeanTest.firstVariation w v z k):ℂ)) ω) =
      fun z => Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        ((Real.cos (frequencyAngle ω/2):ℂ)*rowAction
          (2*(star (H z)*cosineSeries w 1 (fun n => 2*SpectralPolynomials.pCoeff n (ZMod.stdAddChar ω).re) z)) a b+
         (Complex.I*(Real.sin (frequencyAngle ω/2):ℂ))*rowAction
          ((2*(star (H z)*sineSeries w 1 (fun n => 2*SpectralPolynomials.sCoeff n (ZMod.stdAddChar ω).re) z))*Complex.I) a b) := by
    funext z
    simpa only [a,b,CurvatureMeanTest.firstVariation,Complex.star_def,mul_assoc] using
      coefficient_pairing_linearSeries he hw hfull hv (H z) z ω
  rw [hf] at hleft
  simpa only [a,b,CurvatureMeanTest.firstVariation,Complex.star_def] using hleft.unique hright

theorem hasDerivAt_even_neg {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (h : HasDerivAt f f' x) (hf : ∀ z, f (-z)=f z) : HasDerivAt f (-f') (-x) := by
  have ht : HasDerivAt f f' (-(-x)) := by simpa only [neg_neg] using h
  have hc := ht.scomp (-x) ((hasDerivAt_id (-x)).neg)
  simpa only [Function.comp_def,id_eq,hf,neg_mul,one_mul,neg_smul,one_smul] using hc

theorem hasDerivAt_odd_neg {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (h : HasDerivAt f f' x) (hf : ∀ z, f (-z)= -f z) : HasDerivAt f f' (-x) := by
  have ht : HasDerivAt f f' (-(-x)) := by simpa only [neg_neg] using h
  have hc := (ht.scomp (-x) ((hasDerivAt_id (-x)).neg)).neg
  change HasDerivAt (fun z : ℝ => -f (-z)) (-((-1:ℝ) • f')) (-x) at hc
  have heq : (fun z : ℝ => -f (-z)) = f := by
    funext z
    rw [hf,neg_neg]
  rw [heq] at hc
  simpa using hc

noncomputable def derivativeRowU (w : ℂ) (X y : ℝ) : ℂ :=
  2*(cj (RawSpectral.full .Hp w 1 y)*RawSpectral.full .U w X y+
    cj (RawSpectral.full .H w 1 y)*RawSpectral.full .Up w X y)

noncomputable def derivativeRowV (w : ℂ) (X y : ℝ) : ℂ :=
  (2*(cj (RawSpectral.full .Hp w 1 y)*RawSpectral.full .V w X y+
    cj (RawSpectral.full .H w 1 y)*RawSpectral.full .Vp w X y))*Complex.I

/-- Actual angular derivative of `linearValue`, including differentiation of
the base profile, at the positive active angle. -/
theorem coefficient_deriv_linearValue_raw {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (ω : ZMod N) :
    coefficient (fun k => ((deriv (fun z => CurvatureMeanTest.linearValue w v z k)
      (Real.arccos (Real.sqrt y)):ℝ):ℂ)) ω =
      Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        ((Real.cos (frequencyAngle ω/2):ℂ)*rowAction (derivativeRowU w (ZMod.stdAddChar ω).re y)
          (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω)+
         Complex.I*(Real.sin (frequencyAngle ω/2):ℂ)*rowAction (derivativeRowV w (ZMod.stdAddChar ω).re y)
          (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω)) := by
  have h := coefficient_deriv_pairing_linearSeries he hw hfull hv (CurvatureMeanTest.baseProfile w)
    (RawSpectral.full .Hp w 1 y) (RawSpectral.full .Up w (ZMod.stdAddChar ω).re y)
    (RawSpectral.full .Vp w (ZMod.stdAddChar ω).re y) (Real.arccos (Real.sqrt y)) ω
    (ActiveAngles.baseProfile_hasDerivAt_active hw hy)
    (U_hasDerivAt_rawUp hw (frequencyCoordinate_mem ω) hy)
    (V_hasDerivAt_rawVp hw (frequencyCoordinate_mem ω) hy)
  rw [← raw_U_eq_cosineSeries w _ hy,← raw_V_eq_sineSeries w _ hy,
    ActiveAngles.baseProfile_eq_raw w hy] at h
  exact h

/-- The actual derivative at the reflected angle has the correct odd/even
signs for the cosine and sine derivative rows. -/
theorem coefficient_deriv_linearValue_neg_raw {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (ω : ZMod N) :
    coefficient (fun k => ((deriv (fun z => CurvatureMeanTest.linearValue w v z k)
      (-Real.arccos (Real.sqrt y)):ℝ):ℂ)) ω =
      Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        (-((Real.cos (frequencyAngle ω/2):ℂ)*rowAction (derivativeRowU w (ZMod.stdAddChar ω).re y)
          (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω)-
         Complex.I*(Real.sin (frequencyAngle ω/2):ℂ)*rowAction (derivativeRowV w (ZMod.stdAddChar ω).re y)
          (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω))) := by
  have h := coefficient_deriv_pairing_linearSeries he hw hfull hv (CurvatureMeanTest.baseProfile w)
    (-RawSpectral.full .Hp w 1 y) (-RawSpectral.full .Up w (ZMod.stdAddChar ω).re y)
    (RawSpectral.full .Vp w (ZMod.stdAddChar ω).re y) (-Real.arccos (Real.sqrt y)) ω
    (hasDerivAt_even_neg (ActiveAngles.baseProfile_hasDerivAt_active hw hy) (ActiveAngles.baseProfile_even w))
    (hasDerivAt_even_neg (U_hasDerivAt_rawUp hw (frequencyCoordinate_mem ω) hy) (cosineSeries_neg w 1 _))
    (hasDerivAt_odd_neg (V_hasDerivAt_rawVp hw (frequencyCoordinate_mem ω) hy) (sineSeries_neg w 1 _))
  rw [cosineSeries_neg,sineSeries_neg,← raw_U_eq_cosineSeries w _ hy,← raw_V_eq_sineSeries w _ hy,
    ActiveAngles.baseProfile_even,ActiveAngles.baseProfile_eq_raw w hy] at h
  have hU : 2*(cj (-RawSpectral.full .Hp w 1 y)*RawSpectral.full .U w (ZMod.stdAddChar ω).re y+
      cj (RawSpectral.full .H w 1 y)*(-RawSpectral.full .Up w (ZMod.stdAddChar ω).re y)) =
      -derivativeRowU w (ZMod.stdAddChar ω).re y := by
    simp only [derivativeRowU,map_neg]
    ring
  have hV : (2*(cj (-RawSpectral.full .Hp w 1 y)*(-RawSpectral.full .V w (ZMod.stdAddChar ω).re y)+
      cj (RawSpectral.full .H w 1 y)*RawSpectral.full .Vp w (ZMod.stdAddChar ω).re y))*Complex.I =
      derivativeRowV w (ZMod.stdAddChar ω).re y := by
    simp only [derivativeRowV,map_neg]
    ring
  rw [hU,hV,rowAction_neg] at h
  exact h.trans (by ring)

/-- The reflected square of the actual angular derivative of `linearValue`
is exactly its real symmetric derivative-row form. -/
theorem reflected_linearValue_deriv_square {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (realMean (fun k => (deriv (fun z => CurvatureMeanTest.linearValue w v z k)
        (Real.arccos (Real.sqrt y)))^2)+
      realMean (fun k => (deriv (fun z => CurvatureMeanTest.linearValue w v z k)
        (-Real.arccos (Real.sqrt y)))^2))/2 =
      ∑ ω, hermitianQuadratic
        (SpectralFormulas.rowMatrix (ZMod.stdAddChar ω).re
          (derivativeRowU w (ZMod.stdAddChar ω).re y) (derivativeRowV w (ZMod.stdAddChar ω).re y)).a
        (SpectralFormulas.rowMatrix (ZMod.stdAddChar ω).re
          (derivativeRowU w (ZMod.stdAddChar ω).re y) (derivativeRowV w (ZMod.stdAddChar ω).re y)).b
        (SpectralFormulas.rowMatrix (ZMod.stdAddChar ω).re
          (derivativeRowU w (ZMod.stdAddChar ω).re y) (derivativeRowV w (ZMod.stdAddChar ω).re y)).c
        (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω) := by
  rw [realMean_sq_parseval,realMean_sq_parseval]
  simp_rw [coefficient_deriv_linearValue_raw he hw hfull hv hy,
    coefficient_deriv_linearValue_neg_raw he hw hfull hv hy,
    normSq_mul,normSq_half_phase,one_mul,normSq_neg]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  rw [reflected_rowAction_energy,← character_re_eq_cos]

end Erdos513.CyclicFourier
