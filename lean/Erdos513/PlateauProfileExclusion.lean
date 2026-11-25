/- Exclusion of the actual modified two-radius vector profiles in Section 6
of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1. This combines the
proved analytic scalar obstruction and both genuine multiplication bounds
with the complete exact Gram certificate. Prepared with AI assistance. -/
import Erdos513.PlateauScalarTransport
import Erdos513.Certificates.PlateauMatrix

namespace Erdos513.PlateauProfileExclusion

open Complex PlateauFourier PlateauSchur PlateauTailEnergy PlateauGram
open scoped Real Matrix
noncomputable section

theorem scalar_cap_of_two {F G : ℝ → ℂ}
    (hcap : ∀ θ, ‖F θ‖^2+‖G θ‖^2 ≤ PlateauP.cap^2) (θ : ℝ) : ‖F θ‖ ≤ PlateauP.cap := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num [PlateauP.cap])).mp
  nlinarith [hcap θ,sq_nonneg ‖G θ‖]

theorem abs_le_of_coeff {F : ℝ → ℂ} {v : ℝ} {k : ℤ}
    (hc : coeff F k=(v:ℂ)) (hu : ‖coeff F k‖ ≤ 1) : |v| ≤ 1 := by
  simpa only [hc,Complex.norm_real,Real.norm_eq_abs] using hu

theorem compression_before_shift {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (hcap : ∀ θ, ‖F θ‖^2+‖G θ‖^2 ≤ PlateauP.cap^2) (r : Row)
    (hfirst : ∀ k : Fin 4, coeff F ((k:ℤ)-1)=(PlateauAnalyticCompression.first r k:ℂ))
    (hsecond : ∀ k : Fin 4, coeff G ((k:ℤ)-1)=(PlateauAnalyticCompression.second r k:ℂ))
    (hFn : ∀ k : ℤ, k<0 → coeff F k=0)
    (hGn : ∀ k : ℤ, k< -1 → coeff G k=0) :
    PlateauGram.CompressionBound PlateauP.cap r := by
  apply PlateauAnalyticCompression.compressionBound_of_boundary_cap
    (f:=fun θ => Fejer.character 1 θ*F θ) (g:=fun θ => Fejer.character 1 θ*G θ)
    ((Fejer.continuous_character 1).mul hF) ((Fejer.continuous_character 1).mul hG)
    (fun θ => by simpa only [norm_mul,Fejer.norm_character,one_mul] using hcap θ)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k
    rw [coeff_character_mul]
    exact hfirst k
  · intro k
    rw [coeff_character_mul]
    exact hsecond k
  · rw [coeff_character_mul]
    exact hFn _ (by norm_num)
  · rw [coeff_character_mul]
    exact hFn _ (by norm_num)
  · rw [coeff_character_mul]
    exact hGn _ (by norm_num)
  · rw [coeff_character_mul]
    exact hGn _ (by norm_num)

/-- All fields are concrete boundary functions, their Fourier coefficients,
and pointwise caps. There is no assumed numerical certificate inequality. -/
structure Profiles where
  F : ℝ → ℂ
  G : ℝ → ℂ
  H : ℝ → ℂ
  J : ℝ → ℂ
  hF : Continuous F
  hG : Continuous G
  hH : Continuous H
  hJ : Continuous J
  periodicF : Function.Periodic F (2*π)
  x : ℝ
  β : ℝ
  a : ℝ
  c : ℝ
  e : ℝ
  g : ℝ
  u : ℝ
  x_pos : 0<x
  x_lt_beta : x<β
  beta_lt_one : β<1
  rcap : ∀ θ, ‖F θ‖^2+‖G θ‖^2 ≤ PlateauP.cap^2
  scap : ∀ θ, ‖H θ‖^2+‖J θ‖^2 ≤ PlateauP.cap^2
  rinitial : InitialCoefficients F c u
  sinitial : TransportCoefficients H J x c u
  Fneg : ∀ k : ℤ, k<0 → coeff F k=0
  Hneg : ∀ k : ℤ, k<0 → coeff H k=0
  Gneg : ∀ k : ℤ, k< -1 → coeff G k=0
  Jneg : ∀ k : ℤ, k< -1 → coeff J k=0
  Gminus : coeff G (-1)=(g:ℂ)
  Gzero : coeff G 0=(a:ℂ)
  Gone : coeff G 1=(β:ℂ)
  Gtwo : coeff G 2=(e:ℂ)
  Jminus : coeff J (-1)=((x^2*g/β:ℝ):ℂ)
  Jzero : coeff J 0=((x*a/β:ℝ):ℂ)
  Jtwo : coeff J 2=((e/(x*β):ℝ):ℂ)
  transport : ∀ n : ℕ, coeff F ((n:ℤ)+4)=coeff H ((n:ℤ)+4)*(x:ℂ)^(n+3)
  unitF : ∀ k, ‖coeff F k‖ ≤ 1
  unitG : ∀ k, ‖coeff G k‖ ≤ 1
  unitH : ∀ k, ‖coeff H k‖ ≤ 1
  unitJ : ∀ k, ‖coeff J k‖ ≤ 1

theorem Profiles.first_compression (p : Profiles) :
    PlateauGram.CompressionBound PlateauP.cap ⟨p.g,1,p.a,1,p.β,p.c,p.e⟩ := by
  apply compression_before_shift p.hF p.hG p.rcap _ _ _ p.Fneg p.Gneg
  · intro k
    fin_cases k <;> norm_num [PlateauAnalyticCompression.first,p.rinitial.zero,p.rinitial.one,
      p.rinitial.two,p.Fneg (-1) (by norm_num)]
  · intro k
    fin_cases k <;> norm_num [PlateauAnalyticCompression.second,p.Gminus,p.Gzero,p.Gone,p.Gtwo]

theorem Profiles.second_compression (p : Profiles) :
    PlateauGram.CompressionBound PlateauP.cap
      ⟨p.x^2*p.g/p.β,p.x,p.x*p.a/p.β,1,1,p.c/p.x,p.e/(p.x*p.β)⟩ := by
  apply compression_before_shift p.hH p.hJ p.scap _ _ _ p.Hneg p.Jneg
  · intro k
    fin_cases k <;> norm_num [PlateauAnalyticCompression.first,p.sinitial.zero,p.sinitial.one,
      p.sinitial.two,p.Hneg (-1) (by norm_num)]
  · intro k
    fin_cases k <;> norm_num [PlateauAnalyticCompression.second,p.Jminus,p.Jzero,
      p.sinitial.other_tie,p.Jtwo]

/-- There are no modified plateau vector profiles with the source cap.
Both scalar and six-parameter exclusions have their analytic premises
proved from the actual boundary functions. -/
theorem Profiles.impossible (p : Profiles) : False := by
  have hcapF := scalar_cap_of_two p.rcap
  have hu : p.u ∈ Set.Icc (-1:ℝ) 1 :=
    abs_le.mp (abs_le_of_coeff p.rinitial.three (p.unitF 3))
  have hxl := PlateauScalarTransport.x_gt_lower_of_boundary_profiles p.hF p.hH p.hJ
    p.periodicF p.Fneg p.x_pos (p.x_lt_beta.trans p.beta_lt_one) hcapF p.scap
    p.rinitial p.sinitial p.transport hu
  have hschur := schur_of_boundary_cap p.hF hcapF p.rinitial
  have hc := PlateauParameterBounds.c_bounds hschur.1
  have hr := remainder_nonneg p.hH p.hJ p.scap p.sinitial
  have he : p.x^2+p.c^2/p.x^2 ≤ PlateauP.cap^2-2 := by
    have hn : 0 ≤ p.u^2/p.x^4 := div_nonneg (sq_nonneg _) (pow_nonneg p.x_pos.le _)
    unfold PlateauTailEnergy.remainder at hr
    linarith
  have hxu := PlateauParameterBounds.x_lt_upper p.x_pos hschur.1 he
  have hβe := two_bessel p.hF p.hG p.rcap {0,1} {1}
  norm_num [p.rinitial.zero,p.rinitial.one,p.Gone,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hβe
  have hβu := PlateauParameterBounds.beta_lt_upper (p.x_pos.trans p.x_lt_beta).le
    (by linarith : 2+p.β^2 ≤ PlateauP.cap^2)
  apply Certificates.PlateauMatrixCertificate.compression_impossible p.x p.β p.a p.c p.e p.g
    ⟨hxl.le,hxu.le⟩ ⟨(hxl.trans p.x_lt_beta).le,hβu.le⟩ p.x_lt_beta.le
    (abs_le_of_coeff p.Gzero (p.unitG 0))
    _
    (abs_le_of_coeff p.Gtwo (p.unitG 2))
    (abs_le_of_coeff p.Gminus (p.unitG (-1)))
    (abs_le_of_coeff p.Jminus (p.unitJ (-1)))
    (abs_le_of_coeff p.Jzero (p.unitJ 0))
    (abs_le_of_coeff p.sinitial.two (p.unitH 2))
    (abs_le_of_coeff p.Jtwo (p.unitJ 2)) p.first_compression p.second_compression
  norm_num [PlateauParameterBounds.ell,PlateauP.a0,PlateauP.cap] at hc ⊢
  constructor <;> linarith [hc.1,hc.2]

end
end Erdos513.PlateauProfileExclusion
