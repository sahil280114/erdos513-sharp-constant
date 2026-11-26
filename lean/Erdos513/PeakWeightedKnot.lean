/- Reduction of the weighted tail bound for three local knots
(`WeightedTailBound`) to its Fourier-analytic form for one capped continuous
profile (`ProfileTailBound`, tex 465-497). The profile is the right-knot
profile indexed from its lower tie, rotated so that both ties have
coefficient `1`; the coefficient at `-E` is the middle knot's lower tie, of
size `β`, and the transported tail sits at the frequencies `jE`, `j≥1`.
(The paper reflects the profile; by the symmetry `V̂(m)=conj V̂(1-m)` the
unreflected frame is equivalent.)
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.PeakWeightedBound
import Erdos513.PeakRadialBessel
import Erdos513.PlateauGauges

namespace Erdos513.PeakWeighted
open Complex PlateauFourier ThreeKnotProfiles LocalKnotsDuality PeakRadial
open scoped Real
noncomputable section

variable {f : ℂ → ℂ}

/-- **Profile form of `eq:weighted`** (tex 465-497). For a continuous profile
`G` with `|G|≤C₁`, unit coefficients at `0` and `D`, and `|Ĝ(-E)|≤Y<1`,
`2Y²≤B₀G₀`, `D/g≥6`, `E/g≥7`: every finite combination of the coefficients
`Ĝ(jE)`, `j≥1`, with weights of size at most `|Ĝ(-E)|^j|cos((j+1/2)θ)|` is
bounded by `B_w(Y,cos(θ/2))`. -/
def ProfileTailBound : Prop :=
  ∀ (G : ℝ → ℂ), Continuous G → (∀ θ, ‖G θ‖≤cap) → ∀ (D E : ℕ),
    6≤D/Nat.gcd D E → 7≤E/Nat.gcd D E → coeff G 0=1 → coeff G (D:ℤ)=1 →
    ∀ (Y θ : ℝ), ‖coeff G (-(E:ℤ))‖≤Y → Y<1 → 2*Y^2≤B0*G0 → ∀ (N : ℕ) (w : ℕ → ℂ),
      (∀ j, ‖w j‖≤‖coeff G (-(E:ℤ))‖^(j+1)*|Real.cos (((j:ℝ)+1+1/2)*θ)|) →
      ‖∑ j ∈ Finset.range N, w j*coeff G (((j:ℤ)+1)*(E:ℤ))‖≤Bw Y (Real.cos (θ/2))

theorem periodic_profile (f : ℂ → ℂ) (r : ℝ) (n : ℕ) :
    Function.Periodic (profile f r n) (2*π) := by
  intro θ
  unfold profile PlateauEntireProjection.boundary
  rw [Fejer.periodic_character _ θ,periodic_circleMap 0 r θ]

theorem star_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖=1) : star z*z=1 := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  norm_num

theorem gauge_cancel (A c p sp χm χp : ℂ) (h1 : p*sp=1) (h2 : χm*χp=1) :
    A*c=A*(p*χm)*(sp*(χp*c)) := by
  linear_combination (-(A*c*(χm*χp)))*h1+(-(A*c))*h2

/-- The knot form of the weighted tail bound follows from its profile form. -/
theorem weightedTailBound_of_profile (h : ProfileTailBound) : WeightedTailBound := by
  intro f hf K C hC hcap h6 h7 Y θ hβ hY1 hY
  have hD0 : 0<K.gap 2 := K.gap_pos 2
  have hDne : (K.gap 2:ℂ)≠0 := by exact_mod_cast hD0.ne'
  have hp1 : ‖phase f (K.index 1)‖=1 := norm_phase (isMax_one_one K).1
  have hp2 : ‖phase f (K.index 2)‖=1 := norm_phase (isMax_two_two K).1
  have hp3 : ‖phase f (K.index 3)‖=1 := norm_phase (isMax_two_three K).1
  have hu : ‖phase f (K.index 2)*star (phase f (K.index 3))‖=1 := by
    rw [norm_mul,norm_star,hp2,hp3,mul_one]
  obtain ⟨b,hb⟩ := PlateauGauges.exists_character_angle hu
  have hχD : Fejer.character (K.gap 2:ℤ) (b/(K.gap 2:ℝ))=
      phase f (K.index 2)*star (phase f (K.index 3)) := by
    rw [←hb]
    unfold Fejer.character
    congr 1
    push_cast
    field_simp
  have hFc : Continuous (profile f (K.radius 2) (K.index 2)) :=
    continuous_profile hf.continuous _ _
  have hFp := periodic_profile f (K.radius 2) (K.index 2)
  obtain ⟨G,hGdef⟩ : ∃ G : ℝ → ℂ, G=PlateauBoundaryOperations.gauge
      (profile f (K.radius 2) (K.index 2)) (star (phase f (K.index 2)))
      (b/(K.gap 2:ℝ)) := ⟨_,rfl⟩
  have hGc : Continuous G := by
    rw [hGdef]
    exact PlateauBoundaryOperations.continuous_gauge hFc _ _
  have hGcap : ∀ θ, ‖G θ‖≤cap := by
    intro θ
    rw [hGdef]
    unfold PlateauBoundaryOperations.gauge
    rw [norm_mul,norm_star,hp2,one_mul]
    exact (profile_cap hf.continuous (K.radius_pos 2) (isMax_two_two K) (hcap 2) _ _).trans
      (by unfold cap; exact hC)
  have hGk : ∀ k : ℤ, coeff G k=star (phase f (K.index 2))*
      (Fejer.character k (b/(K.gap 2:ℝ))*coefficient f (K.radius 2) (K.index 2) k) := by
    intro k
    rw [hGdef,PlateauBoundaryOperations.coeff_gauge hFp,coeff_profile hf (K.radius_pos 2)]
  have hz := star_mul_self_of_norm_one hp2
  have hz3 := star_mul_self_of_norm_one hp3
  have hz' : phase f (K.index 2)*star (phase f (K.index 2))=1 := by
    rw [mul_comm]
    exact hz
  have hc0 : coefficient f (K.radius 2) (K.index 2) 0=phase f (K.index 2) := by
    have h0 := anchor_unit (K.radius_pos 2) (isMax_two_two K) (K.index 2)
    rwa [sub_self] at h0
  have hcD : coefficient f (K.radius 2) (K.index 2) (K.gap 2:ℤ)=phase f (K.index 3) := by
    have h0 := anchor_unit (K.radius_pos 2) (isMax_two_three K) (K.index 2)
    rwa [←gap_two_cast K] at h0
  have hG0 : coeff G 0=1 := by
    rw [hGk,Fejer.character_zero,one_mul,hc0,hz]
  have hGD : coeff G (K.gap 2:ℤ)=1 := by
    rw [hGk,hχD,hcD]
    calc star (phase f (K.index 2))*
          (phase f (K.index 2)*star (phase f (K.index 3))*phase f (K.index 3))
        =(star (phase f (K.index 2))*phase f (K.index 2))*
          (star (phase f (K.index 3))*phase f (K.index 3)) := by ring
      _=1 := by rw [hz,hz3,one_mul]
  have hGE : ‖coeff G (-(K.gap 1:ℤ))‖=β K := by
    rw [hGk,right_far_tie K,norm_mul,norm_mul,norm_mul,norm_star,hp2,Fejer.norm_character,
      hp1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (β_pos K)]
    ring
  have hterm : ∀ m : ℕ, upperWeight K θ m*
      coefficient f (K.radius 1) (K.index 1) (((m:ℤ)+2)*(K.gap 1:ℤ))=
      (upperWeight K θ m*((β K^(m+1):ℝ):ℂ)*(phase f (K.index 2)*
        Fejer.character (-(((m:ℤ)+1)*(K.gap 1:ℤ))) (b/(K.gap 2:ℝ))))*
        coeff G (((m:ℤ)+1)*(K.gap 1:ℤ)) := by
    intro m
    have hχ : Fejer.character (-(((m:ℤ)+1)*(K.gap 1:ℤ))) (b/(K.gap 2:ℝ))*
        Fejer.character (((m:ℤ)+1)*(K.gap 1:ℤ)) (b/(K.gap 2:ℝ))=1 := by
      rw [←Fejer.character_add,neg_add_cancel,Fejer.character_zero]
    rw [upper_transport K m,hGk]
    exact (mul_assoc _ _ _).symm.trans (gauge_cancel _ _ _ _ _ _ hz' hχ)
  have hwn : ∀ m : ℕ, ‖upperWeight K θ m*((β K^(m+1):ℝ):ℂ)*(phase f (K.index 2)*
      Fejer.character (-(((m:ℤ)+1)*(K.gap 1:ℤ))) (b/(K.gap 2:ℝ)))‖≤
      ‖coeff G (-(K.gap 1:ℤ))‖^(m+1)*|Real.cos (((m:ℝ)+1+1/2)*θ)| := by
    intro m
    rw [hGE,norm_mul,norm_mul,norm_mul,norm_upperWeight,hp2,Fejer.norm_character,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos (β_pos K) _)]
    apply le_of_eq
    ring
  unfold upperTail
  refine norm_tsum_le_of_partial (summable_upperTail hf K θ) (fun N => ?_)
  rw [Finset.sum_congr rfl (fun m _ => hterm m)]
  exact h G hGc hGcap (K.gap 2) (K.gap 1) h6 h7 hG0 hGD Y θ (by rw [hGE]; exact hβ) hY1 hY
    N _ hwn

end
end Erdos513.PeakWeighted
