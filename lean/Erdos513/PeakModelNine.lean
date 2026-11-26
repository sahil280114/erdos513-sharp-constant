/- The Section 9 model inequality for the ninth Table S model (coincident
classes `F,J`, order at least four) at an actual local configuration with
`d+D=E`. Here `h=8`, `u=d/E`, and the model's real exponents `8n`, `8(n-u)` are
the actual frequencies `En`, `En-d` in units of `E/8`. So the model factors at
`a=(r₀/r₁)^(E/8)`, `b=(r₁/r₂)^(E/8)` are the actual radial factors (real powers
identified with integer powers of the radius ratios) and the model pivots are
the actual pivots: there is no attenuation. Gauge and phase `ν=e^{iπt}` are
those of the coincident integer models. The cyclic cap is a hypothesis.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 9.2-9.3 (with Section 8). Reused Lean
foundations: Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakModelTwo
import Erdos513.SurrogateS9Model

namespace Erdos513.PeakModelNine
open Complex SurrogateNorms SurrogateCoefficientMean SurrogateTransport
open SurrogateFourierDuality LocalKnotsDuality DropModelGauge
open PeakModelParameters PeakModelTwo SurrogateS9Model
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

/-! ### Parameters -/

/-- `u=d/E`: the left gap in units of the middle gap. -/
def u (K : LocalKnots f) : ℝ := (K.gap 0:ℝ)/(K.gap 1:ℝ)

/-- Parameter point `(a,b,u,t)` of the ninth model, with `a=(r₀/r₁)^(E/8)`,
`b=(r₁/r₂)^(E/8)`, `u=d/E` and `ν` or its conjugate equal to `e^{iπt}`. -/
def point (K : LocalKnots f) : Fin 4 → ℝ := ![a K 8,b K 8,u K,t K]

theorem gap_mul_u (K : LocalKnots f) : (K.gap 1:ℝ)*u K=(K.gap 0:ℝ) :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (K.gap_pos 1).ne')

theorem u_pos (K : LocalKnots f) : 0<u K :=
  div_pos (Nat.cast_pos.mpr (K.gap_pos 0)) (Nat.cast_pos.mpr (K.gap_pos 1))

theorem u_lt_one (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1) : u K<1 := by
  have h2 := K.gap_pos 2
  have hlt : K.gap 0<K.gap 1 := by omega
  unfold u
  rw [div_lt_one (Nat.cast_pos.mpr (K.gap_pos 1))]
  exact Nat.cast_lt.mpr hlt

/-- The orientation `d≤D` of the paper is `u≤1/2`. -/
theorem u_le_half (K : LocalKnots f) (h : 2*K.gap 0≤K.gap 1) : u K≤1/2 := by
  have hE : (0:ℝ)<(K.gap 1:ℝ) := Nat.cast_pos.mpr (K.gap_pos 1)
  have h' : 2*(K.gap 0:ℝ)≤(K.gap 1:ℝ) := by exact_mod_cast h
  unfold u
  rw [div_le_iff₀ hE]
  linarith

theorem point_mem (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1) (i : Fin 4) :
    point K i ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ i : Fin 4, ![a K 8,b K 8,u K,t K] i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    fin_cases i
    · exact ⟨(PeakModelParameters.a_pos K _).le,PeakModelParameters.a_le_one K _⟩
    · exact ⟨(PeakModelParameters.b_pos K _).le,PeakModelParameters.b_le_one K _⟩
    · exact ⟨(u_pos K).le,(u_lt_one K hsum).le⟩
    · exact t_mem K
  exact h i

/-! ### Real powers of the parameters as integer powers of the radius ratios -/

theorem a_rpow (K : LocalKnots f) {s : ℝ} {m : ℤ} (h : (K.gap 1:ℝ)/8*s=(m:ℝ)) :
    (a K 8)^s=(K.radius 0/K.radius 1)^m := by
  have h8 : (K.gap 1:ℝ)/((8:ℕ):ℝ)*s=(m:ℝ) := by
    rw [← h]
    norm_num
  unfold PeakModelParameters.a
  rw [← Real.rpow_mul (DropModelParameters.ratio01_pos K).le,h8,Real.rpow_intCast]

theorem b_rpow (K : LocalKnots f) {s : ℝ} {m : ℤ} (h : (K.gap 1:ℝ)/8*s=(m:ℝ)) :
    (b K 8)^s=(K.radius 1/K.radius 2)^m := by
  have h8 : (K.gap 1:ℝ)/((8:ℕ):ℝ)*s=(m:ℝ) := by
    rw [← h]
    norm_num
  unfold PeakModelParameters.b
  rw [← Real.rpow_mul (DropModelParameters.ratio12_pos K).le,h8,Real.rpow_intCast]

/-- The affine-exponent factors of a model frequency `c+d·x` are the integer
transport factors of the frequency `j`, provided `(E/8)(c+d·x)=j`, the two
pivot regimes agree, and real powers of `α,β` with exponent `s` are the integer
powers `A^m,B^m` whenever `(E/8)s=m`. -/
theorem factors_scaled {A B α β : ℝ} {E : ℕ}
    (hα : ∀ (s : ℝ) (m : ℤ), (E:ℝ)/8*s=(m:ℝ) → α^s=A^m)
    (hβ : ∀ (s : ℝ) (m : ℤ), (E:ℝ)/8*s=(m:ℝ) → β^s=B^m)
    (x : ℝ) (c d j : ℤ) (hj : (E:ℝ)/8*((c:ℝ)+(d:ℝ)*x)=(j:ℝ))
    (h0 : 4*c+d≤0 ↔ j≤0) (h1 : 4*c+d≤32 ↔ j≤(E:ℤ)) (k : Fin 3) :
    α^(((exponents c d k).p:ℝ)+((exponents c d k).dp:ℝ)*x)*
        β^(((exponents c d k).q:ℝ)+((exponents c d k).dq:ℝ)*x)=
      ThreeKnotTransport.factors A B E j k := by
  have z := hα (((0:ℤ):ℝ)+((0:ℤ):ℝ)*x) 0 (by simp)
  have z' := hβ (((0:ℤ):ℝ)+((0:ℤ):ℝ)*x) 0 (by simp)
  rw [zpow_zero] at z z'
  by_cases c0 : 4*c+d≤0
  · have e : exponents c d=(![⟨0,0,0,0⟩,⟨-c,-d,0,0⟩,⟨-c,-d,8-c,-d⟩] : Fin 3 → Exps) :=
      ite_eq_left c0
    have t : ThreeKnotTransport.factors A B E j=![1,A^(-j),A^(-j)*B^((E:ℤ)-j)] :=
      ite_eq_left (h0.mp c0)
    have eA := hα (((-c:ℤ):ℝ)+((-d:ℤ):ℝ)*x) (-j) (by push_cast; linear_combination (-1:ℝ)*hj)
    have eB := hβ (((8-c:ℤ):ℝ)+((-d:ℤ):ℝ)*x) ((E:ℤ)-j)
      (by push_cast; linear_combination (-1:ℝ)*hj)
    rw [e,t]
    rcases PeakModelThree.fin3_cases k with rfl|rfl|rfl
    · show α^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)*β^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)=1
      rw [z,z',mul_one]
    · show α^(((-c:ℤ):ℝ)+((-d:ℤ):ℝ)*x)*β^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)=A^(-j)
      rw [eA,z',mul_one]
    · show α^(((-c:ℤ):ℝ)+((-d:ℤ):ℝ)*x)*β^(((8-c:ℤ):ℝ)+((-d:ℤ):ℝ)*x)=A^(-j)*B^((E:ℤ)-j)
      rw [eA,eB]
  · by_cases c1 : 4*c+d≤32
    · have e : exponents c d=(![⟨c,d,0,0⟩,⟨0,0,0,0⟩,⟨0,0,8-c,-d⟩] : Fin 3 → Exps) :=
        (ite_eq_right c0).trans (ite_eq_left c1)
      have t : ThreeKnotTransport.factors A B E j=![A^j,1,B^((E:ℤ)-j)] :=
        (ite_eq_right (mt h0.mpr c0)).trans (ite_eq_left (h1.mp c1))
      have eA := hα ((c:ℝ)+(d:ℝ)*x) j hj
      have eB := hβ (((8-c:ℤ):ℝ)+((-d:ℤ):ℝ)*x) ((E:ℤ)-j)
        (by push_cast; linear_combination (-1:ℝ)*hj)
      rw [e,t]
      rcases PeakModelThree.fin3_cases k with rfl|rfl|rfl
      · show α^((c:ℝ)+(d:ℝ)*x)*β^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)=A^j
        rw [eA,z',mul_one]
      · show α^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)*β^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)=1
        rw [z,z',mul_one]
      · show α^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)*β^(((8-c:ℤ):ℝ)+((-d:ℤ):ℝ)*x)=B^((E:ℤ)-j)
        rw [z,eB,one_mul]
    · have e : exponents c d=(![⟨c,d,c-8,d⟩,⟨0,0,c-8,d⟩,⟨0,0,0,0⟩] : Fin 3 → Exps) :=
        (ite_eq_right c0).trans (ite_eq_right c1)
      have t : ThreeKnotTransport.factors A B E j=![A^j*B^(j-(E:ℤ)),B^(j-(E:ℤ)),1] :=
        (ite_eq_right (mt h0.mpr c0)).trans (ite_eq_right (mt h1.mpr c1))
      have eA := hα ((c:ℝ)+(d:ℝ)*x) j hj
      have eB := hβ (((c-8:ℤ):ℝ)+(d:ℝ)*x) (j-(E:ℤ)) (by push_cast; linear_combination hj)
      rw [e,t]
      rcases PeakModelThree.fin3_cases k with rfl|rfl|rfl
      · show α^((c:ℝ)+(d:ℝ)*x)*β^(((c-8:ℤ):ℝ)+(d:ℝ)*x)=A^j*B^(j-(E:ℤ))
        rw [eA,eB]
      · show α^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)*β^(((c-8:ℤ):ℝ)+(d:ℝ)*x)=B^(j-(E:ℤ))
        rw [z,eB,one_mul]
      · show α^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)*β^(((0:ℤ):ℝ)+((0:ℤ):ℝ)*x)=1
        rw [z,z',mul_one]

/-- The model pivot is the integer pivot when the two regimes agree. -/
theorem pivot_scaled (E : ℕ) (c d j : ℤ) (h0 : 4*c+d≤0 ↔ j≤0) (h1 : 4*c+d≤32 ↔ j≤(E:ℤ)) :
    SurrogateS9Model.pivot c d=ThreeKnotTransport.pivot E j := by
  unfold SurrogateS9Model.pivot ThreeKnotTransport.pivot
  by_cases c0 : 4*c+d≤0
  · rw [ite_eq_left c0,ite_eq_left (h0.mp c0)]
  · rw [ite_eq_right c0,ite_eq_right (mt h0.mpr c0)]
    by_cases c1 : 4*c+d≤32
    · rw [ite_eq_left c1,ite_eq_left (h1.mp c1)]
    · rw [ite_eq_right c1,ite_eq_right (mt h1.mpr c1)]

/-- For `0≤δ<E`: `Ek-δ≤Em` exactly when `k≤m`. -/
theorem scaled_le_iff {E δ k : ℤ} (h0 : 0≤δ) (hE : δ<E) (m : ℤ) : E*k-δ≤E*m ↔ k≤m := by
  have hE0 : 0≤E := by omega
  constructor
  · intro h
    by_contra hk
    have h1 : E*(m+1)≤E*k := mul_le_mul_of_nonneg_left (by omega) hE0
    have h2 : E*(m+1)=E*m+E := by ring
    omega
  · intro hk
    have h1 : E*k≤E*m := mul_le_mul_of_nonneg_left hk hE0
    omega

/-! ### The columns of the ninth model at an actual configuration -/

section Columns
variable (K : LocalKnots f) (v : Index)

theorem modeSlope_F (hc : v.1=0) : modeSlope v=0 := ite_eq_left hc
theorem modeSlope_J (hc : v.1≠0) : modeSlope v=-8 := ite_eq_right hc

/-- The model frequency `8n` or `8(n-u)`, in units of `E/8`, is the actual
frequency `En` or `En-d`. -/
theorem scaled_mode : (K.gap 1:ℝ)/8*((modeConst v:ℝ)+(modeSlope v:ℝ)*u K)=
    (frequencies (D:=K.gap 1) (residues K) v:ℝ) := by
  have hu := gap_mul_u K
  by_cases hc : v.1=0
  · rw [freq_F K v hc,modeSlope_F v hc]
    unfold modeConst
    push_cast
    ring
  · rw [freq_J K v hc,modeSlope_J v hc]
    unfold modeConst
    push_cast
    linear_combination (-1:ℝ)*hu

/-- The model pivot regimes (decided at `u=1/4`) are the actual ones: both say
`n≤9`, respectively `n≤10`, because `0<d<E`. -/
theorem regimes (hlt : K.gap 0<K.gap 1) :
    (4*modeConst v+modeSlope v≤0 ↔ frequencies (D:=K.gap 1) (residues K) v≤0) ∧
      (4*modeConst v+modeSlope v≤32 ↔
        frequencies (D:=K.gap 1) (residues K) v≤(K.gap 1:ℤ)) := by
  have hE : (0:ℤ)<(K.gap 1:ℤ) := by exact_mod_cast K.gap_pos 1
  have hd0 : (0:ℤ)≤(K.gap 0:ℤ) := by omega
  have hdE : (K.gap 0:ℤ)<(K.gap 1:ℤ) := by exact_mod_cast hlt
  by_cases hc : v.1=0
  · have k0 := scaled_le_iff (E:=(K.gap 1:ℤ)) (k:=(v.2.val:ℤ)-9) le_rfl hE 0
    have k1 := scaled_le_iff (E:=(K.gap 1:ℤ)) (k:=(v.2.val:ℤ)-9) le_rfl hE 1
    rw [freq_F K v hc,modeSlope_F v hc]
    unfold modeConst
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,⟨fun h => ?_,fun h => ?_⟩⟩
    · have h' := k0.mpr (by omega)
      omega
    · have h' := k0.mp (by omega)
      omega
    · have h' := k1.mpr (by omega)
      omega
    · have h' := k1.mp (by omega)
      omega
  · have k0 := scaled_le_iff (E:=(K.gap 1:ℤ)) (k:=(v.2.val:ℤ)-9) hd0 hdE 0
    have k1 := scaled_le_iff (E:=(K.gap 1:ℤ)) (k:=(v.2.val:ℤ)-9) hd0 hdE 1
    rw [freq_J K v hc,modeSlope_J v hc]
    unfold modeConst
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,⟨fun h => ?_,fun h => ?_⟩⟩
    · have h' := k0.mpr (by omega)
      omega
    · have h' := k0.mp (by omega)
      omega
    · have h' := k1.mpr (by omega)
      omega
    · have h' := k1.mp (by omega)
      omega

/-- The model pivot is the actual pivot. -/
theorem pivot_eq (hlt : K.gap 0<K.gap 1) : (columns v).pivot=
    ThreeKnotTransport.pivot (K.gap 1) (frequencies (D:=K.gap 1) (residues K) v) :=
  pivot_scaled (K.gap 1) (modeConst v) (modeSlope v) _ (regimes K v hlt).1 (regimes K v hlt).2

/-- The model factors at the actual parameters are the actual radial factors. -/
theorem factors_eq (hlt : K.gap 0<K.gap 1) (l : Fin 3) :
    factors (columns v) (a K 8) (b K 8) (u K) l=
      ThreeKnotTransport.factors (K.radius 0/K.radius 1) (K.radius 1/K.radius 2) (K.gap 1)
        (frequencies (D:=K.gap 1) (residues K) v) l :=
  factors_scaled (A:=K.radius 0/K.radius 1) (B:=K.radius 1/K.radius 2) (α:=a K 8) (β:=b K 8)
    (E:=K.gap 1) (fun _ _ h => a_rpow K h) (fun _ _ h => b_rpow K h) (u K) (modeConst v)
    (modeSlope v) _ (scaled_mode K v) (regimes K v hlt).1 (regimes K v hlt).2 l

theorem piv_nine (hn : v.2.val=9) : (columns v).pivot=0 := by
  change SurrogateS9Model.pivot (modeConst v) (modeSlope v)=0
  unfold SurrogateS9Model.pivot modeConst
  by_cases hc : v.1=0
  · rw [modeSlope_F v hc,hn,ite_eq_left (by omega)]
  · rw [modeSlope_J v hc,hn,ite_eq_left (by omega)]

theorem piv_ten (hc : v.1=0) (hn : v.2.val=10) : (columns v).pivot=1 := by
  change SurrogateS9Model.pivot (modeConst v) (modeSlope v)=1
  unfold SurrogateS9Model.pivot modeConst
  rw [modeSlope_F v hc,hn,ite_eq_right (by omega),ite_eq_left (by omega)]

theorem piv_eleven (hc : v.1=1) (hn : v.2.val=11) : (columns v).pivot=2 := by
  have hc' : v.1≠0 := by rw [hc]; decide
  change SurrogateS9Model.pivot (modeConst v) (modeSlope v)=2
  unfold SurrogateS9Model.pivot modeConst
  rw [modeSlope_J v hc',hn,ite_eq_right (by omega),ite_eq_right (by omega)]

end Columns

/-! ### The model inequality -/

/-- The ninth Table S margin in transported-row form. -/
theorem complexMargin9_eq (raw : Fin 3 → Index → ℂ) (p : Fin 4 → ℝ) :
    complexMargin9 raw p=
      SurrogateTransport.numerator (fun v => factors (columns v) (p 0) (p 1) (p 2))
          (fun v => (columns v).known) raw-
        (171/100)*∑ l, value sampleNorm (WithLp.toLp 2
          (testRows (fun v => factors (columns v) (p 0) (p 1) (p 2))
            (fun v => (columns v).pivot) (fun v => (columns v).known)
            (flagPhase (fun v => (columns v).phase) (SurrogateMonomialRows.phase (p 3)))
            raw l)) := rfl

/-- The margin with the model phases `1,1,1,ν` on the anchors `F₀,F₁,J₀,J₂`. -/
theorem margin_nu (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hcyc : CyclicCap (D:=K.gap 1) sampleNorm (residues K))
    (hsum : K.gap 0+K.gap 2=K.gap 1) (hcap : K.Capped (171/100))
    (raw : Fin 3 → Index → ℂ) :
    SurrogateTransport.numerator (fun v => factors (columns v) (a K 8) (b K 8) (u K))
        (fun v => (columns v).known) raw-
      (171/100)*∑ l, value sampleNorm (WithLp.toLp 2
        (testRows (fun v => factors (columns v) (a K 8) (b K 8) (u K))
          (fun v => (columns v).pivot) (fun v => (columns v).known)
          (flagPhase (fun v => (columns v).phase) (nu K)) raw l))≤0 := by
  have hlt : K.gap 0<K.gap 1 := by
    have h2 := K.gap_pos 2
    omega
  refine margin_twist sampleNorm (171/100)
    (fun v => factors (columns v) (a K 8) (b K 8) (u K))
    (fun v => (columns v).pivot) (fun v => (columns v).known)
    (flagPhase (fun v => (columns v).phase) (nu K))
    (gaugeConst K) (norm_gaugeConst K) (Complex.arg (PeakModelThree.rot K)) ?_ raw
  intro raw'
  refine attenuated_margin_nonpos (D:=K.gap 1) hf K (residues K) sampleNorm hcyc
    (fun v => factors (columns v) (a K 8) (b K 8) (u K))
    (fun v => (columns v).pivot) (fun v => (columns v).known)
    (fun v => gaugeConst K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (PeakModelThree.rot K))*
      flagPhase (fun v => (columns v).phase) (nu K) v)
    (fun v => knotCoefficients K (frequencies (D:=K.gap 1) (residues K) v) (columns v).pivot)
    raw' (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun v => factors_pivot v _ _ _) (norm_gaugePhase K _) ?_ ?_ hcap
  · intro v hv
    exact gauge_known K hsum (fun v => (columns v).phase) (fun v => (columns v).pivot) v
      decide_eq_true_iff (of_decide_eq_true hv) (piv_nine v) (piv_ten v) (piv_eleven v)
  · intro v l
    rw [factors_eq K v hlt l,pivot_eq K v hlt,Complex.ofReal_one,one_mul]
    exact (actual_transport K _ l).symm

/-- **Section 9, equation (testmargin) for the ninth Table S model.** For an
actual local configuration with `d+D=E` and all three normalized knot norms at
most `C₁=171/100`, if the cyclic scalar test of the two residue classes modulo
`E=K.gap 1` is bounded by the model's sample norm (complete graph, weight
`1/4`), then every complex raw row has nonpositive margin at the actual
parameter point `(a,b,u,t)`, `u=d/E`. -/
theorem peak_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hcyc : CyclicCap (D:=K.gap 1) sampleNorm (residues K))
    (hsum : K.gap 0+K.gap 2=K.gap 1) (hcap : K.Capped (171/100)) :
    ∀ raw : Fin 3 → Index → ℂ, complexMargin9 raw (point K)≤0 := by
  intro raw
  rw [complexMargin9_eq]
  change SurrogateTransport.numerator (fun v => factors (columns v) (a K 8) (b K 8) (u K))
        (fun v => (columns v).known) raw-
      (171/100)*∑ l, value sampleNorm (WithLp.toLp 2
        (testRows (fun v => factors (columns v) (a K 8) (b K 8) (u K))
          (fun v => (columns v).pivot) (fun v => (columns v).known)
          (flagPhase (fun v => (columns v).phase) (SurrogateMonomialRows.phase (t K)))
          raw l))≤0
  rcases le_total 0 (nu K).im with him|him
  · rw [phase_t_of_im_nonneg K him]
    exact margin_nu hf K hcyc hsum hcap raw
  · rw [phase_t_of_im_nonpos K him,flagPhase_conj]
    exact margin_conj sampleNorm (171/100)
      (fun v => factors (columns v) (a K 8) (b K 8) (u K))
      (fun v => (columns v).pivot) (fun v => (columns v).known)
      (flagPhase (fun v => (columns v).phase) (nu K))
      (fun raw' => margin_nu hf K hcyc hsum hcap raw') raw

end
end Erdos513.PeakModelNine
