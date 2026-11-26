/- The Section 10 model transport factors at an actual local configuration.
With `d=K.gap 1`, `E=K.gap 2` and model height/ceiling `h,r`, the model column
of mode `μ` carries the actual frequency `j` with `(d/h)·μ=j+s`, where `s=0`
on the repeated class and `s=d·r/h-E ≥ 0` on the dropped class. Hence the
model factors times a virtual pivot amplitude are the actual coefficients
times the forward attenuation `((r₀/r₂)^s,(r₁/r₂)^s,1)` about the last knot,
and the four anchors keep their actual unit phases.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8 and 10. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropModelCyclic
import Erdos513.LocalKnotsDuality

namespace Erdos513.DropModelTransport
open Complex SurrogateDModels DropParameters DropModelParameters DropModelCyclic
open LocalKnotsDuality
noncomputable section

variable {f : ℂ → ℂ}

/-! ### Model monomials are three-pivot transport factors -/

theorem pow_toNat (x : ℝ) {n : ℤ} (hn : 0≤n) : x^n.toNat=x^n := by
  rw [← zpow_natCast,Int.toNat_of_nonneg hn]

theorem exponents_factors (h : ℕ) (j : ℤ) (a b : ℝ) (k : Fin 3) :
    a^(exponents h j k).1*b^(exponents h j k).2=ThreeKnotTransport.factors a b h j k := by
  by_cases h0 : j≤0
  · have e1 : a^(-j).toNat=a^(-j) := pow_toNat a (by omega)
    have e2 : b^((h:ℤ)-j).toNat=b^((h:ℤ)-j) := pow_toNat b (by omega)
    fin_cases k <;> simp [exponents,ThreeKnotTransport.factors,h0,e1,e2]
  · by_cases h1 : j≤h
    · have e1 : a^j.toNat=a^j := pow_toNat a (by omega)
      have e2 : b^((h:ℤ)-j).toNat=b^((h:ℤ)-j) := pow_toNat b (by omega)
      fin_cases k <;> simp [exponents,ThreeKnotTransport.factors,h0,h1,e1,e2]
    · have e1 : a^j.toNat=a^j := pow_toNat a (by omega)
      have e2 : b^(j.toNat-h)=b^(j-(h:ℤ)) := by
        have hn : j.toNat-h=(j-(h:ℤ)).toNat := by omega
        rw [hn]
        exact pow_toNat b (by omega)
      fin_cases k <;> simp [exponents,ThreeKnotTransport.factors,h0,h1,e1,e2]

theorem factors_columns (m : Model) (v : Index) (a b : ℝ) (k : Fin 3) :
    SurrogateMonomialRows.factors (columns m v) a b k=
      ThreeKnotTransport.factors a b (height m) (mode m v) k :=
  exponents_factors (height m) (mode m v) a b k

theorem factors_pivot (m : Model) (v : Index) (a b : ℝ) :
    SurrogateMonomialRows.factors (columns m v) a b (columns m v).pivot=1 := by
  rw [factors_columns]
  exact ThreeKnotTransport.factor_pivot a b (height m) (mode m v)

/-! ### Frequencies, shift and attenuation -/

/-- Frequency, relative to `K.index 1`, of the model column `v`. -/
def frequency (K : LocalKnots f) (v : Index) : ℤ := residues K v.1+(K.gap 1:ℤ)*(v.2.val:ℤ)

theorem frequencies_eq (K : LocalKnots f) (v : Index) :
    frequencies (D:=K.gap 1) (residues K) v=frequency K v := rfl

/-- The exponent by which the model over-transports the dropped class:
`0` on class `F` and `d·r/h-E` on class `J`. -/
def shift (K : LocalKnots f) (i : Fin 2) : ℝ :=
  if i=0 then 0 else
    (ceiling (model K):ℝ)*((K.gap 1:ℝ)/(height (model K):ℝ))-(K.gap 2:ℝ)

theorem shift_zero (K : LocalKnots f) : shift K 0=0 := ite_eq_left rfl

theorem shift_nonneg (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) (i : Fin 2) :
    0≤shift K i := by
  unfold shift
  split_ifs
  · exact le_rfl
  · have hh : (0:ℝ)<(height (model K):ℝ) := by exact_mod_cast height_pos (model K)
    have hb : (K.gap 2:ℝ)*(height (model K):ℝ)≤(ceiling (model K):ℝ)*(K.gap 1:ℝ) := by
      exact_mod_cast ceiling_bound K h21
    rw [sub_nonneg,← mul_div_assoc,le_div_iff₀ hh]
    exact hb

/-- Forward attenuation about the last knot. -/
def atten (K : LocalKnots f) (i : Fin 2) : Fin 3 → ℝ :=
  ![(K.radius 0/K.radius 1)^shift K i*(K.radius 1/K.radius 2)^shift K i,
    (K.radius 1/K.radius 2)^shift K i,1]

theorem atten_zero (K : LocalKnots f) (i : Fin 2) : atten K i 0=
    (K.radius 0/K.radius 1)^shift K i*(K.radius 1/K.radius 2)^shift K i := rfl
theorem atten_one (K : LocalKnots f) (i : Fin 2) :
    atten K i 1=(K.radius 1/K.radius 2)^shift K i := rfl
theorem atten_two (K : LocalKnots f) (i : Fin 2) : atten K i 2=1 := rfl

theorem atten_class_zero (K : LocalKnots f) (l : Fin 3) : atten K 0 l=1 := by
  fin_cases l <;> simp [atten,shift_zero]

theorem atten_nonneg (K : LocalKnots f) (i : Fin 2) (l : Fin 3) : 0≤atten K i l := by
  have hA := Real.rpow_nonneg (ratio01_pos K).le (shift K i)
  have hB := Real.rpow_nonneg (ratio12_pos K).le (shift K i)
  fin_cases l
  · exact mul_nonneg hA hB
  · exact hB
  · exact zero_le_one

theorem atten_le_one (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) (i : Fin 2) (l : Fin 3) :
    atten K i l≤1 := by
  have hs := shift_nonneg K h21 i
  have hB0 := Real.rpow_nonneg (ratio12_pos K).le (shift K i)
  have hA := Real.rpow_le_one (ratio01_pos K).le (ratio01_lt_one K).le hs
  have hB := Real.rpow_le_one (ratio12_pos K).le (ratio12_lt_one K).le hs
  fin_cases l
  · have h := mul_le_mul hA hB hB0 zero_le_one
    rw [one_mul] at h
    exact h
  · exact hB
  · exact le_rfl

/-- The scaled model mode is the actual frequency plus the class shift. -/
theorem mode_scaled (K : LocalKnots f) (v : Index) :
    (K.gap 1:ℝ)/(height (model K):ℝ)*(mode (model K) v:ℝ)=
      (frequency K v:ℝ)+shift K v.1 := by
  have hh : (height (model K):ℝ)≠0 := by exact_mod_cast (height_pos (model K)).ne'
  have hdh : (K.gap 1:ℝ)/(height (model K):ℝ)*(height (model K):ℝ)=(K.gap 1:ℝ) :=
    div_mul_cancel₀ _ hh
  by_cases hi : v.1=0
  · simp only [mode,frequency,shift,residues,hi,ite_true]
    push_cast
    linear_combination ((v.2.val:ℝ)-10)*hdh
  · simp only [mode,frequency,shift,residues,hi,ite_false]
    push_cast
    linear_combination ((v.2.val:ℝ)-11)*hdh

/-! ### The attenuated transport identity -/

/-- Virtual pivot amplitude of the column `v`: the actual coefficient at the
pivot knot times the attenuation there. -/
def amplitude (K : LocalKnots f) (v : Index) : ℂ :=
  (atten K v.1 (columns (model K) v).pivot:ℂ)*
    knotCoefficients K (frequency K v) (columns (model K) v).pivot

theorem rpow_zpow_mul_rpow {x : ℝ} (hx : 0<x) (e : ℝ) (n m : ℤ) (s : ℝ)
    (h : e*(n:ℝ)+s=(m:ℝ)) : (x^e)^n*x^s=x^m := by
  rw [← Real.rpow_intCast,← Real.rpow_mul hx.le,← Real.rpow_add hx,h,Real.rpow_intCast]

/-- Model factor times virtual amplitude equals attenuation times the actual
coefficient: the hypothesis `hmodel` of
`LocalKnotsDuality.attenuated_margin_nonpos`. -/
theorem model_transport (K : LocalKnots f) (v : Index) (l : Fin 3) :
    amplitude K v*(SurrogateMonomialRows.factors (columns (model K) v) (a K) (b K) l:ℂ)=
      (atten K v.1 l:ℂ)*knotCoefficients K (frequency K v) l := by
  have hmu := mode_scaled K v
  have hh : (height (model K):ℝ)≠0 := by exact_mod_cast (height_pos (model K)).ne'
  have hdh : (K.gap 1:ℝ)/(height (model K):ℝ)*(height (model K):ℝ)=(K.gap 1:ℝ) :=
    div_mul_cancel₀ _ hh
  have r01 : atten K v.1 1*(K.radius 0/K.radius 1)^(-(frequency K v))=
      (a K)^(-(mode (model K) v))*atten K v.1 0 := by
    have e := rpow_zpow_mul_rpow (ratio01_pos K) ((K.gap 1:ℝ)/(height (model K):ℝ))
      (-(mode (model K) v)) (-(frequency K v)) (shift K v.1)
      (by push_cast; linear_combination (-1:ℝ)*hmu)
    rw [atten_one,atten_zero,← e]
    unfold DropParameters.a
    ring
  have r12 : atten K v.1 2*(K.radius 1/K.radius 2)^((K.gap 1:ℤ)-frequency K v)=
      (b K)^((height (model K):ℤ)-mode (model K) v)*atten K v.1 1 := by
    have e := rpow_zpow_mul_rpow (ratio12_pos K) ((K.gap 1:ℝ)/(height (model K):ℝ))
      ((height (model K):ℤ)-mode (model K) v) ((K.gap 1:ℤ)-frequency K v) (shift K v.1)
      (by push_cast; linear_combination hdh-hmu)
    rw [atten_two,atten_one,← e]
    unfold DropParameters.b
    ring
  have h01 : ((atten K v.1 1:ℝ):ℂ)*knotCoefficients K (frequency K v) 1=
      (((a K)^(-(mode (model K) v)):ℝ):ℂ)*
        (((atten K v.1 0:ℝ):ℂ)*knotCoefficients K (frequency K v) 0) := by
    have ht : knotCoefficients K (frequency K v) 1=
        (((K.radius 0/K.radius 1)^(-(frequency K v)):ℝ):ℂ)*
          knotCoefficients K (frequency K v) 0 :=
      ThreeKnotProfiles.same_anchor_transport (K.radius_pos 0) (K.radius_pos 1)
        (isMax_zero_one K) (isMax_one_one K) (frequency K v)
    rw [ht,← mul_assoc,← Complex.ofReal_mul,r01,Complex.ofReal_mul,mul_assoc]
  have h12 : ((atten K v.1 2:ℝ):ℂ)*knotCoefficients K (frequency K v) 2=
      (((b K)^((height (model K):ℤ)-mode (model K) v):ℝ):ℂ)*
        (((atten K v.1 1:ℝ):ℂ)*knotCoefficients K (frequency K v) 1) := by
    have ht : knotCoefficients K (frequency K v) 2=
        (((K.radius 1/K.radius 2)^((K.gap 1:ℤ)-frequency K v):ℝ):ℂ)*
          knotCoefficients K (frequency K v) 1 := by
      have h := ThreeKnotProfiles.shared_anchor_transport (K.radius_pos 1) (K.radius_pos 2)
        (isMax_one_two K) (isMax_two_two K) (K.index 1) (frequency K v)
      rw [← gap_one_cast K] at h
      exact h
    rw [ht,← mul_assoc,← Complex.ofReal_mul,r12,Complex.ofReal_mul,mul_assoc]
  have h := ThreeKnotTransport.factors_transport (a K) (b K) (height (model K))
    (mode (model K) v) (a_pos K).ne' (b_pos K).ne'
    (fun l => ((atten K v.1 l:ℝ):ℂ)*knotCoefficients K (frequency K v) l) h01 h12 l
  rw [factors_columns]
  exact h.symm

/-! ### The four anchors -/

theorem mode_zero (m : Model) (n : Fin 19) :
    mode m (0,n)=(height m:ℤ)*((n.val:ℤ)-10) := by
  simp only [mode,ite_true,add_zero]

theorem mode_one (m : Model) (n : Fin 19) :
    mode m (1,n)=(height m:ℤ)*((n.val:ℤ)-10)+((ceiling m:ℤ)-(height m:ℤ)) := by
  have h10 : (1:Fin 2)≠0 := by decide
  simp only [mode,h10,ite_false]

theorem frequency_zero (K : LocalKnots f) (n : Fin 19) :
    frequency K (0,n)=(K.gap 1:ℤ)*((n.val:ℤ)-10) := by
  simp only [frequency,residues,ite_true]
  ring

theorem frequency_one (K : LocalKnots f) (n : Fin 19) :
    frequency K (1,n)=(K.gap 1:ℤ)*((n.val:ℤ)-10)+(K.gap 2:ℤ)-(K.gap 1:ℤ) := by
  have h10 : (1:Fin 2)≠0 := by decide
  simp only [frequency,residues,h10,ite_false]
  ring

/-- A column whose pivot knot has its frequency on an active index, with
unattenuated pivot, has that index's unit phase as amplitude. -/
theorem amplitude_of_anchor (K : LocalKnots f) (v : Index) (l : Fin 3) (i : Fin 4)
    (hpiv : (columns (model K) v).pivot=l) (hatt : atten K v.1 l=1)
    (hmax : Mt51a.IsMax f (K.radius l) (K.index i))
    (hfreq : frequency K v=(K.index i:ℤ)-(K.index 1:ℤ)) :
    amplitude K v=ThreeKnotProfiles.phase f (K.index i) := by
  unfold amplitude
  rw [hpiv,hatt,hfreq,knotCoefficients_of_isMax K l hmax,Complex.ofReal_one,one_mul]

theorem amplitude_anchor9 (K : LocalKnots f) (h01 : K.gap 0=K.gap 1) (n : Fin 19)
    (hn : n.val=9) : amplitude K (0,n)=ThreeKnotProfiles.phase f (K.index 0) := by
  refine amplitude_of_anchor K (0,n) 0 0 ?_ (atten_class_zero K 0) (isMax_zero_zero K) ?_
  · change ThreeKnotTransport.pivot (height (model K)) (mode (model K) (0,n))=0
    rw [mode_zero,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_left (by omega)]
  · rw [frequency_zero,hn]
    have hg := gap_zero_cast K
    omega

theorem amplitude_anchor10 (K : LocalKnots f) (n : Fin 19) (hn : n.val=10) :
    amplitude K (0,n)=ThreeKnotProfiles.phase f (K.index 1) := by
  refine amplitude_of_anchor K (0,n) 0 1 ?_ (atten_class_zero K 0) (isMax_zero_one K) ?_
  · change ThreeKnotTransport.pivot (height (model K)) (mode (model K) (0,n))=0
    rw [mode_zero,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_left (by omega)]
  · rw [frequency_zero,hn]
    omega

theorem amplitude_anchor11 (K : LocalKnots f) (n : Fin 19) (hn : n.val=11) :
    amplitude K (0,n)=ThreeKnotProfiles.phase f (K.index 2) := by
  have hh := height_pos (model K)
  refine amplitude_of_anchor K (0,n) 1 2 ?_ (atten_class_zero K 1) (isMax_one_two K) ?_
  · change ThreeKnotTransport.pivot (height (model K)) (mode (model K) (0,n))=1
    rw [mode_zero,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  · rw [frequency_zero,hn]
    have hg := gap_one_cast K
    omega

theorem amplitude_anchor12 (K : LocalKnots f) (n : Fin 19) (hn : n.val=12) :
    amplitude K (1,n)=ThreeKnotProfiles.phase f (K.index 3) := by
  have hh := height_pos (model K)
  have hr := ceiling_pos (model K)
  refine amplitude_of_anchor K (1,n) 2 3 ?_ (atten_two K 1) (isMax_two_three K) ?_
  · change ThreeKnotTransport.pivot (height (model K)) (mode (model K) (1,n))=2
    rw [mode_one,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [frequency_one,hn]
    have hg1 := gap_one_cast K
    have hg2 := gap_two_cast K
    omega

end
end Erdos513.DropModelTransport
