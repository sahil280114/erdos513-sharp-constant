/- Coefficients of the reflected Taylor polynomial at the reversed knots.
The normalized coefficient of `z^m p(1/z)` at radius `r⁻¹` and frequency `j`
relative to the index `m-n` is the normalized coefficient of `f` at radius
`r` and frequency `-j` relative to `n`, as long as the truncation retains it.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 5.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.LocalKnotsReversal
import Erdos513.ThreeKnotProfiles

namespace Erdos513
open Filter MixedPolynomialReflection MixedTaylorTruncation

namespace LocalKnotsReversal
variable {f : ℂ → ℂ}

/-- Taylor coefficients of the reflected truncation. -/
theorem coeff_reflected (f : ℂ → ℂ) (m k : ℕ) :
    Mt51a.coeff (fun z => ((taylor f m).reflect m).eval z) k=
      if 0<k ∧ k≤m then Mt51a.coeff f (m-k) else 0 := by
  rw [coeff_eval,Polynomial.coeff_reflect,coeff_taylor]
  by_cases hk : k≤m
  · rw [Polynomial.revAt_le hk]
    by_cases h0 : 0<k
    · rw [ite_eq_left (by omega : m-k<m),ite_eq_left (⟨h0,hk⟩ : 0<k ∧ k≤m)]
    · rw [ite_eq_right (by omega : ¬m-k<m),ite_eq_right (fun h => h0 h.1 : ¬(0<k ∧ k≤m))]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : m<k),ite_eq_right (by omega : ¬k<m),
      ite_eq_right (fun h => hk h.2 : ¬(0<k ∧ k≤m))]

theorem maxTerm_reflected {r : ℝ} (hr : 0<r) {n m : ℕ} (hn : Mt51a.IsMax f r n)
    (hnm : n<m) :
    Mt51a.maxTerm (fun z => ((taylor f m).reflect m).eval z) r⁻¹=
      (r⁻¹)^m*Mt51a.maxTerm f r := by
  rw [reflected_maxTerm (taylor f m) m (natDegree_taylor_le f m) hr n
    (isMax_taylor hr.le hn hnm),maxTerm_taylor hr.le hn hnm]

/-- The two-sided coefficients: index `m-i` of the reflection is index `i` of `f`. -/
theorem cc_reflected (f : ℂ → ℂ) {r : ℝ} (hr : r≠0) (m : ℕ) (i : ℤ) :
    Mt51a.cc (fun z => ((taylor f m).reflect m).eval z) r⁻¹ ((m:ℤ)-i)=
      (((r⁻¹)^m:ℝ):ℂ)*(if i<m then Mt51a.cc f r i else 0) := by
  rcases lt_or_ge i 0 with hi | hi
  · obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0≤(m:ℤ)-i)
    have hkm : m<k := by omega
    rw [hk,Mt51a.cc_natCast,coeff_reflected,ite_eq_right (by omega : ¬(0<k ∧ k≤m)),zero_mul,
      ite_eq_left (by omega : i<(m:ℤ)),Mt51a.cc_of_neg r hi,mul_zero]
  · obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    by_cases ha : a<m
    · have h0 : ((r⁻¹)^(m-a):ℝ)=(r⁻¹)^m*r^a := inv_pow_sub r hr ha.le
      have h : ((r⁻¹:ℝ):ℂ)^(m-a)=(((r⁻¹)^m:ℝ):ℂ)*(r:ℂ)^a := by exact_mod_cast h0
      rw [ite_eq_left (by omega : (a:ℤ)<(m:ℤ)),show (m:ℤ)-(a:ℤ)=((m-a:ℕ):ℤ) by omega,
        Mt51a.cc_natCast,Mt51a.cc_natCast,coeff_reflected,
        ite_eq_left (by omega : 0<m-a ∧ m-a≤m),show m-(m-a)=a by omega,h]
      ring
    · rw [ite_eq_right (by omega : ¬(a:ℤ)<(m:ℤ)),mul_zero]
      rcases lt_or_eq_of_le (by omega : (m:ℤ)-(a:ℤ)≤0) with hlt | heq
      · exact Mt51a.cc_of_neg _ hlt
      · rw [show (m:ℤ)-(a:ℤ)=((0:ℕ):ℤ) by omega,Mt51a.cc_natCast,coeff_reflected,
          ite_eq_right (by omega : ¬(0<0 ∧ 0≤m)),zero_mul]

/-- Normalized coefficients reverse: frequency `j` relative to `m-n` at `r⁻¹`
is frequency `-j` relative to `n` at `r`. The truncation deletes exactly the
indices `≥ m` of `f`. -/
theorem coefficient_reflected {r : ℝ} (hr : 0<r) {n₀ m : ℕ} (hn₀ : Mt51a.IsMax f r n₀)
    (hn₀m : n₀<m) {n : ℕ} (hn : n≤m) (j : ℤ) :
    ThreeKnotProfiles.coefficient (fun z => ((taylor f m).reflect m).eval z) r⁻¹ (m-n) j=
      if (n:ℤ)-j<m then ThreeKnotProfiles.coefficient f r n (-j) else 0 := by
  have hp : (((r⁻¹)^m:ℝ):ℂ)≠0 := by exact_mod_cast (pow_pos (inv_pos.mpr hr) m).ne'
  unfold ThreeKnotProfiles.coefficient
  rw [show ((m-n:ℕ):ℤ)+j=(m:ℤ)-((n:ℤ)-j) by omega,cc_reflected f hr.ne' m,
    maxTerm_reflected hr hn₀ hn₀m]
  split_ifs with h
  · rw [Complex.ofReal_mul,show (n:ℤ)+-j=(n:ℤ)-j by omega]
    exact mul_div_mul_left _ _ hp
  · rw [mul_zero,zero_div]

theorem phase_reflected (f : ℂ → ℂ) {n m : ℕ} (hn : n<m) :
    ThreeKnotProfiles.phase (fun z => ((taylor f m).reflect m).eval z) (m-n)=
      ThreeKnotProfiles.phase f n := by
  unfold ThreeKnotProfiles.phase
  rw [coeff_reflected,ite_eq_left (by omega : 0<m-n ∧ m-n≤m),show m-(m-n)=n by omega]

end LocalKnotsReversal

namespace LocalKnots
variable {f : ℂ → ℂ}

/-- Normalized coefficients at the reversed knots, in any of the four tied frames. -/
theorem reversed_coefficient (K : LocalKnots f) (m : ℕ) (hm : K.index (Fin.last 3)<m)
    (l : Fin 3) (i : Fin 4) (j : ℤ) :
    ThreeKnotProfiles.coefficient (fun z => ((taylor f m).reflect m).eval z)
        ((K.reversed m hm).radius l) ((K.reversed m hm).index i) j=
      if (K.index i.rev:ℤ)-j<m then
        ThreeKnotProfiles.coefficient f (K.radius l.rev) (K.index i.rev) (-j) else 0 :=
  LocalKnotsReversal.coefficient_reflected (n:=K.index i.rev) (K.radius_pos l.rev)
    (K.lower_active l.rev) (lt_of_le_of_lt (K.index_le_last _) hm)
    (lt_of_le_of_lt (K.index_le_last _) hm).le j

theorem reversed_phase (K : LocalKnots f) (m : ℕ) (hm : K.index (Fin.last 3)<m)
    (i : Fin 4) :
    ThreeKnotProfiles.phase (fun z => ((taylor f m).reflect m).eval z)
        ((K.reversed m hm).index i)=ThreeKnotProfiles.phase f (K.index i.rev) :=
  LocalKnotsReversal.phase_reflected f (n:=K.index i.rev)
    (lt_of_le_of_lt (K.index_le_last _) hm)

/-- In the frame of the lower middle index: frequency `j` at the reversed knot
`l` is frequency `gap 1-j` of `f` at the knot `l.rev`. -/
theorem reversed_middle_coefficient (K : LocalKnots f) (m : ℕ)
    (hm : K.index (Fin.last 3)<m) (l : Fin 3) {j : ℤ} (hj : (K.index 2:ℤ)-j<m) :
    ThreeKnotProfiles.coefficient (fun z => ((taylor f m).reflect m).eval z)
        ((K.reversed m hm).radius l) ((K.reversed m hm).index 1) j=
      ThreeKnotProfiles.coefficient f (K.radius l.rev) (K.index 1) ((K.gap 1:ℤ)-j) := by
  have h := K.reversed_coefficient m hm l 1 j
  have h1 : (1:Fin 4).rev=2 := by decide
  have hs : (1:Fin 3).succ=(2:Fin 4) := by decide
  have hc : (1:Fin 3).castSucc=(1:Fin 4) := by decide
  have hg := K.gap_cast 1
  rw [hs,hc] at hg
  rw [h1,ite_eq_left hj] at h
  rw [h,ThreeKnotProfiles.change_index f (K.radius l.rev) (K.index 2) (K.index 1)]
  congr 1
  omega

/-- Finite Taylor reversal with the coefficient dictionary on a prescribed
frequency window `j ≥ -J` (original frequencies up to `gap 1+J` above the
lower middle index). -/
theorem exists_reversed_coefficients (hf : Differentiable ℂ f) (K : LocalKnots f)
    {C D : ℝ} (hCD : C<D) (hK : K.Capped C) (J : ℕ) :
    ∃ (g : ℂ → ℂ) (_ : Differentiable ℂ g) (K' : LocalKnots g), K'.Capped D ∧
      (∀ l : Fin 3, K'.gap l=K.gap l.rev) ∧
      (∀ l : Fin 3, K'.radius l=(K.radius l.rev)⁻¹) ∧
      (∀ i : Fin 4, ThreeKnotProfiles.phase g (K'.index i)=
        ThreeKnotProfiles.phase f (K.index i.rev)) ∧
      ∀ (l : Fin 3) (j : ℤ), -(J:ℤ)≤j →
        ThreeKnotProfiles.coefficient g (K'.radius l) (K'.index 1) j=
          ThreeKnotProfiles.coefficient f (K.radius l.rev) (K.index 1) ((K.gap 1:ℤ)-j) := by
  obtain ⟨m,⟨hm,hcap⟩,hJ⟩ := ((K.eventually_reversed_capped hf hCD hK).and
    (eventually_gt_atTop (K.index (Fin.last 3)+J))).exists
  refine ⟨fun z => ((taylor f m).reflect m).eval z,differentiable_eval _,K.reversed m hm,
    hcap,K.reversed_gap m hm,fun _ => rfl,K.reversed_phase m hm,fun l j hj => ?_⟩
  apply K.reversed_middle_coefficient m hm l
  have h2 := K.index_le_last 2
  omega

end LocalKnots
end Erdos513
