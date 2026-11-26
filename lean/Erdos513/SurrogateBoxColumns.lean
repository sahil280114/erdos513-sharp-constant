/- One-coordinate interpolation defects of the actual transported numerator
and coefficients of a generic three-knot column whose raw entries are tensor
interpolants of eight corner values, bounded by the rational allowance pieces.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Section 8. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateBoxLine
import Erdos513.SurrogateBoxAllowance

namespace Erdos513.SurrogateBox
open Set SurrogateParameter SurrogateTensorRemainder SurrogateBoxTensor SurrogateBoxLine
open SurrogateMonomialRows SurrogateTransport
open scoped BigOperators
noncomputable section

/-- The physical parameter point of normalized box coordinates. -/
def point (lo hi : Fin 3 → ℚ) (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => rescale (lo j:ℝ) (hi j:ℝ) (s j)

theorem point_update_self (lo hi : Fin 3 → ℚ) (s : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    point lo hi (Function.update s i x) i=rescale (lo i:ℝ) (hi i:ℝ) x := by
  simp [point]

theorem point_update_of_ne (lo hi : Fin 3 → ℚ) (s : Fin 3 → ℝ) {i j : Fin 3} (h : j≠i)
    (x : ℝ) : point lo hi (Function.update s i x) j=point lo hi s j := by
  simp [point,Function.update_of_ne h]

theorem fin3_cases : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide

theorem entryQ_eq (w M D b1 b2 : ℚ) : entryQ w M D b1 b2=w*w*M*b2/8+w*D*b1/4 := by
  unfold entryQ
  split_ifs with h
  · rw [h.1,h.2]
    ring
  · rfl

theorem entryQ_cast (w M D b1 b2 : ℚ) :
    ((entryQ w M D b1 b2:ℚ):ℝ)=(w:ℝ)^2*(M:ℝ)*(b2:ℝ)/8+(w:ℝ)*(D:ℝ)*(b1:ℝ)/4 := by
  rw [entryQ_eq]
  push_cast
  ring

theorem d1Q_zero_cast (pq : ℕ × ℕ) (hi : Fin 3 → ℚ) :
    ((d1Q pq hi 0:ℚ):ℝ)=(pq.1:ℝ)*(hi 0:ℝ)^(pq.1-1)*(hi 1:ℝ)^pq.2 := by
  simp [d1Q]
theorem d1Q_one_cast (pq : ℕ × ℕ) (hi : Fin 3 → ℚ) :
    ((d1Q pq hi 1:ℚ):ℝ)=(pq.2:ℝ)*(hi 1:ℝ)^(pq.2-1)*(hi 0:ℝ)^pq.1 := by
  simp [d1Q]
theorem d2Q_zero_cast (pq : ℕ × ℕ) (hi : Fin 3 → ℚ) :
    ((d2Q pq hi 0:ℚ):ℝ)=(pq.1:ℝ)*((pq.1-1:ℕ):ℝ)*(hi 0:ℝ)^(pq.1-1-1)*(hi 1:ℝ)^pq.2 := by
  simp [d2Q]
theorem d2Q_one_cast (pq : ℕ × ℕ) (hi : Fin 3 → ℚ) :
    ((d2Q pq hi 1:ℚ):ℝ)=(pq.2:ℝ)*((pq.2-1:ℕ):ℝ)*(hi 1:ℝ)^(pq.2-1-1)*(hi 0:ℝ)^pq.1 := by
  simp [d2Q]
theorem d1Q_two (pq : ℕ × ℕ) (hi : Fin 3 → ℚ) : d1Q pq hi 2=0 := by simp [d1Q]
theorem d2Q_two (pq : ℕ × ℕ) (hi : Fin 3 → ℚ) : d2Q pq hi 2=0 := by simp [d2Q]

/-- A raw entry times a transport monomial `a^p b^q`: mixed bound in every
coordinate (zero in the phase coordinate). -/
theorem factor_defect_le (R : Corner → ℂ) (lo hi : Fin 3 → ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (pq : ℕ × ℕ) {s : Fin 3 → ℝ} (hs : unitBox s)
    (i : Fin 3) {M D : ℚ} (hM : ∀ v,‖R v‖≤(M:ℝ))
    (hD : ∀ v,‖R (Function.update v i true)-R (Function.update v i false)‖≤(D:ℝ)) :
    ‖defect (fun s => interp R s*
      (((point lo hi s 0)^pq.1*(point lo hi s 1)^pq.2:ℝ):ℂ)) s i‖≤
      ((entryQ (hi i-lo i) M D (d1Q pq hi i) (d2Q pq hi i):ℚ):ℝ) := by
  have h0 : ∀ j,(0:ℝ)≤(lo j:ℝ) := fun j => by exact_mod_cast (hbox j).1
  have h1 : ∀ j,(lo j:ℝ)≤(hi j:ℝ) := fun j => by exact_mod_cast (hbox j).2
  have hp0 : ∀ j,0≤point lo hi s j := fun j => (h0 j).trans (rescale_mem (h1 j) (hs j)).1
  have hp1 : ∀ j,point lo hi s j≤(hi j:ℝ) := fun j => (rescale_mem (h1 j) (hs j)).2
  rw [entryQ_cast,Rat.cast_sub]
  rcases fin3_cases i with rfl | rfl | rfl
  · exact monomial_defect_le R
      (fun s => (((point lo hi s 0)^pq.1*(point lo hi s 1)^pq.2:ℝ):ℂ)) hs 0 (h0 0) (h1 0) pq.1
      (c:=(point lo hi s 1)^pq.2) (C:=(hi 1:ℝ)^pq.2) (pow_nonneg (hp0 1) _)
      (pow_le_pow_left₀ (hp0 1) (hp1 1) _)
      (fun x => by
        simp only [point_update_self,point_update_of_ne lo hi s (show (1:Fin 3)≠0 by decide)])
      hM hD (le_of_eq (d1Q_zero_cast pq hi).symm) (le_of_eq (d2Q_zero_cast pq hi).symm)
  · exact monomial_defect_le R
      (fun s => (((point lo hi s 0)^pq.1*(point lo hi s 1)^pq.2:ℝ):ℂ)) hs 1 (h0 1) (h1 1) pq.2
      (c:=(point lo hi s 0)^pq.1) (C:=(hi 0:ℝ)^pq.1) (pow_nonneg (hp0 0) _)
      (pow_le_pow_left₀ (hp0 0) (hp1 0) _)
      (fun x => by
        simp only [point_update_self,point_update_of_ne lo hi s (show (0:Fin 3)≠1 by decide)]
        rw [mul_comm])
      hM hD (le_of_eq (d1Q_one_cast pq hi).symm) (le_of_eq (d2Q_one_cast pq hi).symm)
  · have hz := product_defect_const R
      (fun s => (((point lo hi s 0)^pq.1*(point lo hi s 1)^pq.2:ℝ):ℂ)) hs 2
      (fun x => by
        simp only [point_update_of_ne lo hi s (show (0:Fin 3)≠2 by decide),
          point_update_of_ne lo hi s (show (1:Fin 3)≠2 by decide)])
    rw [hz,norm_zero,d1Q_two,d2Q_two]
    simp

/-- A raw entry times the anchor phase: mixed bound in the phase coordinate,
zero in the two radial coordinates. -/
theorem phaseEntry_defect_le (R : Corner → ℂ) (lo hi : Fin 3 → ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) {s : Fin 3 → ℝ} (hs : unitBox s)
    (i : Fin 3) {M D : ℚ} (hM : ∀ v,‖R v‖≤(M:ℝ))
    (hD : ∀ v,‖R (Function.update v i true)-R (Function.update v i false)‖≤(D:ℝ)) :
    ‖defect (fun s => interp R s*phase (point lo hi s 2)) s i‖≤
      ((entryQ (hi i-lo i) M D (ph1Q i) (ph2Q i):ℚ):ℝ) := by
  have h1 : ∀ j,(lo j:ℝ)≤(hi j:ℝ) := fun j => by exact_mod_cast (hbox j).2
  rw [entryQ_cast,Rat.cast_sub]
  rcases fin3_cases i with rfl | rfl | rfl
  · have hz := product_defect_const R (fun s => phase (point lo hi s 2)) hs 0
      (fun x => by simp only [point_update_of_ne lo hi s (show (2:Fin 3)≠0 by decide)])
    rw [hz,norm_zero]
    simp [ph1Q,ph2Q]
  · have hz := product_defect_const R (fun s => phase (point lo hi s 2)) hs 1
      (fun x => by simp only [point_update_of_ne lo hi s (show (2:Fin 3)≠1 by decide)])
    rw [hz,norm_zero]
    simp [ph1Q,ph2Q]
  · have h := phase_defect_le R (fun s => phase (point lo hi s 2)) hs 2 (h1 2)
      (fun x => by simp only [point_update_self]) hM hD
    have e1 : ((ph1Q 2:ℚ):ℝ)=22/7 := by norm_num [ph1Q]
    have e2 : ((ph2Q 2:ℚ):ℝ)=(22/7)^2 := by norm_num [ph2Q]
    rw [e1,e2]
    exact h

theorem column_known_phase (c : Column) (hk : c.known=true) (hp : c.phase=true)
    (a b t : ℝ) (raw : Fin 3 → ℂ) (k : Fin 3) : column c a b t raw k=phase t*raw k := by
  simp [column,testColumn,hk,hp]

theorem column_known_plain (c : Column) (hk : c.known=true) (hp : c.phase=false)
    (a b t : ℝ) (raw : Fin 3 → ℂ) (k : Fin 3) : column c a b t raw k=raw k := by
  simp [column,testColumn,hk,hp]

theorem column_unknown_pivot (c : Column) (hk : c.known=false) (a b t : ℝ)
    (raw : Fin 3 → ℂ) : column c a b t raw c.pivot=
      -(∑ j,if j=c.pivot then 0 else raw j*((factors c a b j:ℝ):ℂ)) := by
  simp [column,testColumn,cancelColumn,hk]

theorem column_unknown_other (c : Column) (hk : c.known=false) (a b t : ℝ)
    (raw : Fin 3 → ℂ) {k : Fin 3} (h : k≠c.pivot) : column c a b t raw k=raw k := by
  simp [column,testColumn,cancelColumn,hk,h]

/-- Defect of the actual coefficient of one column at knot `k`. -/
theorem column_defect_le (c : Column) (R : Fin 3 → Corner → ℂ) (lo hi : Fin 3 → ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (M : Fin 3 → ℚ) (D : Fin 3 → Fin 3 → ℚ)
    (hM : ∀ j v,‖R j v‖≤(M j:ℝ))
    (hD : ∀ i j v,‖R j (Function.update v i true)-R j (Function.update v i false)‖≤(D i j:ℝ))
    (k : Fin 3) {s : Fin 3 → ℝ} (hs : unitBox s) (i : Fin 3) :
    ‖defect (fun s => column c (point lo hi s 0) (point lo hi s 1) (point lo hi s 2)
      (fun l => interp (R l) s) k) s i‖≤((columnErrorQ c lo hi M D i k:ℚ):ℝ) := by
  cases hk : c.known
  · have hnk : ¬c.known=true := by simp [hk]
    by_cases hp : k=c.pivot
    · subst hp
      have hf : (fun s : Fin 3 → ℝ => column c (point lo hi s 0) (point lo hi s 1)
          (point lo hi s 2) (fun l => interp (R l) s) c.pivot)=
          fun s => -(∑ j,if j=c.pivot then (0:ℂ) else
            interp (R j) s*((factors c (point lo hi s 0) (point lo hi s 1) j:ℝ):ℂ)) := by
        funext s
        exact column_unknown_pivot c hk _ _ _ _
      have hE : columnErrorQ c lo hi M D i c.pivot=∑ j,(if j=c.pivot then 0 else
          entryQ (hi i-lo i) (M j) (D i j) (d1Q (c.powers j) hi i)
            (d2Q (c.powers j) hi i)) := by
        rw [columnErrorQ,if_neg hnk,if_pos rfl]
      rw [hf,defect_neg_sum,norm_neg,hE,Rat.cast_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hj : j=c.pivot
      · simp only [if_pos hj]
        simp [defect]
      · simp only [if_neg hj]
        exact factor_defect_le (R j) lo hi hbox (c.powers j) hs i (hM j) (hD i j)
    · have hf : (fun s : Fin 3 → ℝ => column c (point lo hi s 0) (point lo hi s 1)
          (point lo hi s 2) (fun l => interp (R l) s) k)=interp (R k) := by
        funext s
        exact column_unknown_other c hk _ _ _ _ hp
      rw [hf,defect_interp (R k) hs i,norm_zero,columnErrorQ,if_neg hnk,if_neg hp,
        Rat.cast_zero]
  · cases hph : c.phase
    · have hnp : ¬c.phase=true := by simp [hph]
      have hf : (fun s : Fin 3 → ℝ => column c (point lo hi s 0) (point lo hi s 1)
          (point lo hi s 2) (fun l => interp (R l) s) k)=interp (R k) := by
        funext s
        exact column_known_plain c hk hph _ _ _ _ _
      rw [hf,defect_interp (R k) hs i,norm_zero,columnErrorQ,if_pos hk,if_neg hnp,
        Rat.cast_zero]
    · have hf : (fun s : Fin 3 → ℝ => column c (point lo hi s 0) (point lo hi s 1)
          (point lo hi s 2) (fun l => interp (R l) s) k)=
          fun s => interp (R k) s*phase (point lo hi s 2) := by
        funext s
        rw [column_known_phase c hk hph,mul_comm]
      rw [hf,columnErrorQ,if_pos hk,if_pos hph]
      exact phaseEntry_defect_le (R k) lo hi hbox hs i (hM k) (hD i k)

theorem interp_ofReal_re (R : Corner → ℂ) (s : Fin 3 → ℝ) :
    interp (fun v => (((R v).re:ℝ):ℂ)) s=(((interp R s).re:ℝ):ℂ) := by
  simp only [interp,Complex.real_smul,Complex.re_sum,Complex.re_ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_mul]

/-- Defect of the numerator part of one column; only real parts enter. -/
theorem numerator_column_defect_le (c : Column) (R : Fin 3 → Corner → ℂ)
    (lo hi : Fin 3 → ℚ) (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (M : Fin 3 → ℚ)
    (D : Fin 3 → Fin 3 → ℚ) (hM : ∀ j v,|(R j v).re|≤(M j:ℝ))
    (hD : ∀ i j v,|(R j (Function.update v i true)).re-
      (R j (Function.update v i false)).re|≤(D i j:ℝ))
    {s : Fin 3 → ℝ} (hs : unitBox s) (i : Fin 3) :
    |defect (fun s => if c.known then ∑ k,(interp (R k) s).re*
      factors c (point lo hi s 0) (point lo hi s 1) k else 0) s i|≤
      ((numErrorQ c lo hi M D i:ℚ):ℝ) := by
  by_cases hk : c.known=true
  · simp only [if_pos hk]
    rw [numErrorQ,if_pos hk,Rat.cast_sum,defect_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_defect_eq _ (fun s => interp (fun v => (((R k v).re:ℝ):ℂ)) s*
      ((factors c (point lo hi s 0) (point lo hi s 1) k:ℝ):ℂ))
      (fun s => by rw [interp_ofReal_re,Complex.ofReal_mul])]
    exact factor_defect_le (fun v => (((R k v).re:ℝ):ℂ)) lo hi hbox (c.powers k) hs i
      (fun v => by
        change ‖(((R k v).re:ℝ):ℂ)‖≤(M k:ℝ)
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact hM k v)
      (fun v => by
        change ‖(((R k (Function.update v i true)).re:ℝ):ℂ)-
          (((R k (Function.update v i false)).re:ℝ):ℂ)‖≤(D i k:ℝ)
        rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact hD i k v)
  · simp only [if_neg hk]
    rw [numErrorQ,if_neg hk,Rat.cast_zero]
    simp [defect]

end
end Erdos513.SurrogateBox
