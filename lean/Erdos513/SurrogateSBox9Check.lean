/- The sixteen-corner box check of the ninth Table S model with the corner
points and corner lower bounds as explicit arguments in the order
`8*v0+4*v1+2*v2+v3` (`v_i=1` the upper endpoint of coordinate `i` of
`(a,b,u,t)`), so that a generated module needs one kernel check per box.
The versions in this file take the factor estimate `FactorDefect lo hi` as an
explicit hypothesis; `SurrogateSBox9Factor.lean` removes it.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Sections 8 and 9. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateSBox9

namespace Erdos513.SurrogateSBox9
open SurrogateS9Model
open scoped BigOperators

theorem pointEq4_sound {p q : Fin 4 → ℚ} (h : pointEq4 p q=true) : p=q := by
  simp only [pointEq4,Bool.and_eq_true,decide_eq_true_eq] at h
  funext i
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem minL_le (base : ℚ) {l : List ℚ} {x : ℚ} (h : x ∈ l) : minL base l≤x := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [minL]
    rcases List.mem_cons.mp h with rfl | h'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h')

theorem corner4_eq (v : Fin 4 → Bool) : v=![v 0,v 1,v 2,v 3] := by
  funext j
  fin_cases j <;> rfl

/-- The fixed row has positive margin on the whole box, given the factor
estimate. -/
theorem boxCheck_margin16_of (lo hi : Fin 4 → ℚ) (r : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Fin 4 → ℚ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : ℚ)
    (hF : FactorDefect lo hi)
    (hcheck : boxCheck16 lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15=true)
    (h0 : (f0:ℝ)≤margin9 r (fun i => (p0 i:ℝ)))
    (h1 : (f1:ℝ)≤margin9 r (fun i => (p1 i:ℝ)))
    (h2 : (f2:ℝ)≤margin9 r (fun i => (p2 i:ℝ)))
    (h3 : (f3:ℝ)≤margin9 r (fun i => (p3 i:ℝ)))
    (h4 : (f4:ℝ)≤margin9 r (fun i => (p4 i:ℝ)))
    (h5 : (f5:ℝ)≤margin9 r (fun i => (p5 i:ℝ)))
    (h6 : (f6:ℝ)≤margin9 r (fun i => (p6 i:ℝ)))
    (h7 : (f7:ℝ)≤margin9 r (fun i => (p7 i:ℝ)))
    (h8 : (f8:ℝ)≤margin9 r (fun i => (p8 i:ℝ)))
    (h9 : (f9:ℝ)≤margin9 r (fun i => (p9 i:ℝ)))
    (h10 : (f10:ℝ)≤margin9 r (fun i => (p10 i:ℝ)))
    (h11 : (f11:ℝ)≤margin9 r (fun i => (p11 i:ℝ)))
    (h12 : (f12:ℝ)≤margin9 r (fun i => (p12 i:ℝ)))
    (h13 : (f13:ℝ)≤margin9 r (fun i => (p13 i:ℝ)))
    (h14 : (f14:ℝ)≤margin9 r (fun i => (p14 i:ℝ)))
    (h15 : (f15:ℝ)≤margin9 r (fun i => (p15 i:ℝ))) :
    ∀ p : Fin 4 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) → 0<margin9 r p := by
  simp only [boxCheck16,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,e8⟩,e9⟩,e10⟩,e11⟩,e12⟩,e13⟩,e14⟩,e15⟩,hb⟩,hA⟩ := hcheck
  have q0 := pointEq4_sound e0
  have q1 := pointEq4_sound e1
  have q2 := pointEq4_sound e2
  have q3 := pointEq4_sound e3
  have q4 := pointEq4_sound e4
  have q5 := pointEq4_sound e5
  have q6 := pointEq4_sound e6
  have q7 := pointEq4_sound e7
  have q8 := pointEq4_sound e8
  have q9 := pointEq4_sound e9
  have q10 := pointEq4_sound e10
  have q11 := pointEq4_sound e11
  have q12 := pointEq4_sound e12
  have q13 := pointEq4_sound e13
  have q14 := pointEq4_sound e14
  have q15 := pointEq4_sound e15
  subst q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15
  intro p hp
  have hL : ∀ v : Fin 4 → Bool,((minL f0 [f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15]:ℚ):ℝ)≤
      margin9 r (corner4 lo hi v) := by
    intro v
    rw [corner4_eq v]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f0) (by simp))).trans h0
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f1) (by simp))).trans h1
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f2) (by simp))).trans h2
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f3) (by simp))).trans h3
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f4) (by simp))).trans h4
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f5) (by simp))).trans h5
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f6) (by simp))).trans h6
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f7) (by simp))).trans h7
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f8) (by simp))).trans h8
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f9) (by simp))).trans h9
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f10) (by simp))).trans h10
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f11) (by simp))).trans h11
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f12) (by simp))).trans h12
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f13) (by simp))).trans h13
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f14) (by simp))).trans h14
    · exact ((Rat.cast_le (K:=ℝ)).mpr (minL_le f0 (x:=f15) (by simp))).trans h15
  exact lt_of_lt_of_le (sub_pos.mpr ((Rat.cast_lt (K:=ℝ)).mpr hA))
    (box_margin_lower9 lo hi r _ hb hF hL p hp)

/-- Soundness of the sixteen-corner box check, given the factor estimate. -/
theorem boxCheck_sound16_of (lo hi : Fin 4 → ℚ) (r : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Fin 4 → ℚ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : ℚ)
    (hF : FactorDefect lo hi)
    (hcheck : boxCheck16 lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
      f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15=true)
    (h0 : (f0:ℝ)≤margin9 r (fun i => (p0 i:ℝ)))
    (h1 : (f1:ℝ)≤margin9 r (fun i => (p1 i:ℝ)))
    (h2 : (f2:ℝ)≤margin9 r (fun i => (p2 i:ℝ)))
    (h3 : (f3:ℝ)≤margin9 r (fun i => (p3 i:ℝ)))
    (h4 : (f4:ℝ)≤margin9 r (fun i => (p4 i:ℝ)))
    (h5 : (f5:ℝ)≤margin9 r (fun i => (p5 i:ℝ)))
    (h6 : (f6:ℝ)≤margin9 r (fun i => (p6 i:ℝ)))
    (h7 : (f7:ℝ)≤margin9 r (fun i => (p7 i:ℝ)))
    (h8 : (f8:ℝ)≤margin9 r (fun i => (p8 i:ℝ)))
    (h9 : (f9:ℝ)≤margin9 r (fun i => (p9 i:ℝ)))
    (h10 : (f10:ℝ)≤margin9 r (fun i => (p10 i:ℝ)))
    (h11 : (f11:ℝ)≤margin9 r (fun i => (p11 i:ℝ)))
    (h12 : (f12:ℝ)≤margin9 r (fun i => (p12 i:ℝ)))
    (h13 : (f13:ℝ)≤margin9 r (fun i => (p13 i:ℝ)))
    (h14 : (f14:ℝ)≤margin9 r (fun i => (p14 i:ℝ)))
    (h15 : (f15:ℝ)≤margin9 r (fun i => (p15 i:ℝ))) :
    ∀ p : Fin 4 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
      ∃ raw : Fin 3 → Index → ℂ,0<complexMargin9 raw p := by
  intro p hp
  refine ⟨fun k v => SurrogateSamples.pointValue (rawPoints r k v),?_⟩
  rw [←margin9_eq_complexMargin9]
  exact boxCheck_margin16_of lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 hF hcheck
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 p hp

end Erdos513.SurrogateSBox9
