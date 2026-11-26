/- The Table D box check with the eight corner rows, corner points and corner
lower bounds as explicit arguments in table order (corner `k=4*v0+2*v1+v2`,
`v_i=1` the upper endpoint of coordinate `i`), so that a generated module needs
one kernel check per box.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Sections 8 and 10. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateBox

namespace Erdos513.SurrogateBox
open SurrogateDModels
open scoped BigOperators

/-- Eight rows in table order as a function of the corner. -/
def rows8 (r0 r1 r2 r3 r4 r5 r6 r7 : Raw) : Corner → Raw := fun v =>
  match v 0,v 1,v 2 with
  | false,false,false => r0
  | false,false,true => r1
  | false,true,false => r2
  | false,true,true => r3
  | true,false,false => r4
  | true,false,true => r5
  | true,true,false => r6
  | true,true,true => r7

/-- Eight corner lower bounds in table order as a function of the corner. -/
def floors8 (f0 f1 f2 f3 f4 f5 f6 f7 : ℚ) : Corner → ℚ := fun v =>
  match v 0,v 1,v 2 with
  | false,false,false => f0
  | false,false,true => f1
  | false,true,false => f2
  | false,true,true => f3
  | true,false,false => f4
  | true,false,true => f5
  | true,true,false => f6
  | true,true,true => f7

def pointEq (p q : Fin 3 → ℚ) : Bool :=
  decide (p 0=q 0) && decide (p 1=q 1) && decide (p 2=q 2)

theorem pointEq_sound {p q : Fin 3 → ℚ} (h : pointEq p q=true) : p=q := by
  simp only [pointEq,Bool.and_eq_true,decide_eq_true_eq] at h
  funext i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-- One Boolean for a whole box: the eight supplied points are the corners of
`[lo,hi]` in table order, the box is ordered and nonnegative, and every corner
lower bound exceeds the interpolation allowance of the eight rows. -/
def boxCheck8 (m : Model) (lo hi : Fin 3 → ℚ) (r0 r1 r2 r3 r4 r5 r6 r7 : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Fin 3 → ℚ) (f0 f1 f2 f3 f4 f5 f6 f7 : ℚ) : Bool :=
  pointEq p0 (cornerQ lo hi ![false,false,false]) &&
  pointEq p1 (cornerQ lo hi ![false,false,true]) &&
  pointEq p2 (cornerQ lo hi ![false,true,false]) &&
  pointEq p3 (cornerQ lo hi ![false,true,true]) &&
  pointEq p4 (cornerQ lo hi ![true,false,false]) &&
  pointEq p5 (cornerQ lo hi ![true,false,true]) &&
  pointEq p6 (cornerQ lo hi ![true,true,false]) &&
  pointEq p7 (cornerQ lo hi ![true,true,true]) &&
  boxCheck m lo hi (rows8 r0 r1 r2 r3 r4 r5 r6 r7) (floors8 f0 f1 f2 f3 f4 f5 f6 f7)

/-- **Soundness of the eight-corner box check.** From eight kernel-checked
corner margins and one Boolean, every real point of the closed box carries a
complex raw row with strictly positive margin. -/
theorem boxCheck_sound8 (m : Model) (lo hi : Fin 3 → ℚ)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Raw) (p0 p1 p2 p3 p4 p5 p6 p7 : Fin 3 → ℚ)
    (f0 f1 f2 f3 f4 f5 f6 f7 : ℚ)
    (hcheck : boxCheck8 m lo hi r0 r1 r2 r3 r4 r5 r6 r7 p0 p1 p2 p3 p4 p5 p6 p7
      f0 f1 f2 f3 f4 f5 f6 f7=true)
    (h0 : (f0:ℝ)≤margin m r0 (fun i => (p0 i:ℝ)))
    (h1 : (f1:ℝ)≤margin m r1 (fun i => (p1 i:ℝ)))
    (h2 : (f2:ℝ)≤margin m r2 (fun i => (p2 i:ℝ)))
    (h3 : (f3:ℝ)≤margin m r3 (fun i => (p3 i:ℝ)))
    (h4 : (f4:ℝ)≤margin m r4 (fun i => (p4 i:ℝ)))
    (h5 : (f5:ℝ)≤margin m r5 (fun i => (p5 i:ℝ)))
    (h6 : (f6:ℝ)≤margin m r6 (fun i => (p6 i:ℝ)))
    (h7 : (f7:ℝ)≤margin m r7 (fun i => (p7 i:ℝ))) :
    ∀ p : Fin 3 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
      ∃ raw : Fin 3 → Index → ℂ,0<DropParameters.complexMargin m raw p := by
  simp only [boxCheck8,Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,hb⟩ := hcheck
  have q0 := pointEq_sound e0
  have q1 := pointEq_sound e1
  have q2 := pointEq_sound e2
  have q3 := pointEq_sound e3
  have q4 := pointEq_sound e4
  have q5 := pointEq_sound e5
  have q6 := pointEq_sound e6
  have q7 := pointEq_sound e7
  subst q0 q1 q2 q3 q4 q5 q6 q7
  intro p hp
  refine boxCheck_sound m lo hi (rows8 r0 r1 r2 r3 r4 r5 r6 r7)
    (floors8 f0 f1 f2 f3 f4 f5 f6 f7) hb ?_ p hp
  intro v
  rw [corner_eq v]
  cases v 0 <;> cases v 1 <;> cases v 2
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

end Erdos513.SurrogateBox
