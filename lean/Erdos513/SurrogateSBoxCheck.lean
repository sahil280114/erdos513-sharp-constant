/- The Table S box checks with one fixed raw row per box: four explicit
corners for the six three-component models (parameters `(a,b)`, corner
`k=2*v0+v1`) and eight explicit corners for the coincident models of order two
and three (parameters `(a,b,t)`, corner `k=4*v0+2*v1+v2`); `v_i=1` is the upper
endpoint of coordinate `i`. A generated module needs one kernel check per box.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Sections 8 and 9. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateSBox
import Erdos513.SurrogateBoxCheck8
import Erdos513.SurrogateSModels

namespace Erdos513.SurrogateSBox
open SurrogateBox (Corner cornerQ corner corners minOver pointEq floors8)
open scoped BigOperators

theorem cap_cast : ((171/100:ℚ):ℝ)=171/100 := by norm_num

/-- The box is ordered and nonnegative. -/
def boxOrdered (lo hi : Fin 3 → ℚ) : Bool :=
  decide (0≤lo 0) && decide (lo 0≤hi 0) && decide (0≤lo 1) && decide (lo 1≤hi 1) &&
    decide (0≤lo 2) && decide (lo 2≤hi 2)

theorem boxOrdered_sound {lo hi : Fin 3 → ℚ} (h : boxOrdered lo hi=true) :
    ∀ i,0≤lo i ∧ lo i≤hi i := by
  simp only [boxOrdered,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
  intro i
  rcases SurrogateBox.fin3_cases i with rfl | rfl | rfl
  · exact ⟨h0,h1⟩
  · exact ⟨h2,h3⟩
  · exact ⟨h4,h5⟩

/-! ### Three components: parameters `(a,b)`, four corners -/

namespace Three
open SurrogateSModels.Three

theorem margin_eq (m : Model) (r : Raw) (p : Fin 3 → ℝ) :
    margin m r p=marginC (columns m) (sampleNorm m) ((171/100:ℚ):ℝ) (rawV r) p := by
  rw [cap_cast]
  rfl

/-- A point of the `(a,b)` plane with the unused third coordinate set to `0`. -/
def embed (x : Fin 2 → ℚ) : Fin 3 → ℚ := ![x 0,x 1,0]

/-- One Boolean for a whole box: the four supplied points have the corner
coordinates of `[lo,hi]` in the order `2*v0+v1` (their third coordinate is
ignored), the box is ordered and nonnegative, and every corner lower bound
exceeds the interpolation allowance of the row. -/
def boxCheck4 (m : Model) (lo hi : Fin 2 → ℚ) (r : Raw) (p0 p1 p2 p3 : Fin 3 → ℚ)
    (f0 f1 f2 f3 : ℚ) : Bool :=
  decide (p0 0=lo 0) && decide (p0 1=lo 1) && decide (p1 0=lo 0) && decide (p1 1=hi 1) &&
  decide (p2 0=hi 0) && decide (p2 1=lo 1) && decide (p3 0=hi 0) && decide (p3 1=hi 1) &&
  decide (0≤lo 0) && decide (lo 0≤hi 0) && decide (0≤lo 1) && decide (lo 1≤hi 1) &&
  decide (allowance (columns m) (171/100) (embed lo) (embed hi) r<min (min f0 f1) (min f2 f3))

theorem corner_le (m : Model) (r : Raw) (lo hi : Fin 2 → ℚ) (v : Corner) (q : Fin 3 → ℚ)
    (f L : ℚ) (hLf : L≤f) (hf : (f:ℝ)≤margin m r (fun i => (q i:ℝ)))
    (q0 : q 0=cornerQ (embed lo) (embed hi) v 0) (q1 : q 1=cornerQ (embed lo) (embed hi) v 1) :
    (L:ℝ)≤margin m r (corner (embed lo) (embed hi) v) := by
  rw [margin_congr m r (p:=corner (embed lo) (embed hi) v) (q:=fun i => (q i:ℝ))
    (by change ((cornerQ (embed lo) (embed hi) v 0:ℚ):ℝ)=((q 0:ℚ):ℝ); rw [q0])
    (by change ((cornerQ (embed lo) (embed hi) v 1:ℚ):ℝ)=((q 1:ℚ):ℝ); rw [q1])]
  exact ((Rat.cast_le (K:=ℝ)).mpr hLf).trans hf

/-- **The fixed row has positive margin on the whole box.** -/
theorem boxCheck_margin4 (m : Model) (lo hi : Fin 2 → ℚ) (r : Raw)
    (p0 p1 p2 p3 : Fin 3 → ℚ) (f0 f1 f2 f3 : ℚ)
    (hcheck : boxCheck4 m lo hi r p0 p1 p2 p3 f0 f1 f2 f3=true)
    (h0 : (f0:ℝ)≤margin m r (fun i => (p0 i:ℝ)))
    (h1 : (f1:ℝ)≤margin m r (fun i => (p1 i:ℝ)))
    (h2 : (f2:ℝ)≤margin m r (fun i => (p2 i:ℝ)))
    (h3 : (f3:ℝ)≤margin m r (fun i => (p3 i:ℝ))) :
    ∀ p : Fin 3 → ℝ,(lo 0:ℝ)≤p 0 → p 0≤(hi 0:ℝ) → (lo 1:ℝ)≤p 1 → p 1≤(hi 1:ℝ) →
      0<margin m r p := by
  simp only [boxCheck4,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e00,e01⟩,e10⟩,e11⟩,e20⟩,e21⟩,e30⟩,e31⟩,b0⟩,b1⟩,b2⟩,b3⟩,hA⟩ := hcheck
  intro p a0 a1 a2 a3
  have hbox : ∀ i,0≤embed lo i ∧ embed lo i≤embed hi i := by
    intro i
    rcases SurrogateBox.fin3_cases i with rfl | rfl | rfl
    · exact ⟨b0,b1⟩
    · exact ⟨b2,b3⟩
    · exact ⟨le_refl (0:ℚ),le_refl (0:ℚ)⟩
  have hL : ∀ v : Corner,((min (min f0 f1) (min f2 f3):ℚ):ℝ)≤
      marginC (columns m) (sampleNorm m) ((171/100:ℚ):ℝ) (rawV r)
        (corner (embed lo) (embed hi) v) := by
    intro v
    rw [←margin_eq,SurrogateBox.corner_eq v]
    cases v 0 <;> cases v 1 <;> cases v 2
    · exact corner_le m r lo hi _ p0 f0 _ ((min_le_left _ _).trans (min_le_left _ _)) h0 e00 e01
    · exact corner_le m r lo hi _ p0 f0 _ ((min_le_left _ _).trans (min_le_left _ _)) h0 e00 e01
    · exact corner_le m r lo hi _ p1 f1 _ ((min_le_left _ _).trans (min_le_right _ _)) h1 e10 e11
    · exact corner_le m r lo hi _ p1 f1 _ ((min_le_left _ _).trans (min_le_right _ _)) h1 e10 e11
    · exact corner_le m r lo hi _ p2 f2 _ ((min_le_right _ _).trans (min_le_left _ _)) h2 e20 e21
    · exact corner_le m r lo hi _ p2 f2 _ ((min_le_right _ _).trans (min_le_left _ _)) h2 e20 e21
    · exact corner_le m r lo hi _ p3 f3 _ ((min_le_right _ _).trans (min_le_right _ _)) h3 e30 e31
    · exact corner_le m r lo hi _ p3 f3 _ ((min_le_right _ _).trans (min_le_right _ _)) h3 e30 e31
  have hp : ∀ i,((embed lo i:ℚ):ℝ)≤(![p 0,p 1,0] : Fin 3 → ℝ) i ∧
      (![p 0,p 1,0] : Fin 3 → ℝ) i≤((embed hi i:ℚ):ℝ) := by
    intro i
    rcases SurrogateBox.fin3_cases i with rfl | rfl | rfl
    · exact ⟨a0,a1⟩
    · exact ⟨a2,a3⟩
    · change ((0:ℚ):ℝ)≤(0:ℝ) ∧ (0:ℝ)≤((0:ℚ):ℝ)
      simp
  have h := box_margin_pos (columns m) (sampleNorm m) (171/100) (by norm_num) (embed lo) (embed hi)
    r _ hbox hA hL ![p 0,p 1,0] hp
  rw [←margin_eq] at h
  rw [margin_congr m r (p:=p) (q:=![p 0,p 1,0]) rfl rfl]
  exact h

/-- **Soundness of the four-corner box check.** From four kernel-checked
corner margins of one row and one Boolean, every real point of the closed
`(a,b)` box carries a complex raw row (the fixed row) with strictly positive
margin. -/
theorem boxCheck_sound4 (m : Model) (lo hi : Fin 2 → ℚ) (r : Raw)
    (p0 p1 p2 p3 : Fin 3 → ℚ) (f0 f1 f2 f3 : ℚ)
    (hcheck : boxCheck4 m lo hi r p0 p1 p2 p3 f0 f1 f2 f3=true)
    (h0 : (f0:ℝ)≤margin m r (fun i => (p0 i:ℝ)))
    (h1 : (f1:ℝ)≤margin m r (fun i => (p1 i:ℝ)))
    (h2 : (f2:ℝ)≤margin m r (fun i => (p2 i:ℝ)))
    (h3 : (f3:ℝ)≤margin m r (fun i => (p3 i:ℝ))) :
    ∀ p : Fin 3 → ℝ,(lo 0:ℝ)≤p 0 → p 0≤(hi 0:ℝ) → (lo 1:ℝ)≤p 1 → p 1≤(hi 1:ℝ) →
      ∃ raw : Fin 3 → Index → ℂ,0<complexMargin m raw p := by
  intro p a0 a1 a2 a3
  refine ⟨fun k v => SurrogateSamples.pointValue (rawPoints r k v),?_⟩
  rw [←margin_eq_complexMargin]
  exact boxCheck_margin4 m lo hi r p0 p1 p2 p3 f0 f1 f2 f3 hcheck h0 h1 h2 h3 p a0 a1 a2 a3

end Three

/-! ### Coincident models of order two and three: parameters `(a,b,t)`, eight corners -/

namespace Two
open SurrogateSModels.Two

theorem margin_eq (m : Model) (r : Raw) (p : Fin 3 → ℝ) :
    margin m r p=marginC (columns m) (sampleNorm m) ((171/100:ℚ):ℝ) (rawV r) p := by
  rw [cap_cast]
  rfl

/-- One Boolean for a whole box: the eight supplied points are the corners of
`[lo,hi]` in the order `4*v0+2*v1+v2`, the box is ordered and nonnegative, and
every corner lower bound exceeds the interpolation allowance of the row. -/
def boxCheck8 (m : Model) (lo hi : Fin 3 → ℚ) (r : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Fin 3 → ℚ) (f0 f1 f2 f3 f4 f5 f6 f7 : ℚ) : Bool :=
  pointEq p0 (cornerQ lo hi ![false,false,false]) &&
  pointEq p1 (cornerQ lo hi ![false,false,true]) &&
  pointEq p2 (cornerQ lo hi ![false,true,false]) &&
  pointEq p3 (cornerQ lo hi ![false,true,true]) &&
  pointEq p4 (cornerQ lo hi ![true,false,false]) &&
  pointEq p5 (cornerQ lo hi ![true,false,true]) &&
  pointEq p6 (cornerQ lo hi ![true,true,false]) &&
  pointEq p7 (cornerQ lo hi ![true,true,true]) &&
  boxOrdered lo hi &&
  decide (allowance (columns m) (171/100) lo hi r<
    minOver (floors8 f0 f1 f2 f3 f4 f5 f6 f7) f0 corners)

/-- **The fixed row has positive margin on the whole box.** -/
theorem boxCheck_margin8 (m : Model) (lo hi : Fin 3 → ℚ) (r : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Fin 3 → ℚ) (f0 f1 f2 f3 f4 f5 f6 f7 : ℚ)
    (hcheck : boxCheck8 m lo hi r p0 p1 p2 p3 p4 p5 p6 p7 f0 f1 f2 f3 f4 f5 f6 f7=true)
    (h0 : (f0:ℝ)≤margin m r (fun i => (p0 i:ℝ)))
    (h1 : (f1:ℝ)≤margin m r (fun i => (p1 i:ℝ)))
    (h2 : (f2:ℝ)≤margin m r (fun i => (p2 i:ℝ)))
    (h3 : (f3:ℝ)≤margin m r (fun i => (p3 i:ℝ)))
    (h4 : (f4:ℝ)≤margin m r (fun i => (p4 i:ℝ)))
    (h5 : (f5:ℝ)≤margin m r (fun i => (p5 i:ℝ)))
    (h6 : (f6:ℝ)≤margin m r (fun i => (p6 i:ℝ)))
    (h7 : (f7:ℝ)≤margin m r (fun i => (p7 i:ℝ))) :
    ∀ p : Fin 3 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) → 0<margin m r p := by
  simp only [boxCheck8,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,hb⟩,hA⟩ := hcheck
  have q0 := SurrogateBox.pointEq_sound e0
  have q1 := SurrogateBox.pointEq_sound e1
  have q2 := SurrogateBox.pointEq_sound e2
  have q3 := SurrogateBox.pointEq_sound e3
  have q4 := SurrogateBox.pointEq_sound e4
  have q5 := SurrogateBox.pointEq_sound e5
  have q6 := SurrogateBox.pointEq_sound e6
  have q7 := SurrogateBox.pointEq_sound e7
  subst q0 q1 q2 q3 q4 q5 q6 q7
  intro p hp
  rw [margin_eq]
  refine box_margin_pos (columns m) (sampleNorm m) (171/100) (by norm_num) lo hi r _
    (boxOrdered_sound hb) hA ?_ p hp
  intro v
  rw [←margin_eq]
  refine ((Rat.cast_le (K:=ℝ)).mpr
    (SurrogateBox.minOver_le _ _ (SurrogateBox.mem_corners v))).trans ?_
  rw [SurrogateBox.corner_eq v]
  cases v 0 <;> cases v 1 <;> cases v 2
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- **Soundness of the eight-corner box check.** From eight kernel-checked
corner margins of one row and one Boolean, every real point of the closed
`(a,b,t)` box carries a complex raw row (the fixed row) with strictly positive
margin. -/
theorem boxCheck_sound8 (m : Model) (lo hi : Fin 3 → ℚ) (r : Raw)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Fin 3 → ℚ) (f0 f1 f2 f3 f4 f5 f6 f7 : ℚ)
    (hcheck : boxCheck8 m lo hi r p0 p1 p2 p3 p4 p5 p6 p7 f0 f1 f2 f3 f4 f5 f6 f7=true)
    (h0 : (f0:ℝ)≤margin m r (fun i => (p0 i:ℝ)))
    (h1 : (f1:ℝ)≤margin m r (fun i => (p1 i:ℝ)))
    (h2 : (f2:ℝ)≤margin m r (fun i => (p2 i:ℝ)))
    (h3 : (f3:ℝ)≤margin m r (fun i => (p3 i:ℝ)))
    (h4 : (f4:ℝ)≤margin m r (fun i => (p4 i:ℝ)))
    (h5 : (f5:ℝ)≤margin m r (fun i => (p5 i:ℝ)))
    (h6 : (f6:ℝ)≤margin m r (fun i => (p6 i:ℝ)))
    (h7 : (f7:ℝ)≤margin m r (fun i => (p7 i:ℝ))) :
    ∀ p : Fin 3 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
      ∃ raw : Fin 3 → Index → ℂ,0<complexMargin m raw p := by
  intro p hp
  refine ⟨fun k v => SurrogateSamples.pointValue (rawPoints r k v),?_⟩
  rw [←margin_eq_complexMargin]
  exact boxCheck_margin8 m lo hi r p0 p1 p2 p3 p4 p5 p6 p7 f0 f1 f2 f3 f4 f5 f6 f7 hcheck
    h0 h1 h2 h3 h4 h5 h6 h7 p hp

end Two

end Erdos513.SurrogateSBox
