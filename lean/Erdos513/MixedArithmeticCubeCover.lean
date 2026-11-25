/- Closed cube coverage of the Section 7 parameter half-ball.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticInterpolation
import Erdos513.MixedArithmeticSamples

namespace Erdos513.MixedArithmeticCubeCover
open MixedArithmeticMean MixedArithmeticSamples MixedArithmeticInterpolation SurrogateParameter
noncomputable section
open scoped BigOperators

abbrev Cube := Fin 5 × Fin 10 × Fin 5
def lower (c : Cube) : Fin 3 → ℤ := ![(c.1:ℤ),(c.2.1:ℤ)-5,(c.2.2:ℤ)]
def distanceSq (c : Cube) : ℤ :=
  (lower c 0)^2+min ((lower c 1)^2) ((lower c 1+1)^2)+(lower c 2)^2
def eligible (c : Cube) : Prop := distanceSq c≤25
instance (c : Cube) : Decidable (eligible c) := inferInstanceAs (Decidable (distanceSq c≤25))
def upper (c : Cube) : Fin 3 → ℤ := fun i => lower c i+1
def Contains (c : Cube) (p : Fin 3 → ℝ) : Prop :=
  ∀ i,p i∈Set.Icc (parameter (lower c) i) (parameter (upper c) i)

theorem exists_cell {N : ℕ} (hN : 0<N) {x : ℝ} (hx : 0≤x) (hxN : x≤N) :
    ∃ i : Fin N,(i:ℝ)≤x ∧ x≤(i:ℝ)+1 := by
  by_cases h : ⌊x⌋₊<N
  · exact ⟨⟨⌊x⌋₊,h⟩,Nat.floor_le hx,(Nat.lt_floor_add_one x).le⟩
  · refine ⟨⟨N-1,by omega⟩,?_,?_⟩
    · have hn : (N:ℝ)≤⌊x⌋₊ := by exact_mod_cast (show N≤⌊x⌋₊ by omega)
      exact (Nat.cast_le.mpr (Nat.sub_le N 1)).trans (hn.trans (Nat.floor_le hx))
    · have he : ((N-1:ℕ):ℝ)+1=N := by exact_mod_cast (show N-1+1=N by omega)
      rw [he]; exact hxN

theorem min_sq_le {a : ℤ} {x : ℝ} (hl : (a:ℝ)≤x) (hu : x≤(a:ℝ)+1) :
    (min (a^2) ((a+1)^2):ℤ)≤x^2 := by
  by_cases ha : 0≤a
  · have ha' : (0:ℝ)≤a := by exact_mod_cast ha
    have hm : ((min (a^2) ((a+1)^2):ℤ):ℝ)≤(a:ℝ)^2 := by
      exact_mod_cast (min_le_left (a^(2:ℕ)) ((a+1)^(2:ℕ)))
    nlinarith
  · have ha' : (a:ℝ)+1≤0 := by exact_mod_cast (show a+1≤0 by omega)
    have hm : ((min (a^2) ((a+1)^2):ℤ):ℝ)≤((a:ℝ)+1)^2 := by
      exact_mod_cast (min_le_right (a^(2:ℕ)) ((a+1)^(2:ℕ)))
    nlinarith

theorem covered (p : Fin 3 → ℝ) (hx : 0≤p 0) (hz : 0≤p 2)
    (hball : (p 0)^2+(p 1)^2+(p 2)^2≤1) :
    ∃ c : Cube,eligible c ∧ Contains c p := by
  have hx1 : p 0≤1 := by nlinarith [sq_nonneg (p 1),sq_nonneg (p 2)]
  have hz1 : p 2≤1 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
  have hy : -1≤p 1 ∧ p 1≤1 := by constructor <;> nlinarith [sq_nonneg (p 0),sq_nonneg (p 2)]
  obtain ⟨i,hi⟩ := exists_cell (N:=5) (by norm_num) (show 0≤5*p 0 by positivity) (by linarith : 5*p 0≤5)
  obtain ⟨j,hj⟩ := exists_cell (N:=10) (by norm_num) (show 0≤5*p 1+5 by linarith) (by linarith : 5*p 1+5≤10)
  obtain ⟨k,hk⟩ := exists_cell (N:=5) (by norm_num) (show 0≤5*p 2 by positivity) (by linarith : 5*p 2≤5)
  let c : Cube := (i,j,k)
  have hc : Contains c p := by
    intro a
    fin_cases a <;> norm_num [c,parameter,lower,upper,Set.mem_Icc] <;> constructor <;> linarith
  refine ⟨c,?_,hc⟩
  have h0 : ((lower c 0:ℤ):ℝ)^2≤(5*p 0)^2 := by
    have hn : (0:ℝ)≤ (i:ℝ) := Nat.cast_nonneg _
    change (i:ℝ)^2≤_
    nlinarith [hi.1]
  have h2 : ((lower c 2:ℤ):ℝ)^2≤(5*p 2)^2 := by
    have hn : (0:ℝ)≤ (k:ℝ) := Nat.cast_nonneg _
    change (k:ℝ)^2≤_
    nlinarith [hk.1]
  have h1 := min_sq_le (a:=lower c 1) (x:=5*p 1)
    (by dsimp [c,lower]; push_cast; linarith [hj.1])
    (by dsimp [c,lower]; push_cast; linarith [hj.2])
  have hdist : (distanceSq c:ℝ)≤25 := by
    simp only [distanceSq,Int.cast_add,Int.cast_pow]
    nlinarith
  exact_mod_cast hdist

theorem cube_lower (c : Cube) (p : Fin 3 → ℝ) (hp : Contains c p) (m : ℝ)
    (hc : ∀ b : Fin 3 → Bool,m≤margin (parameter (fun i => lower c i+if b i then 1 else 0))) :
    m-1/100≤margin p := by
  let lo := parameter (lower c)
  let hi := parameter (upper c)
  let s : Fin 3 → ℝ := fun i => 5*(p i-lo i)
  have hw : ∀ i,hi i-lo i=1/5 := by intro i; simp [lo,hi,parameter,upper]; ring
  have hs : unitBox s := by
    intro i
    have h := hp i
    change lo i≤p i ∧ p i≤hi i at h
    have he := hw i
    dsimp [s]
    constructor <;> linarith
  have he : point lo hi s=p := by
    funext i
    dsimp [point,rescale,s]
    rw [hw i]
    ring
  rw [←he]
  apply cube_margin_lower lo hi s hs hw m
  intro t ht
  let b : Fin 3 → Bool := fun i => decide (t i=1)
  have hb (i : Fin 3) : t i=if b i then 1 else 0 := by
    rcases ht i with h|h <;> simp [b,h]
  have hv : point lo hi t=parameter (fun i => lower c i+if b i then 1 else 0) := by
    funext i
    rw [show point lo hi t i=rescale (lo i) (hi i) (t i) from rfl,hb]
    cases hbi : b i <;> simp [lo,hi,parameter,upper,rescale,hbi]
  rw [hv]
  exact hc b

end
end Erdos513.MixedArithmeticCubeCover
