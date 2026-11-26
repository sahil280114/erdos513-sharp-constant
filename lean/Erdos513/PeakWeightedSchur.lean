/- Finite combinatorics behind the weighted tail bound of Section 9.1: the
majorant `cq` of the Gram entries (zero unless the index distance is a
multiple of `q=D/g`, and `1/(14π k²)` at distance `kq`), its row sums
(`≤π/42<2/21`), its squared sums (`<1/40²`), a finite Schur test, and the
resulting bounds of the Gram quadratic form and of the cross terms.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Section 9.1.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Prepared with AI assistance. -/
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

namespace Erdos513.PeakWeighted
open scoped Real
noncomputable section

/-- Majorant of the Gram entries at index distance `n`. -/
def cq (q n : ℕ) : ℝ := if q∣n then 1/(14*π*((n/q:ℕ):ℝ)^2) else 0

/-- Truncation of a sequence to the indices `≥s`. -/
def trunc (s : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ := if s≤j then u j else 0

theorem trunc_nonneg {s : ℕ} {u : ℕ → ℝ} (hu : ∀ j, 0≤u j) (j : ℕ) : 0≤trunc s u j := by
  unfold trunc
  split_ifs
  · exact hu j
  · exact le_rfl

theorem trunc_of_le {s j : ℕ} (u : ℕ → ℝ) (h : s≤j) : trunc s u j=u j := if_pos h

theorem cq_nonneg (q n : ℕ) : 0≤cq q n := by
  unfold cq
  split_ifs
  · have := Real.pi_pos
    positivity
  · exact le_rfl

theorem cq_zero (q : ℕ) : cq q 0=0 := by
  simp [cq]

theorem cq_of_lt {q n : ℕ} (hn : n<q) : cq q n=0 := by
  rcases Nat.eq_zero_or_pos n with rfl|h0
  · exact cq_zero q
  · unfold cq
    rw [if_neg (Nat.not_dvd_of_pos_of_lt h0 hn)]

/-- Reindexing the multiples of `q` by their quotients. -/
theorem sum_dvd_le {q : ℕ} (hq : 0<q) {b : ℕ → ℝ} (hb : ∀ k, 0≤b k) (M : ℕ) :
    ∑ n ∈ Finset.range M, (if q∣n then b (n/q) else 0)≤∑ k ∈ Finset.range M, b k := by
  rw [←Finset.sum_filter]
  have hinj : Set.InjOn (fun n : ℕ => n/q)
      ((Finset.range M).filter (fun n => q∣n) : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe,Finset.mem_filter] at hx hy
    have hxy' : x/q=y/q := hxy
    rw [←Nat.div_mul_cancel hx.2,←Nat.div_mul_cancel hy.2,hxy']
  rw [←Finset.sum_image (f:=b) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨n,hn,rfl⟩ := hk
    rw [Finset.mem_filter,Finset.mem_range] at hn
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Nat.div_le_self n q) hn.1
  · intro k _ _
    exact hb k

theorem sum_inv_sq_le (M : ℕ) : ∑ k ∈ Finset.range M, 1/(14*π*(k:ℝ)^2)≤π/84 := by
  have hπ := Real.pi_pos
  have hπ0 := hπ.ne'
  have h := sum_le_hasSum (Finset.range M) (fun k _ => by positivity) hasSum_zeta_two
  have e : ∀ k : ℕ, 1/(14*π*(k:ℝ)^2)=1/(14*π)*(1/(k:ℝ)^2) := by
    intro k
    rw [one_div_mul_one_div]
  simp only [e]
  rw [←Finset.mul_sum]
  calc 1/(14*π)*∑ k ∈ Finset.range M, 1/(k:ℝ)^2≤1/(14*π)*(π^2/6) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _=π/84 := by
        field_simp
        ring

theorem sum_inv_sq_sq_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (1/(14*π*(k:ℝ)^2))^2≤1/1600 := by
  have hπ := Real.pi_pos
  have hπ0 := hπ.ne'
  have h := sum_le_hasSum (Finset.range M) (fun k _ => by positivity) hasSum_zeta_four
  have e : ∀ k : ℕ, (1/(14*π*(k:ℝ)^2))^2=1/(196*π^2)*(1/(k:ℝ)^4) := by
    intro k
    rw [one_div_mul_one_div,div_pow,one_pow]
    congr 1
    ring
  simp only [e]
  rw [←Finset.mul_sum]
  have h3 := Real.pi_lt_d2
  calc 1/(196*π^2)*∑ k ∈ Finset.range M, 1/(k:ℝ)^4≤1/(196*π^2)*(π^4/90) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _=π^2/17640 := by
        field_simp
        ring
    _≤1/1600 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith [mul_pos hπ (sub_pos.mpr h3)]

theorem sum_cq_le {q : ℕ} (hq : 0<q) (M : ℕ) : ∑ n ∈ Finset.range M, cq q n≤π/84 :=
  (sum_dvd_le hq (b:=fun k => 1/(14*π*(k:ℝ)^2))
    (fun k => by have := Real.pi_pos; positivity) M).trans (sum_inv_sq_le M)

theorem sum_cq_sq_le {q : ℕ} (hq : 0<q) (M : ℕ) :
    ∑ n ∈ Finset.range M, (cq q n)^2≤1/1600 := by
  have e : ∀ n : ℕ, (cq q n)^2=if q∣n then (1/(14*π*((n/q:ℕ):ℝ)^2))^2 else 0 := by
    intro n
    unfold cq
    split_ifs
    · rfl
    · norm_num
  simp only [e]
  exact (sum_dvd_le hq (b:=fun k => (1/(14*π*(k:ℝ)^2))^2) (fun k => sq_nonneg _) M).trans
    (sum_inv_sq_sq_le M)

theorem sum_shift_le {F : ℕ → ℝ} (hF : ∀ n, 0≤F n) (s N : ℕ) :
    ∑ j ∈ Finset.range N, F (s+j)≤∑ n ∈ Finset.range (s+N), F n := by
  rw [Finset.sum_range_add]
  have h := Finset.sum_nonneg (s:=Finset.range s) (fun n _ => hF n)
  linarith

theorem sum_sub_le {c : ℕ → ℝ} (hc : ∀ n, 0≤c n) (hc0 : c 0=0) (N j : ℕ) :
    ∑ l ∈ Finset.range N, c (l-j)≤∑ n ∈ Finset.range N, c n := by
  rcases le_total N j with h|h
  · have h0 : ∑ l ∈ Finset.range N, c (l-j)=0 := by
      apply Finset.sum_eq_zero
      intro l hl
      rw [Finset.mem_range] at hl
      rw [show l-j=0 by omega,hc0]
    rw [h0]
    exact Finset.sum_nonneg (fun n _ => hc n)
  · obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range j, c (x-j)=0 := by
      apply Finset.sum_eq_zero
      intro l hl
      rw [Finset.mem_range] at hl
      rw [show l-j=0 by omega,hc0]
    have h2 : ∑ x ∈ Finset.range M, c (j+x-j)=∑ x ∈ Finset.range M, c x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.add_sub_cancel_left]
    rw [h1,h2,zero_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun n _ _ => hc n)

theorem sum_sub_le' {c : ℕ → ℝ} (hc : ∀ n, 0≤c n) (hc0 : c 0=0) {N j : ℕ} (hj : j<N) :
    ∑ l ∈ Finset.range N, c (j-l)≤∑ n ∈ Finset.range N, c n := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le (show j+1≤N by omega)
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range M, c (j-(j+1+x))=0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [show j-(j+1+x)=0 by omega,hc0]
  have h2 : ∑ x ∈ Finset.range (j+1), c (j-x)=∑ x ∈ Finset.range (j+1), c x := by
    have h := Finset.sum_range_reflect c (j+1)
    simpa only [Nat.add_sub_cancel] using h
  rw [h1,h2,add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun n _ _ => hc n)

/-- Row sums of the symmetric majorant: at most `π/42<2/21`. -/
theorem row_sum_le {q : ℕ} (hq : 0<q) {N j : ℕ} (hj : j<N) :
    ∑ l ∈ Finset.range N, (cq q (j-l)+cq q (l-j))≤2/21 := by
  rw [Finset.sum_add_distrib]
  have h1 := (sum_sub_le' (cq_nonneg q) (cq_zero q) hj).trans (sum_cq_le hq N)
  have h2 := (sum_sub_le (cq_nonneg q) (cq_zero q) N j).trans (sum_cq_le hq N)
  have hπ := Real.pi_le_four
  linarith

theorem col_sum_le {q : ℕ} (hq : 0<q) {N l : ℕ} (hl : l<N) :
    ∑ j ∈ Finset.range N, (cq q (j-l)+cq q (l-j))≤2/21 := by
  have h := row_sum_le hq hl
  rw [Finset.sum_congr rfl (fun j _ => add_comm (cq q (j-l)) (cq q (l-j)))]
  exact h

/-- Finite Schur test. -/
theorem schur_bound {N : ℕ} {a : ℕ → ℕ → ℝ} {ρ : ℝ} (hρ : 0≤ρ) (ha : ∀ j l, 0≤a j l)
    (hrow : ∀ j, j<N → ∑ l ∈ Finset.range N, a j l≤ρ)
    (hcol : ∀ l, l<N → ∑ j ∈ Finset.range N, a j l≤ρ) (u v : ℕ → ℝ) :
    ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, a j l*(u j*v l)≤
      ρ*(Real.sqrt (∑ j ∈ Finset.range N, u j^2)*
        Real.sqrt (∑ l ∈ Finset.range N, v l^2)) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N ×ˢ Finset.range N)
    (fun p : ℕ × ℕ => Real.sqrt (a p.1 p.2)*u p.1)
    (fun p : ℕ × ℕ => Real.sqrt (a p.1 p.2)*v p.2)
  rw [Finset.sum_product,Finset.sum_product,Finset.sum_product] at h
  have e1 : ∀ j l, Real.sqrt (a j l)*u j*(Real.sqrt (a j l)*v l)=a j l*(u j*v l) := by
    intro j l
    have hs := Real.mul_self_sqrt (ha j l)
    calc Real.sqrt (a j l)*u j*(Real.sqrt (a j l)*v l)
        =Real.sqrt (a j l)*Real.sqrt (a j l)*(u j*v l) := by ring
      _=a j l*(u j*v l) := by rw [hs]
  have e2 : ∀ j l, (Real.sqrt (a j l)*u j)^2=a j l*u j^2 := by
    intro j l
    rw [mul_pow,Real.sq_sqrt (ha j l)]
  have e3 : ∀ j l, (Real.sqrt (a j l)*v l)^2=a j l*v l^2 := by
    intro j l
    rw [mul_pow,Real.sq_sqrt (ha j l)]
  simp only [e1,e2,e3] at h
  have b1 : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, a j l*u j^2≤
      ρ*∑ j ∈ Finset.range N, u j^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow j (Finset.mem_range.mp hj)) (sq_nonneg _)
  have b2 : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, a j l*v l^2≤
      ρ*∑ l ∈ Finset.range N, v l^2 := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol l (Finset.mem_range.mp hl)) (sq_nonneg _)
  have hsq : Real.sqrt (ρ*∑ j ∈ Finset.range N, u j^2)*
      Real.sqrt (ρ*∑ l ∈ Finset.range N, v l^2)=
      ρ*(Real.sqrt (∑ j ∈ Finset.range N, u j^2)*
        Real.sqrt (∑ l ∈ Finset.range N, v l^2)) := by
    rw [Real.sqrt_mul hρ,Real.sqrt_mul hρ]
    have hs := Real.mul_self_sqrt hρ
    calc Real.sqrt ρ*Real.sqrt (∑ j ∈ Finset.range N, u j^2)*
          (Real.sqrt ρ*Real.sqrt (∑ l ∈ Finset.range N, v l^2))
        =Real.sqrt ρ*Real.sqrt ρ*(Real.sqrt (∑ j ∈ Finset.range N, u j^2)*
          Real.sqrt (∑ l ∈ Finset.range N, v l^2)) := by ring
      _=ρ*(Real.sqrt (∑ j ∈ Finset.range N, u j^2)*
          Real.sqrt (∑ l ∈ Finset.range N, v l^2)) := by rw [hs]
  rw [←hsq]
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt b1) (Real.sqrt_le_sqrt b2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Gram quadratic form.** If the diagonal entries are at most `g`, the
off-diagonal entries are majorized by `cq`, and `q≥6`, then the quadratic form
is at most `g‖u‖²+2(2/21)‖u‖‖u_{≥5}‖` (indices from `0`; the first five
indices form a diagonal block). -/
theorem gram_form_le {q N : ℕ} (hq : 6≤q) {g : ℝ} (γ : ℕ → ℕ → ℝ) (u : ℕ → ℝ)
    (hu : ∀ j, 0≤u j) (hdiag : ∀ j, γ j j≤g)
    (hoff : ∀ j l, j≠l → γ j l≤cq q (j-l)+cq q (l-j)) :
    ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, u j*u l*γ j l≤
      g*∑ j ∈ Finset.range N, u j^2+
        2*(2/21)*(Real.sqrt (∑ j ∈ Finset.range N, u j^2)*
          Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 u j)^2)) := by
  have hq0 : 0<q := by omega
  have ht0 : ∀ j, 0≤trunc 5 u j := trunc_nonneg hu
  have ha0 : ∀ j l, 0≤cq q (j-l)+cq q (l-j) := fun j l =>
    add_nonneg (cq_nonneg _ _) (cq_nonneg _ _)
  have hpt : ∀ j l, u j*u l*γ j l≤(if j=l then g*u j^2 else 0)+
      (cq q (j-l)+cq q (l-j))*(u j*trunc 5 u l)+
      (cq q (j-l)+cq q (l-j))*(trunc 5 u j*u l) := by
    intro j l
    have h1 := mul_nonneg (ha0 j l) (mul_nonneg (hu j) (ht0 l))
    have h2 := mul_nonneg (ha0 j l) (mul_nonneg (ht0 j) (hu l))
    by_cases hjl : j=l
    · subst hjl
      rw [if_pos rfl]
      have h3 := mul_le_mul_of_nonneg_left (hdiag j) (mul_nonneg (hu j) (hu j))
      nlinarith [h1,h2,h3]
    · rw [if_neg hjl]
      have h3 := mul_le_mul_of_nonneg_left (hoff j l hjl) (mul_nonneg (hu j) (hu l))
      by_cases h5l : 5≤l
      · rw [trunc_of_le u h5l] at h1 ⊢
        nlinarith [h1,h2,h3]
      · by_cases h5j : 5≤j
        · rw [trunc_of_le u h5j] at h2 ⊢
          nlinarith [h1,h2,h3]
        · have e1 : cq q (j-l)=0 := cq_of_lt (by omega)
          have e2 : cq q (l-j)=0 := cq_of_lt (by omega)
          rw [e1,e2] at h3 ⊢
          nlinarith [h3]
  have hsum := Finset.sum_le_sum (fun j (_ : j∈Finset.range N) =>
    Finset.sum_le_sum (fun l (_ : l∈Finset.range N) => hpt j l))
  simp only [Finset.sum_add_distrib] at hsum
  have hd : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, (if j=l then g*u j^2 else 0)=
      g*∑ j ∈ Finset.range N, u j^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_ite_eq (Finset.range N) j (fun _ => g*u j^2),if_pos hj]
  have s1 : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (cq q (j-l)+cq q (l-j))*(u j*trunc 5 u l)≤
      2/21*(Real.sqrt (∑ j ∈ Finset.range N, u j^2)*
        Real.sqrt (∑ l ∈ Finset.range N, (trunc 5 u l)^2)) :=
    schur_bound (a:=fun j l => cq q (j-l)+cq q (l-j)) (by norm_num) ha0
      (fun j hj => row_sum_le hq0 hj) (fun l hl => col_sum_le hq0 hl) u (trunc 5 u)
  have s2 : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (cq q (j-l)+cq q (l-j))*(trunc 5 u j*u l)≤
      2/21*(Real.sqrt (∑ j ∈ Finset.range N, (trunc 5 u j)^2)*
        Real.sqrt (∑ l ∈ Finset.range N, u l^2)) :=
    schur_bound (a:=fun j l => cq q (j-l)+cq q (l-j)) (by norm_num) ha0
      (fun j hj => row_sum_le hq0 hj) (fun l hl => col_sum_le hq0 hl) (trunc 5 u) u
  rw [hd] at hsum
  linarith [hsum,s1,s2]

/-- **Cross terms.** A sequence majorized by `cq q (s+j)` (`s≤6≤q`) pairs with
`w` to at most `‖w_{≥6-s}‖/40`. -/
theorem cross_le {q N s : ℕ} (hq : 6≤q) (w x : ℕ → ℝ) (hw : ∀ j, 0≤w j)
    (hx : ∀ j, x j≤cq q (s+j)) :
    ∑ j ∈ Finset.range N, w j*x j≤
      Real.sqrt (∑ j ∈ Finset.range N, (trunc (6-s) w j)^2)/40 := by
  have hq0 : 0<q := by omega
  have hpt : ∀ j, w j*x j≤trunc (6-s) w j*cq q (s+j) := by
    intro j
    unfold trunc
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hx j) (hw j)
    · have e : cq q (s+j)=0 := cq_of_lt (by omega)
      have hxj := hx j
      rw [e] at hxj ⊢
      rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hw j) hxj
  have h1 := Finset.sum_le_sum (fun j (_ : j∈Finset.range N) => hpt j)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (trunc (6-s) w)
    (fun j => cq q (s+j))
  have h3 : ∑ j ∈ Finset.range N, (cq q (s+j))^2≤1/1600 :=
    (sum_shift_le (F:=fun n => (cq q n)^2) (fun n => sq_nonneg _) s N).trans
      (sum_cq_sq_le hq0 _)
  have h4 : Real.sqrt (∑ j ∈ Finset.range N, (cq q (s+j))^2)≤1/40 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,h3.trans (by norm_num)⟩
  have h5 := mul_le_mul_of_nonneg_left h4
    (Real.sqrt_nonneg (∑ j ∈ Finset.range N, (trunc (6-s) w j)^2))
  linarith [h1,h2,h5]

end
end Erdos513.PeakWeighted
