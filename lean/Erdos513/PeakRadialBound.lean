/- The ordinary two-point inequality of Section 9.1. Cauchy--Schwarz against
the two separate outer Parseval budgets bounds the tails of the middle-knot
test by `B(y,c;C²-2)` and `B(β,c;C²-2)`, so that for every `c=cos(θ/2)`
`2c≤C+B(y,c;C²-2)+B(β,c;C²-2)`. Since `B` is increasing in its budget and in
its radial argument, `C` may be replaced by any larger constant (`C₀` or
`C₁`, giving the budgets `T₀`, `T`) and `y`, `β` by ceilings.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakRadialPairing
import Erdos513.PeakRadialSeries
import Erdos513.PeakRadialBessel

namespace Erdos513.PeakRadial
open Complex ThreeKnotProfiles LocalKnotsDuality PeakTailDefs
noncomputable section

variable {f : ℂ → ℂ}

/-- Cauchy--Schwarz for a tail whose terms are at most
`|cos((j+1/2)θ)|·U^j·λ_j` (`j=m+1`) when the `λ_j²` have total at most `T-U²`:
the tail is summable and bounded by `B(U,cos(θ/2);T)`. -/
theorem norm_tsum_le_B {t : ℕ → ℂ} {lam : ℕ → ℝ} {U T θ : ℝ} (hU0 : 0≤U) (hU1 : U<1)
    (ht : ∀ m, ‖t m‖≤|Real.cos (((m:ℝ)+1+1/2)*θ)| *U^(m+1)*lam m)
    (hE : ∀ N, ∑ m ∈ Finset.range N, lam m^2≤T-U^2) :
    Summable t ∧ ‖∑' m, t m‖≤B U (Real.cos (θ/2)) T := by
  have hS := hasSum_S hU0 hU1 θ
  have hS0 : 0≤S U (Real.cos (θ/2)) :=
    HasSum.nonneg (fun m => mul_nonneg (pow_nonneg hU0 _) (sq_nonneg _)) hS
  have hpart : ∀ N, ∑ m ∈ Finset.range N, ‖t m‖≤B U (Real.cos (θ/2)) T := by
    intro N
    have h1 : ∑ m ∈ Finset.range N, ‖t m‖≤
        ∑ m ∈ Finset.range N, (|Real.cos (((m:ℝ)+1+1/2)*θ)| *U^(m+1))*lam m :=
      Finset.sum_le_sum (fun m _ => ht m)
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N)
      (fun m => |Real.cos (((m:ℝ)+1+1/2)*θ)| *U^(m+1)) lam
    have he : ∀ m : ℕ, (|Real.cos (((m:ℝ)+1+1/2)*θ)| *U^(m+1))^2=
        U^(2*(m+1))*Real.cos (((m:ℝ)+1+1/2)*θ)^2 := by
      intro m
      rw [mul_pow,sq_abs]
      ring
    have h3 : ∑ m ∈ Finset.range N, (|Real.cos (((m:ℝ)+1+1/2)*θ)| *U^(m+1))^2≤
        S U (Real.cos (θ/2)) := by
      simp only [he]
      exact sum_le_hasSum _ (fun m _ => mul_nonneg (pow_nonneg hU0 _) (sq_nonneg _)) hS
    have h4 := hE N
    calc ∑ m ∈ Finset.range N, ‖t m‖
        ≤Real.sqrt (∑ m ∈ Finset.range N, (|Real.cos (((m:ℝ)+1+1/2)*θ)| *U^(m+1))^2)*
          Real.sqrt (∑ m ∈ Finset.range N, lam m^2) := h1.trans h2
      _≤Real.sqrt (S U (Real.cos (θ/2)))*Real.sqrt (T-U^2) :=
        mul_le_mul (Real.sqrt_le_sqrt h3) (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
      _=B U (Real.cos (θ/2)) T := by
        unfold B
        rw [mul_comm (T-U^2),Real.sqrt_mul hS0]
  have hsn : Summable (fun m => ‖t m‖) :=
    summable_of_sum_range_le (fun m => norm_nonneg _) hpart
  exact ⟨hsn.of_norm,(norm_tsum_le_tsum_norm hsn).trans
    (Real.tsum_le_of_sum_range_le (fun m => norm_nonneg _) hpart)⟩

/-- A cap of a knot configuration is nonnegative. -/
theorem cap_nonneg (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ} (hcap : K.Capped C) :
    0≤C :=
  (norm_nonneg _).trans (profile_cap hf.continuous (K.radius_pos 1) (isMax_one_one K)
    (hcap 1) (K.index 1) 0)

/-- **Ordinary bound of the lower tail** (left Parseval budget). -/
theorem norm_lowerTail_le (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) {C : ℝ} (hcap : K.Capped C) (θ : ℝ) :
    ‖lowerTail K θ‖≤B (y K) (Real.cos (θ/2)) (C^2-2) := by
  unfold lowerTail
  refine (norm_tsum_le_B (y_pos K).le (y_lt_one K)
    (lam:=fun m => ‖coefficient f (K.radius 0) (K.index 1) (-(((m:ℤ)+1)*(K.gap 1:ℤ)))‖)
    (fun m => ?_) (fun N => left_energy hf K hleft hcap N)).2
  have hn : ‖lowerWeight K θ m*
      coefficient f (K.radius 1) (K.index 1) (-(((m:ℤ)+1)*(K.gap 1:ℤ)))‖=
      |Real.cos (((m:ℝ)+1+1/2)*θ)| *(y K)^(m+1)*
        ‖coefficient f (K.radius 0) (K.index 1) (-(((m:ℤ)+1)*(K.gap 1:ℤ)))‖ := by
    rw [norm_mul,norm_lowerWeight,lower_transport,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (y_pos K).le _),mul_assoc]
  exact hn.le

/-- **Ordinary bound of the upper tail** (right Parseval budget). -/
theorem norm_upperTail_le (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hright : K.gap 2<K.gap 1) {C : ℝ} (hcap : K.Capped C) (θ : ℝ) :
    ‖upperTail K θ‖≤B (β K) (Real.cos (θ/2)) (C^2-2) := by
  unfold upperTail
  refine (norm_tsum_le_B (β_pos K).le (β_lt_one K)
    (lam:=fun m => ‖coefficient f (K.radius 2) (K.index 2) (((m:ℤ)+1)*(K.gap 1:ℤ))‖)
    (fun m => ?_) (fun N => right_energy hf K hright hcap N)).2
  have hn : ‖upperWeight K θ m*
      coefficient f (K.radius 1) (K.index 1) (((m:ℤ)+2)*(K.gap 1:ℤ))‖=
      |Real.cos (((m:ℝ)+1+1/2)*θ)| *(β K)^(m+1)*
        ‖coefficient f (K.radius 2) (K.index 2) (((m:ℤ)+1)*(K.gap 1:ℤ))‖ := by
    rw [norm_mul,norm_upperWeight,upper_transport,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (β_pos K).le _),mul_assoc]
  exact hn.le

/-- **The two-point inequality at the middle knot** (Section 9.1), with the
actual cap `C` and the two separate budgets `C²-2-y²`, `C²-2-β²`. -/
theorem two_point_bound (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hcap : K.Capped C)
    (θ : ℝ) :
    2*Real.cos (θ/2)≤
      C+B (y K) (Real.cos (θ/2)) (C^2-2)+B (β K) (Real.cos (θ/2)) (C^2-2) := by
  have h := two_point_le_norm hf K hcap θ
  have h1 := norm_lowerTail_le hf K hleft hcap θ
  have h2 := norm_upperTail_le hf K hright hcap θ
  linarith

/-- `B` is increasing in its budget. -/
theorem B_mono_budget {U c T T' : ℝ} (hU0 : 0≤U) (hU1 : U<1) (hc : c∈Set.Icc (-1:ℝ) 1)
    (hTT' : T≤T') : B U c T≤B U c T' := by
  unfold B
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (by linarith) (S_nonneg hU0 hU1 hc))

/-- The two-point inequality for any `c∈[-1,1]` and any constant `D≥C`:
`2c≤D+B(y,c;D²-2)+B(β,c;D²-2)`. With `D=C₀` this is the `T₀` form and with
`D=C₁` the `T` form of the paper. -/
theorem two_point_bound_of_le (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C D : ℝ} (hCD : C≤D)
    (hcap : K.Capped C) {c : ℝ} (hc : c∈Set.Icc (-1:ℝ) 1) :
    2*c≤D+B (y K) c (D^2-2)+B (β K) c (D^2-2) := by
  have hT : C^2-2≤D^2-2 := by
    have h := pow_le_pow_left₀ (cap_nonneg hf K hcap) hCD 2
    linarith
  have h1 := B_mono_budget (y_pos K).le (y_lt_one K) hc hT
  have h2 := B_mono_budget (β_pos K).le (β_lt_one K) hc hT
  obtain ⟨θ,rfl⟩ := exists_angle hc
  have h := two_point_bound hf K hleft hright hcap θ
  linarith

/-- The two-point inequality with ceilings `Y≥y`, `Z≥β` and a budget
`T≥C²-2` with `2Y²≤T`, `2Z²≤T`. -/
theorem two_point_bound_ceil (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C : ℝ} (hcap : K.Capped C)
    {c Y Z T : ℝ} (hc : c∈Set.Icc (-1:ℝ) 1) (hT : C^2-2≤T) (hy : y K≤Y) (hβ : β K≤Z)
    (hY1 : Y<1) (hZ1 : Z<1) (hY : 2*Y^2≤T) (hZ : 2*Z^2≤T) :
    2*c≤C+B Y c T+B Z c T := by
  have h1 := B_mono (y_pos K).le hy hY1 hT hY hc
  have h2 := B_mono (β_pos K).le hβ hZ1 hT hZ hc
  obtain ⟨θ,rfl⟩ := exists_angle hc
  have h := two_point_bound hf K hleft hright hcap θ
  linarith

/-- **Kernel-checkable two-point exclusion.** If rational certificates
`(D²-2-Y²)S(Y,c)≤b₁²`, `(D²-2-Z²)S(Z,c)≤b₂²` give `D+b₁+b₂<2c`, then no peak
configuration capped by `C≤D` has `y≤Y` and `β≤Z`. -/
theorem two_point_exclusion (hf : Differentiable ℂ f) (K : LocalKnots f)
    (hleft : K.gap 0<K.gap 1) (hright : K.gap 2<K.gap 1) {C D : ℝ} (hCD : C≤D)
    (hcap : K.Capped C) {c Y Z b₁ b₂ : ℝ} (hc : c∈Set.Icc (-1:ℝ) 1) (hY1 : Y<1) (hZ1 : Z<1)
    (hY : 2*Y^2≤D^2-2) (hZ : 2*Z^2≤D^2-2) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂)
    (h₁ : (D^2-2-Y^2)*S Y c≤b₁^2) (h₂ : (D^2-2-Z^2)*S Z c≤b₂^2)
    (hgap : D+b₁+b₂<2*c) : ¬(y K≤Y ∧ β K≤Z) := by
  rintro ⟨hy,hβ⟩
  have hT : C^2-2≤D^2-2 := by
    have h := pow_le_pow_left₀ (cap_nonneg hf K hcap) hCD 2
    linarith
  have h := two_point_bound_ceil hf K hleft hright hcap hc hT hy hβ hY1 hZ1 hY hZ
  have e1 := B_le_of_sq_le hb₁ h₁
  have e2 := B_le_of_sq_le hb₂ h₂
  linarith

end
end Erdos513.PeakRadial
