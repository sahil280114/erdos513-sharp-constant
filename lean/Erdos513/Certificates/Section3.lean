import Erdos513.Certificates.Section3Data
import Erdos513.Certificates.DensePolynomial
import Erdos513.Certificates.Bernstein

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos513.Certificates.Section3

open scoped BigOperators

def beta (d j k : ℕ) : ℚ :=
  (scaledBernstein d j k : ℚ) / ((commonFactor : ℚ)*2^(17*d)*(D : ℚ)^72)

def upperSquared : ℚ := 17091714299^2 / 10^20

def denseBernstein (n k : ℕ) : List ℚ :=
  DensePolynomial.scale (Nat.choose n k : ℚ) (DensePolynomial.mul (DensePolynomial.pow [0,1] k) (DensePolynomial.pow [1,-1] (n-k)))

def normalizedPolynomial : List ℚ :=
  DensePolynomial.scale (1/(D : ℚ)^72) (cCoeffs.map (fun z => (z : ℚ)))

def bernsteinRepresentation (d j : ℕ) : List ℚ :=
  DensePolynomial.sum ((List.range 18).map (fun k => DensePolynomial.scale (beta d j k) (denseBernstein 17 k)))

def affine (d j : ℕ) : List ℚ := [(j : ℚ)/2^d, 1/2^d]

def CellIdentity (d j : ℕ) : Prop :=
  DensePolynomial.pad 20 (DensePolynomial.comp normalizedPolynomial (affine d j)) =
    DensePolynomial.pad 20 (bernsteinRepresentation d j)

instance (d j : ℕ) : Decidable (CellIdentity d j) :=
  inferInstanceAs (Decidable (DensePolynomial.pad 20 (DensePolynomial.comp normalizedPolynomial (affine d j)) =
    DensePolynomial.pad 20 (bernsteinRepresentation d j)))

theorem identity_1_0 : CellIdentity 1 0 := by decide +kernel
theorem identity_2_3 : CellIdentity 2 3 := by decide +kernel
theorem identity_3_4 : CellIdentity 3 4 := by decide +kernel
theorem identity_4_11 : CellIdentity 4 11 := by decide +kernel
theorem identity_5_21 : CellIdentity 5 21 := by decide +kernel
theorem identity_6_41 : CellIdentity 6 41 := by decide +kernel
theorem identity_7_80 : CellIdentity 7 80 := by decide +kernel
theorem identity_8_162 : CellIdentity 8 162 := by decide +kernel
theorem identity_9_327 : CellIdentity 9 327 := by decide +kernel
theorem identity_10_652 : CellIdentity 10 652 := by decide +kernel
theorem identity_11_1306 : CellIdentity 11 1306 := by decide +kernel
theorem identity_11_1307 : CellIdentity 11 1307 := by decide +kernel

theorem D_pos : (0 : ℤ) < D := by decide +kernel

theorem beta_le (d j k : ℕ) (hc : BernsteinCellCertificate d j) (hk : k < 18) :
    beta d j k ≤ upperSquared := by
  have hd : (0 : ℚ) < D := by exact_mod_cast D_pos
  have hp : (0 : ℚ) < (commonFactor : ℚ)*2^(17*d)*(D : ℚ)^72 := by
    unfold commonFactor
    positivity
  unfold beta upperSquared
  apply (div_le_div_iff₀ hp (by norm_num : (0 : ℚ) < 10^20)).2
  have h := hc ⟨k,hk⟩
  have hq : (10^20 : ℚ) * (scaledBernstein d j k : ℚ) ≤
      (commonFactor : ℚ) * 2^(17*d) * (D : ℚ)^72 * 17091714299^2 := by
    exact_mod_cast h
  simpa [mul_comm, mul_left_comm, mul_assoc] using hq

theorem eval_denseBernstein (n k : ℕ) (x : ℝ) :
    DensePolynomial.eval₂ (Rat.castHom ℝ) (denseBernstein n k) x =
      (bernsteinPolynomial ℝ n k).eval x := by
  simp [denseBernstein, DensePolynomial.eval₂, bernsteinPolynomial, sub_eq_add_neg, mul_assoc]

theorem list_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem representation_le (d j : ℕ) (hc : BernsteinCellCertificate d j)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    DensePolynomial.eval₂ (Rat.castHom ℝ) (bernsteinRepresentation d j) x ≤ (upperSquared : ℝ) := by
  simp only [bernsteinRepresentation, DensePolynomial.eval₂_sum, List.map_map, Function.comp_def,
    DensePolynomial.eval₂_scale, eval_denseBernstein]
  rw [list_range_sum]
  apply bernstein_combination_le 17 (fun k => (beta d j k : ℝ)) (upperSquared : ℝ) x hx hx1
  intro k hk
  have hb := beta_le d j k hc (Finset.mem_range.mp hk)
  exact_mod_cast hb

theorem bound_on_cell (d j : ℕ) (hc : BernsteinCellCertificate d j)
    (hi : CellIdentity d j) (y : ℝ)
    (hlo : (j : ℝ)/2^d ≤ y) (hhi : y ≤ (j+1 : ℝ)/2^d) :
    DensePolynomial.eval₂ (Rat.castHom ℝ) normalizedPolynomial y ≤ (upperSquared : ℝ) := by
  let x : ℝ := 2^d*y-j
  have hp : (0 : ℝ) < 2^d := by positivity
  have hx : 0 ≤ x := by
    have h := (div_le_iff₀ hp).mp hlo
    dsimp [x]
    nlinarith
  have hx1 : x ≤ 1 := by
    have h := (le_div_iff₀ hp).mp hhi
    dsimp [x]
    nlinarith
  have heq := congrArg (fun p : List ℚ => DensePolynomial.eval₂ (Rat.castHom ℝ) p x) hi
  simp only [DensePolynomial.eval₂_pad, DensePolynomial.eval₂_comp] at heq
  have ha : DensePolynomial.eval₂ (Rat.castHom ℝ) (affine d j) x = y := by
    simp [affine, DensePolynomial.eval₂, x]
    field_simp
    ring
  rw [ha] at heq
  rw [heq]
  exact representation_le d j hc x hx hx1

theorem normalizedPolynomial_le (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    DensePolynomial.eval₂ (Rat.castHom ℝ) normalizedPolynomial y ≤ (upperSquared : ℝ) := by
  by_cases h0 : y ≤ (1 : ℝ) / 2
  · exact bound_on_cell 1 0 cell_1_0 identity_1_0 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h1 : y ≤ (5 : ℝ) / 8
  · exact bound_on_cell 3 4 cell_3_4 identity_3_4 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h2 : y ≤ (81 : ℝ) / 128
  · exact bound_on_cell 7 80 cell_7_80 identity_7_80 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h3 : y ≤ (163 : ℝ) / 256
  · exact bound_on_cell 8 162 cell_8_162 identity_8_162 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h4 : y ≤ (653 : ℝ) / 1024
  · exact bound_on_cell 10 652 cell_10_652 identity_10_652 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h5 : y ≤ (1307 : ℝ) / 2048
  · exact bound_on_cell 11 1306 cell_11_1306 identity_11_1306 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h6 : y ≤ (1308 : ℝ) / 2048
  · exact bound_on_cell 11 1307 cell_11_1307 identity_11_1307 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h7 : y ≤ (328 : ℝ) / 512
  · exact bound_on_cell 9 327 cell_9_327 identity_9_327 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h8 : y ≤ (42 : ℝ) / 64
  · exact bound_on_cell 6 41 cell_6_41 identity_6_41 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h9 : y ≤ (22 : ℝ) / 32
  · exact bound_on_cell 5 21 cell_5_21 identity_5_21 y (by norm_num; linarith) (by norm_num; linarith)
  by_cases h10 : y ≤ (12 : ℝ) / 16
  · exact bound_on_cell 4 11 cell_4_11 identity_4_11 y (by norm_num; linarith) (by norm_num; linarith)
  exact bound_on_cell 2 3 cell_2_3 identity_2_3 y (by norm_num; linarith) (by norm_num; linarith)

def realL : List ℚ := lCoeffs.map (fun z => (z.1 : ℚ))
def imagL : List ℚ := lCoeffs.map (fun z => (z.2 : ℚ))

def squaredNormPolynomial : List ℚ :=
  DensePolynomial.scale (1/(D : ℚ)^72)
    (DensePolynomial.scale 4 (DensePolynomial.mul [0,1]
      (DensePolynomial.add (DensePolynomial.mul realL realL) (DensePolynomial.mul imagL imagL))))

theorem squared_norm_identity :
    DensePolynomial.pad 20 normalizedPolynomial =
      DensePolynomial.pad 20 squaredNormPolynomial := by decide +kernel

noncomputable def R8 (y : ℝ) : ℝ :=
  4*y*((DensePolynomial.eval₂ (Rat.castHom ℝ) realL y)^2 +
    (DensePolynomial.eval₂ (Rat.castHom ℝ) imagL y)^2) / (D : ℝ)^72

theorem R8_eq (y : ℝ) : R8 y = DensePolynomial.eval₂ (Rat.castHom ℝ) normalizedPolynomial y := by
  have h := congrArg (fun p : List ℚ => DensePolynomial.eval₂ (Rat.castHom ℝ) p y)
    squared_norm_identity
  simp only [DensePolynomial.eval₂_pad] at h
  rw [h]
  simp [R8, squaredNormPolynomial, DensePolynomial.eval₂, pow_two]
  ring

/-- The full degree17 squared-norm polynomial bound on the unit interval. -/
theorem R8_le (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) : R8 y ≤ (upperSquared : ℝ) := by
  rw [R8_eq]
  exact normalizedPolynomial_le y hy hy1

def q : ℚ := 200000000000000 / 713637088446737
def t : ℚ := 4346017547 / 10000000000
def U : ℚ := 17091714299 / 10^10

theorem q_positive_small : 0 < q ∧ q < 3/10 := by decide +kernel
theorem tail_bound : 2*q^45/(1-q^10) < 1/10^20 := by decide +kernel
theorem final_upper_bound : U + 1/10^20 < 170917143/10^8 := by decide +kernel
theorem upperSquared_eq : upperSquared = U^2 := by decide +kernel

end Erdos513.Certificates.Section3
