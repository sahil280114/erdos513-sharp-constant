/-
Exact harmonic decompositions for the relation-free three-residue estimate of
Section 8.1 (Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1): the
squared scalar test on two independent unit phases, and the square and cube of
its real fluctuation, split into the constant term and harmonics of nonzero
frequency.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0). New formalization
prepared with AI assistance.
-/
import Erdos513.CyclicSparseMoments

namespace Erdos513.CyclicRelationFreeAlgebra

open Complex
local notation "cj" => (starRingEnd ℂ)

/-- Harmonics of nonzero frequency in the squared fluctuation. -/
noncomputable def sqPos (a b c x y : ℂ) : ℂ :=
  (2 * a * c) * (x ^ 0 * y ^ 1) +
  (b ^ 2) * (x ^ 0 * y ^ 2) +
  (2 * cj c * b) * (x ^ 1 * y ^ 0) +
  (2 * a * b) * (x ^ 1 * y ^ 1) +
  (a ^ 2) * (x ^ 2 * y ^ 0) +
  (2 * cj a * b) * ((cj x) ^ 1 * y ^ 1) +
  (2 * b * c) * ((cj x) ^ 1 * y ^ 2) +
  (2 * cj a * c) * ((cj x) ^ 2 * y ^ 1) +
  (c ^ 2) * ((cj x) ^ 2 * y ^ 2)

/-- Harmonics of nonzero frequency in the cubed fluctuation. -/
noncomputable def cuPos (a b c x y : ℂ) : ℂ :=
  (3 * cj b * b ^ 2 + 6 * cj a * a * b + 6 * cj c * b * c) * (x ^ 0 * y ^ 1) +
  (6 * a * b * c) * (x ^ 0 * y ^ 2) +
  (b ^ 3) * (x ^ 0 * y ^ 3) +
  (3 * cj a * a ^ 2 + 6 * cj b * a * b + 6 * cj c * a * c) * (x ^ 1 * y ^ 0) +
  (3 * cj c * b ^ 2 + 3 * a ^ 2 * c) * (x ^ 1 * y ^ 1) +
  (3 * a * b ^ 2) * (x ^ 1 * y ^ 2) +
  (6 * cj c * a * b) * (x ^ 2 * y ^ 0) +
  (3 * a ^ 2 * b) * (x ^ 2 * y ^ 1) +
  (a ^ 3) * (x ^ 3 * y ^ 0) +
  (3 * cj c * c ^ 2 + 6 * cj a * a * c + 6 * cj b * b * c) * ((cj x) ^ 1 * y ^ 1) +
  (3 * cj a * b ^ 2 + 3 * a * c ^ 2) * ((cj x) ^ 1 * y ^ 2) +
  (3 * b ^ 2 * c) * ((cj x) ^ 1 * y ^ 3) +
  (3 * cj b * c ^ 2 + 3 * (cj a) ^ 2 * b) * ((cj x) ^ 2 * y ^ 1) +
  (6 * cj a * b * c) * ((cj x) ^ 2 * y ^ 2) +
  (3 * b * c ^ 2) * ((cj x) ^ 2 * y ^ 3) +
  (3 * (cj a) ^ 2 * c) * ((cj x) ^ 3 * y ^ 1) +
  (3 * cj a * c ^ 2) * ((cj x) ^ 3 * y ^ 2) +
  (c ^ 3) * ((cj x) ^ 3 * y ^ 3)

/-- The squared scalar test on two unit phases exposes three harmonics. -/
theorem normSq_three_test (p q t x y : ℂ) (hx : normSq x = 1) (hy : normSq y = 1) :
    normSq (p + q * x + t * y) = normSq p + normSq q + normSq t +
      2 * (cj p * q * x + cj p * t * y + cj q * t * (cj x * y)).re := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have hcx := CyclicSparseMoments.conj_eq_inv_of_normSq_eq_one hx
  have hcy := CyclicSparseMoments.conj_eq_inv_of_normSq_eq_one hy
  have he : (normSq (p + q * x + t * y) : ℂ) =
      (normSq p + normSq q + normSq t : ℝ) +
      ((cj p * q * x + cj p * t * y + cj q * t * (cj x * y)) +
        cj (cj p * q * x + cj p * t * y + cj q * t * (cj x * y))) := by
    simp only [ofReal_add, normSq_eq_conj_mul_self, map_add, map_mul,
      starRingEnd_apply, star_star] at *
    rw [hcx, hcy]
    field_simp
    ring
  rw [Complex.add_conj] at he
  exact_mod_cast he

/-- Exact decomposition of the squared real fluctuation. -/
theorem two_phase_square (a b c x y : ℂ) (hx : normSq x = 1) (hy : normSq y = 1) :
    (2 * (a * x + b * y + c * (cj x * y)).re) ^ 2 =
      2 * (normSq a + normSq b + normSq c) + 2 * (sqPos a b c x y).re := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have hcx := CyclicSparseMoments.conj_eq_inv_of_normSq_eq_one hx
  have hcy := CyclicSparseMoments.conj_eq_inv_of_normSq_eq_one hy
  have he : ((a * x + b * y + c * (cj x * y)) +
      cj (a * x + b * y + c * (cj x * y))) ^ 2 =
      (2 * (normSq a + normSq b + normSq c) : ℝ) +
        (sqPos a b c x y + cj (sqPos a b c x y)) := by
    simp only [sqPos, ofReal_mul, ofReal_add, ofReal_ofNat,
      normSq_eq_conj_mul_self, map_add, map_mul, map_pow, map_ofNat,
      starRingEnd_apply, star_star] at *
    rw [hcx, hcy]
    field_simp
    ring
  rw [Complex.add_conj, Complex.add_conj] at he
  exact_mod_cast he

/-- Exact decomposition of the cubed real fluctuation: the only constant term
comes from the two oriented triangles. -/
theorem two_phase_cube (a b c x y : ℂ) (hx : normSq x = 1) (hy : normSq y = 1) :
    (2 * (a * x + b * y + c * (cj x * y)).re) ^ 3 =
      12 * (a * c * cj b).re + 2 * (cuPos a b c x y).re := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have hcx := CyclicSparseMoments.conj_eq_inv_of_normSq_eq_one hx
  have hcy := CyclicSparseMoments.conj_eq_inv_of_normSq_eq_one hy
  have he : ((a * x + b * y + c * (cj x * y)) +
      cj (a * x + b * y + c * (cj x * y))) ^ 3 =
      6 * ((a * c * cj b) + cj (a * c * cj b)) +
      (cuPos a b c x y + cj (cuPos a b c x y)) := by
    simp only [cuPos, map_add, map_mul, map_pow, map_ofNat,
      starRingEnd_apply, star_star] at *
    rw [hcx, hcy]
    field_simp
    ring
  rw [Complex.add_conj, Complex.add_conj, Complex.add_conj] at he
  norm_cast at he
  linarith

end Erdos513.CyclicRelationFreeAlgebra
