import Erdos513.Certificates.SpectralCover

/-! An explicit real input environment for the spectral graph. Only the 28
listed tail coordinates are used; the zero values after them simply make the
finite input vector a total function on the natural numbers. -/

namespace Erdos513.Certificates.Spectral

noncomputable def environment (q t X y : ℝ) (noise : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then q else if i = 1 then t else if i = 2 then X else if i = 3 then y else
  if i < 32 then noise (i - 4) else 0

theorem environment_domain (q t X y : ℝ) (noise : ℕ → ℝ)
    (hq : (28010 / 100000 : ℝ) ≤ q ∧ q ≤ 28040 / 100000)
    (ht : (43450 / 100000 : ℝ) ≤ t ∧ t ≤ 43472 / 100000)
    (hX : -1 ≤ X ∧ X ≤ 1)
    (hy : (633 / 1000 : ℝ) ≤ y ∧ y ≤ 643 / 1000)
    (hn : ∀ j < 28, |noise j| ≤ (1 / 10^12 : ℝ)) :
    Domain (environment q t X y noise) := by
  constructor
  · simpa [environment] using hq.1
  · simpa [environment] using hq.2
  · simpa [environment] using ht.1
  · simpa [environment] using ht.2
  · simpa [environment] using hX.1
  · simpa [environment] using hX.2
  · simpa [environment] using hy.1
  · simpa [environment] using hy.2
  · intro i hi hi32
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    simpa [environment, h0, h1, h2, h3, hi32] using
      abs_le.mp (hn (i - 4) (by omega))
  · intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    have h32 : ¬ i < 32 := by omega
    simp [environment, h0, h1, h2, h3, h32]

end Erdos513.Certificates.Spectral
