# Stream `estrf` — relation-free all-pairs estimate (Section 8.1, tex 388)

Prefix `CyclicRelationFree`.

## STATUS: DONE. `RelationFreeEstimate` is proved with NO hypotheses.

    -- lean/Erdos513/CyclicRelationFree.lean, namespace Erdos513.CyclicRelationFree
    theorem relationFreeEstimate : CyclicPeakEstimates.RelationFreeEstimate

Full name `Erdos513.CyclicRelationFree.relationFreeEstimate`. It is exactly the `Prop` of
`lean/Erdos513/CyclicPeakEstimates.lean` (not restated, not weakened), so
`ResidueClassGap.gap_classification CyclicRelationFree.relationFreeEstimate hte ...` type-checks
after `import Erdos513.CyclicRelationFree` (that application itself was NOT built by me).

`#print axioms Erdos513.CyclicRelationFree.relationFreeEstimate`:
`[propext, Classical.choice, Quot.sound]` (same for every listed lemma below).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` (grep clean).

## Files (all four STABLE — do not edit; no warnings in any log)

| file | lines | VM build |
|---|---|---|
| `lean/Erdos513/CyclicRelationFreeAlgebra.lean` | 114 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-122256-27174.log lines=5` |
| `lean/Erdos513/CyclicRelationFreeMoments.lean` | 174 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-122547-29000.log lines=5` |
| `lean/Erdos513/CyclicRelationFree.lean` | 82 | built in the run below |
| `lean/Erdos513/CyclicRelationFreeAxioms.lean` | 9 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-122557-29144.log lines=17` |

Import chain: `CyclicSparseMoments` → `CyclicRelationFreeAlgebra` → `CyclicRelationFreeMoments`
→ `CyclicRelationFree` (also imports `CyclicPeakEstimates`) → `CyclicRelationFreeAxioms`.

## Exact signatures

`cj` is `starRingEnd ℂ`.

### `CyclicRelationFreeAlgebra` (unit phases `x y : ℂ`)

    noncomputable def sqPos (a b c x y : ℂ) : ℂ   -- 9 harmonics of nonzero frequency
    noncomputable def cuPos (a b c x y : ℂ) : ℂ   -- 18 harmonics of nonzero frequency
    theorem normSq_three_test (p q t x y : ℂ) (hx : normSq x = 1) (hy : normSq y = 1) :
        normSq (p + q * x + t * y) = normSq p + normSq q + normSq t +
          2 * (cj p * q * x + cj p * t * y + cj q * t * (cj x * y)).re
    theorem two_phase_square (a b c x y : ℂ) (hx : normSq x = 1) (hy : normSq y = 1) :
        (2 * (a * x + b * y + c * (cj x * y)).re) ^ 2 =
          2 * (normSq a + normSq b + normSq c) + 2 * (sqPos a b c x y).re
    theorem two_phase_cube (a b c x y : ℂ) (hx : normSq x = 1) (hy : normSq y = 1) :
        (2 * (a * x + b * y + c * (cj x * y)).re) ^ 3 =
          12 * (a * c * cj b).re + 2 * (cuPos a b c x y).re

Every term of `sqPos`/`cuPos` is `coef * (x ^ k * y ^ l)` with `1 ≤ k+l ≤ 3` or
`coef * ((cj x) ^ k * y ^ l)` with `1 ≤ k,l ≤ 3` (literal exponents, including `^ 0`, `^ 1`).

### `CyclicRelationFreeMoments` (`{ι : Type*} [Fintype ι]`)

    theorem weighted_re_mul_eq_zero (w : ι → ℝ) (m : ι → ℂ) (d : ℂ)
        (hm : ∑ i, (w i : ℂ) * m i = 0) : ∑ i, w i * (d * m i).re = 0
    theorem weighted_two_phase_moments (w : ι → ℝ) (φ ψ : ι → ℂ) (a b c : ℂ)
        (hw1 : ∑ i, w i = 1) (hφ : ∀ i, normSq (φ i) = 1) (hψ : ∀ i, normSq (ψ i) = 1)
        (hpos : ∀ k l : ℕ, 1 ≤ k + l → k + l ≤ 3 →
          ∑ i, (w i : ℂ) * ((φ i) ^ k * (ψ i) ^ l) = 0)
        (hneg : ∀ k l : ℕ, 1 ≤ k → k ≤ 3 → 1 ≤ l → l ≤ 3 →
          ∑ i, (w i : ℂ) * ((cj (φ i)) ^ k * (ψ i) ^ l) = 0) :
        (∑ i, w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re)) = 0 ∧
        (∑ i, w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) ^ 2) =
          2 * (normSq a + normSq b + normSq c) ∧
        (∑ i, w i * (2 * (a * φ i + b * ψ i + c * (cj (φ i) * ψ i)).re) ^ 3) =
          12 * (a * c * cj b).re
    theorem triangle_cubic_bound {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
        (hS : A + B + C = 1) :
        12 * (A * B * C) ≤ (17 / 16 : ℝ) * (2 * (A * B + A * C + B * C))
    theorem weighted_relation_free_mean_bound (w : ι → ℝ) (φ ψ : ι → ℂ)
        (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
        (hφ : ∀ i, normSq (φ i) = 1) (hψ : ∀ i, normSq (ψ i) = 1)
        (hpos : …as above…) (hneg : …as above…)
        (p q t : ℂ) (hpqt : normSq p + normSq q + normSq t = 1) :
        (∑ i, w i * ‖p + q * φ i + t * ψ i‖) ≤
          1 - (21 / 125 : ℝ) *
            (normSq p * normSq q + normSq p * normSq t + normSq q * normSq t)

### `CyclicRelationFree` (`{N : ℕ} [NeZero N]`, opens `CyclicPeakEstimates`)

    theorem uniform_pos_moments (u v : ZMod N) (h : RelationFree u v) (k l : ℕ)
        (h1 : 1 ≤ k + l) (h3 : k + l ≤ 3) :
        ∑ j : ZMod N, (((N : ℝ)⁻¹ : ℝ) : ℂ) *
          ((ZMod.stdAddChar (u * j)) ^ k * (ZMod.stdAddChar (v * j)) ^ l) = 0
    theorem uniform_neg_moments (u v : ZMod N) (h : RelationFree u v) (k l : ℕ)
        (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hl1 : 1 ≤ l) (hl3 : l ≤ 3) :
        ∑ j : ZMod N, (((N : ℝ)⁻¹ : ℝ) : ℂ) *
          ((cj (ZMod.stdAddChar (u * j))) ^ k * (ZMod.stdAddChar (v * j)) ^ l) = 0
    theorem cyclic_relation_free_mean_bound (u v : ZMod N) (h : RelationFree u v)
        (p q t : ℂ) (hpqt : normSq p + normSq q + normSq t = 1) :
        (∑ j : ZMod N, (N : ℝ)⁻¹ *
            ‖p + q * ZMod.stdAddChar (u * j) + t * ZMod.stdAddChar (v * j)‖) ≤
          1 - (21 / 125 : ℝ) *
            (normSq p * normSq q + normSq p * normSq t + normSq q * normSq t)
    theorem relationFreeEstimate : CyclicPeakEstimates.RelationFreeEstimate

## How the proof goes (matches tex 388)

`Z = 2 Re(a X + b Y + c conj(X) Y)` with `a = conj p q`, `b = conj p t`, `c = conj q t`,
`X = χ(u j)`, `Y = χ(v j)`. `Z²` and `Z³` are a constant plus `2 Re` of harmonics whose
frequencies `(m,n) ≠ 0` satisfy `max(|m|,|n|,|m+n|) ≤ 3`; `RelationFree u v` makes each of
them a nontrivial character, so its mean is zero. Hence `v₂ = 2(AB+AC+BC)`,
`m₃ = 12 Re(a c conj b) = 12ABC`; `9ABC ≤ (AB+AC+BC)(A+B+C)` gives `m₃ ≤ (2/3) v₂ ≤ (17/16) v₂`,
`CyclicComparisons.weighted_loss_of_sparse_moment_bound` gives the loss `(21/250) v₂`, and
`CyclicPeakBasic.homogenize_three` (with `α = 1`) removes the normalisation.

## NOT DONE

Nothing in this stream's deliverable is open. Out of scope and untouched:
`CyclicPeakEstimates.TwoEdgeEstimate` (another stream), and the use of `relationFreeEstimate`
in `ResidueClassGap.gap_classification` / the final assembly (not built here).
