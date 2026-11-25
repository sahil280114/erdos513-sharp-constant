/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modifications (24 November 2026): dedicated certificate namespace and narrow
local imports. The arithmetic and soundness proofs are otherwise preserved.
-/
/-
Enclosures of `e^{iφ}` and `e^{x}` at scale `2^-E` (componentwise radius), Taylor polynomials with the remainder of
`Complex.exp_bound'`, and products with outward rounding.
-/
import Erdos513.Certificates.IntervalArith

namespace Erdos513.Certificates.IntervalKernel

/-- Complex enclosure: `|Re z - c.re / 2^E| ≤ r / 2^E` and `|Im z - c.im / 2^E| ≤ r / 2^E`. -/
structure CE where
  c : GI
  r : Nat
  deriving Repr, Inhabited

/-- Real enclosure: `|x - c / 2^E| ≤ r / 2^E`. -/
structure RE where
  c : Int
  r : Nat
  deriving Repr, Inhabited

/-- Product of complex enclosures, rounded to scale `2^-E`. -/
def CE.mul (E : Nat) (a b : CE) : CE :=
  let p := a.c.mul b.c
  ⟨⟨p.re / ((2 ^ E : Nat) : Int), p.im / ((2 ^ E : Nat) : Int)⟩,
    (a.c.l1 * b.r + b.c.l1 * a.r + 2 * a.r * b.r) / 2 ^ E + 2⟩

/-- Product of real enclosures, rounded to scale `2^-E`. -/
def RE.mul (E : Nat) (a b : RE) : RE :=
  ⟨(a.c * b.c) / ((2 ^ E : Nat) : Int), (a.c.natAbs * b.r + b.c.natAbs * a.r + a.r * b.r) / 2 ^ E + 2⟩

/-- Add `term` to bin `j mod 4`. -/
def binAdd (j : Nat) (term : Int) : Int × Int × Int × Int → Int × Int × Int × Int
  | (s0, s1, s2, s3) =>
    match j % 4 with
    | 0 => (s0 + term, s1, s2, s3)
    | 1 => (s0, s1 + term, s2, s3)
    | 2 => (s0, s1, s2 + term, s3)
    | _ => (s0, s1, s2, s3 + term)

/-- `Σ_{k<n} p^k q^{n-1-k} (n-1)!/k!` split by `k mod 4`, accumulated from `k = n-1` down to `0`;
`f = (n-1)!/k!` for the current `k`. -/
def taylorTerms (p : Int) (q : Nat) (n : Nat) : Nat → Nat → Int × Int × Int × Int → Int × Int × Int × Int
  | 0, _, acc => acc
  | j + 1, f, acc => taylorTerms p q n j (f * j) (binAdd j (p ^ j * ((q ^ (n - 1 - j) * f : Nat) : Int)) acc)

/-- Enclosure of `e^{i p/q}` (`q > 0`) by the Taylor polynomial of degree `< n`, valid when `2|p| ≤ (n+1) q`. -/
def cisTaylor (E : Nat) (p : Int) (q n : Nat) : CE :=
  let (s0, s1, s2, s3) := taylorTerms p q n n 1 (0, 0, 0, 0)
  -- Σ_k (i p/q)^k / k! = (s0 - s2 + i (s1 - s3)) / D,  D = q^{n-1} (n-1)!
  let D : Nat := q ^ (n - 1) * fact (n - 1)
  let re := ((s0 - s2) * ((2 ^ E : Nat) : Int)) / (D : Int)
  let im := ((s1 - s3) * ((2 ^ E : Nat) : Int)) / (D : Int)
  ⟨⟨re, im⟩, (2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * fact n) + 2⟩

/-- Enclosure of `e^{p/q}` (`q > 0`), valid when `2|p| ≤ (n+1) q`. -/
def expTaylor (E : Nat) (p : Int) (q n : Nat) : RE :=
  let (s0, s1, s2, s3) := taylorTerms p q n n 1 (0, 0, 0, 0)
  let D : Nat := q ^ (n - 1) * fact (n - 1)
  ⟨((s0 + s1 + s2 + s3) * ((2 ^ E : Nat) : Int)) / (D : Int),
    (2 * p.natAbs ^ n * 2 ^ E) / (q ^ n * fact n) + 2⟩

end Erdos513.Certificates.IntervalKernel
