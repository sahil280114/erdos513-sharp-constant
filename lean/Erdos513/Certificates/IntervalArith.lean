/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modifications (24 November 2026): dedicated certificate namespace and narrow
local imports. The arithmetic and soundness proofs are otherwise preserved.
-/
/-
Exact integer arithmetic for the mt51a certificate checker (core Lean only; compiled for `native_decide`
and reducible by the kernel: structural recursion, no well-founded recursion, no floats).

* `GI`: Gaussian integers; a real number `x` is stored as an integer `m` with an implicit scale `2^-e`.
* lists of `GI` are polynomials in `w` (coefficient of `w^i` at position `i`), multiplied exactly.
* `Dy`: dyadic rationals `m / 2^e` with exact `+`, `*`, comparisons, and directed rounding.
-/

namespace Erdos513.Certificates.IntervalKernel

/-- Gaussian integer `re + i im`. -/
structure GI where
  re : Int
  im : Int
  deriving Repr, Inhabited, DecidableEq

namespace GI
@[inline] def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
@[inline] def mul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
@[inline] def conj (a : GI) : GI := ⟨a.re, -a.im⟩
@[inline] def zero : GI := ⟨0, 0⟩
/-- `|re| + |im|`, an upper bound of the modulus. -/
@[inline] def l1 (a : GI) : Nat := a.re.natAbs + a.im.natAbs
end GI

/-- Sum of two polynomials. -/
def padd : List GI → List GI → List GI
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => x.add y :: padd a b

/-- Scalar multiple of a polynomial. -/
def psmul (c : GI) : List GI → List GI
  | [] => []
  | x :: a => c.mul x :: psmul c a

/-- Product of two polynomials (Horner form: `(x + w a) b = x b + w (a b)`). -/
def pmul : List GI → List GI → List GI
  | [], _ => []
  | x :: a, b => padd (psmul x b) (GI.zero :: pmul a b)

/-- `Re Σ_i a_i b_i` (the shorter list decides the length). -/
def dotRe : List GI → List GI → Int
  | x :: a, y :: b => (x.re * y.re - x.im * y.im) + dotRe a b
  | _, _ => 0

/-- `Σ_i (|Re a_i| + |Im a_i|)`. -/
def l1sum : List GI → Nat
  | [] => 0
  | x :: a => x.l1 + l1sum a

/-- Newton iteration for the integer square root, with fuel. Only used to choose expansion points; no
property of the result is needed except what callers check explicitly. -/
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
    let y := (x + n / x) / 2
    if y < x then isqrtAux fuel n y else x

/-- Approximate (in fact floor) integer square root. -/
def isqrt (n : Nat) : Nat :=
  if n = 0 then 0 else isqrtAux 80 n (2 ^ (n.log2 / 2 + 1))

/-- An integer `v` with `n ≤ v * v` (checked explicitly, so no property of `isqrt` is needed). -/
def sqrtUp (n : Nat) : Nat :=
  let s := isqrt n
  if n ≤ s * s then s else if n ≤ (s + 1) * (s + 1) then s + 1 else n

/-- Factorial (structural recursion). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Ceiling division for a positive divisor: `ceilDiv a d = ⌈a / d⌉`. -/
@[inline] def ceilDiv (a : Int) (d : Int) : Int := -((-a) / d)

/-- Dyadic rational `m / 2^e`. -/
structure Dy where
  m : Int
  e : Nat
  deriving Repr, Inhabited, DecidableEq

namespace Dy
@[inline] def ofInt (z : Int) : Dy := ⟨z, 0⟩
@[inline] def zero : Dy := ⟨0, 0⟩
/-- Rescale to exponent `E ≥ e` (exact). -/
@[inline] def up (a : Dy) (E : Nat) : Int := a.m * ((2 ^ (E - a.e) : Nat) : Int)
@[inline] def add (a b : Dy) : Dy :=
  let E := max a.e b.e
  ⟨a.up E + b.up E, E⟩
/-- Midpoint operation, extracted unchanged from the same source's KTree.lean. -/
@[inline] def mid (a b : Dy) : Dy := let s := a.add b; ⟨s.m, s.e + 1⟩
@[inline] def neg (a : Dy) : Dy := ⟨-a.m, a.e⟩
@[inline] def sub (a b : Dy) : Dy := a.add b.neg
@[inline] def mul (a b : Dy) : Dy := ⟨a.m * b.m, a.e + b.e⟩
@[inline] def le (a b : Dy) : Bool := let E := max a.e b.e; decide (a.up E ≤ b.up E)
@[inline] def lt (a b : Dy) : Bool := let E := max a.e b.e; decide (a.up E < b.up E)
@[inline] def min (a b : Dy) : Dy := if a.le b then a else b
@[inline] def pos (a : Dy) : Bool := decide (0 < a.m)
/-- Upper bound of `a / b` (for `b > 0`) at exponent `k`: `⌈a 2^k / b⌉ / 2^k`. -/
@[inline] def divUp (a b : Dy) (k : Nat) : Dy :=
  -- a / b = (a.m / 2^a.e) / (b.m / 2^b.e) = a.m 2^b.e / (b.m 2^a.e)
  ⟨ceilDiv (a.m * ((2 ^ (b.e + k) : Nat) : Int)) (b.m * ((2 ^ a.e : Nat) : Int)), k⟩
end Dy

end Erdos513.Certificates.IntervalKernel
