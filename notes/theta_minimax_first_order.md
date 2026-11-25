# Two-branch minimax first-order conditions

## Completed theorem

`ThetaMinimaxFirstOrder.lean` proves the following reusable theorem for real
functions `F₀,F₁ : ℝ×ℝ → ℝ`.

Suppose `(q,t)` is a local minimum of

\[
M(q,t)=\max\{F_0(q,t),F_1(q,t)\},
\]

both branches are Fréchet differentiable at that point, and their actual
`t` partial derivatives have opposite nonzero signs:

\[
(F_0)_t(F_1)_t<0.
\]

Then

\[
F_0(q,t)=F_1(q,t),\qquad
(F_0)_q(F_1)_t-(F_0)_t(F_1)_q=0.
\]

The theorem uses genuine local minimality and genuine derivatives. It does
not assume a minimax stationarity condition, a determinant equation, a
directional optimality rule, or an implicit branch construction. Pointwise
Fréchet differentiability suffices, so C¹ branches satisfy the regularity
requirement.

## Proof

### Both branches are active

If one branch were strictly larger at the point, continuity would keep it
larger in a neighborhood. In that neighborhood the maximum would equal that
branch. The branch would therefore have a local minimum, so Fermat's theorem
would force its full derivative to vanish. Its nonzero `t` partial derivative
rules that out.

The more general lemma `active_values_eq_of_nonzero` only requires the two
full derivative functionals to be nonzero; it is stated on any real normed
space.

### A common directional derivative must vanish

For two real one-variable functions with equal values and the same derivative,
the maximum has that same derivative. The proof is direct: the right slope of
the maximum is the maximum of the two right slopes, whereas its left slope is
their minimum. Both tend to the common derivative.

Restricting the two active branches to a line therefore shows that every
common directional derivative is zero at a local minimum of their maximum.
This is `common_direction_eq_zero` and again works on any real normed space.

### A division-free determinant direction

In the parameter plane, use

\[
v=\bigl((F_1)_t-(F_0)_t,\;(F_0)_q-(F_1)_q\bigr).
\]

The two directional derivatives are both exactly

\[
(F_0)_q(F_1)_t-(F_0)_t(F_1)_q.
\]

The common-direction lemma forces this value to be zero. No quotient or
implicit-function theorem is needed. Once equality of the active values is
known, this determinant argument does not require the transverse sign
hypothesis.

## Lean interfaces

Import:

```lean
import Erdos513.ThetaMinimaxFirstOrder
```

The general continuous-linear-map version is
`active_and_determinant_zero`. Its derivative inputs are actual `HasFDerivAt`
facts, and the transverse sign condition is
`D₀ (0,1) * D₁ (0,1) < 0`.

The direct partial-derivative version is
`active_and_partial_determinant_zero`. It takes `DifferentiableAt ℝ` for both
branches and states the conclusions using Lean's ordinary `deriv` applied to
the one-coordinate slices.

Two wrappers discharge the passage from a constrained interior minimum:

- `active_and_partial_determinant_zero_of_localMinOn` takes an
  `IsLocalMinOn` fact and membership in the interior of the constraint set.
- `active_and_partial_determinant_zero_of_isMinOn` takes an `IsMinOn` fact
  and interior membership. This is the intended compact-rectangle interface
  once the boundary has been excluded.

## Audit and scope

The module contains 11 named theorems. The audit source is
`lean/Erdos513/ThetaMinimaxFirstOrderAxioms.lean`; its output is
`notes/theta_minimax_first_order_axioms.txt`. The exact source hash is in
`notes/theta_minimax_first_order_source_manifest.json`.

Only `propext`, `Classical.choice`, and `Quot.sound` occur in the axiom audit.
There are no placeholder proofs, extra axioms, or kernel-bypassing checks.

This elementary formalization was prepared with AI assistance for the Section
4 theta minimization in Howe–Huffman–Kohlmeyer–Kruer,
Hexagon2611.00583v1. Construction and regularity of the actual interior-max
branch, its derivative-sign certificate, existence of a compact-box minimizer,
and exclusion of the box boundary remain separate obligations. The theorem
does not assert that those application hypotheses already hold.
