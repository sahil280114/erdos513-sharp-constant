# Consecutive exposed transitions and divergent plateau lengths

## Attribution and completed scope

`lean/Erdos513/ExposedSequence.lean` formalizes the construction of a complete
late sequence of consecutive exposed Taylor indices used in Section 5 of
Howe, Huffman, Kohlmeyer and Kruer, *The sharp constant in the Erdős
maximum-term problem*, [Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1).

The maximal-lifespan endpoint proof adapts the upper-endpoint argument in
Tejasvi Singh Tomar's `Mt51a.exists_event`, from
[maximum-term-bound](https://github.com/tejasvi/maximum-term-bound), tag `v4`,
commit `2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1`. The imported source and the
adaptation retain the Apache-2.0 attribution. The consecutive recursive
construction and its connections are new formalizations in this project.

The result concerns the actual Taylor terms of an actual transcendental
entire function. Together with `ExposedTies.lean`, it derives the entire
transition sequence from an eventual norm cap below `√3`; it does not assume
an abstract sequence of exposed vertices as an unexplained premise.

## Main theorem

Suppose `f` is transcendental entire, `R₀>0`, `C<√3`, and

\[
M(r,f)\le C\mu(r,f)\qquad (r\ge R_0).
\]

Then `exists_consecutive_exposed_sequence_of_cap` constructs positive radii
`R(j)` and natural-number indices `N(j)` with all of these properties:

- Every radius is at least `R₀`.
- Both `R` and `N` are strictly increasing.
- `R(j)→+∞`.
- The complete set of maximum-term indices at `R(j)` is precisely
  `{N(j),N(j+1)}`.
- `N(j+1)` is maximal throughout `[R(j),R(j+1)]`.
- `N(j+1)` is the unique maximal index throughout `(R(j),R(j+1))`.

The abstract version, `exists_consecutive_exposed_sequence`, replaces the
analytic cap by the explicit premise `NoTripleMaxAt f r` at every radius
above the threshold. The cap version discharges that premise by the actual
Parseval/Bessel proof in `ExposedTies.lean`.

## 1. Maximal lifespan of an active index

Fix a positive radius `r` and an index `n` maximal there. Let

\[
J=\{\rho\ge r:\ n\text{ is maximal at }\rho\}.
\]

This set is nonempty, closed and bounded above. Closedness follows by
intersecting the closed inequalities between individual continuous Taylor
terms. Boundedness follows because a transcendental entire function has a
nonzero Taylor coefficient of index greater than `n`, which eventually
outgrows the `n`th term.

Its supremum `R` belongs to `J`, and `n` is never maximal after `R`. At `R`
there must be another maximal index `m>n`. If all greater indices were
strictly smaller there, compare with an active index at `R+1`; index
monotonicity restricts any active index just to the right of `R` to a finite
range. The finitely many strict coefficient inequalities persist on a small
right neighbourhood, leaving no possible maximum. This contradiction proves
the upper neighbour exists.

`exists_last_transition` proves the endpoint and all associated activity
claims. It correctly concludes **`R≥r`** for an arbitrary active input index:
if `n` is already the lower member of a tie, its lifespan can end immediately.

## 2. Strict progress for an upper tied index

Suppose `l<n` are both maximal at the starting radius. Apply the endpoint
construction to the upper index `n`. If its final radius were the starting
radius again, the greater neighbour `m>n` would yield the triple `l<n<m`
of simultaneous maxima. The no-triple hypothesis excludes this, so the next
radius is strictly larger.

`exists_next_transition_of_lower_tie` proves this precise strict-progress
statement. No unsupported assertion that every arbitrary active index has a
positive remaining lifespan is used.

If one index is maximal at both endpoints of an interval, index monotonicity
forces every maximum in the open interval to have that same index.
Existence of a maximum supplies its activity throughout the closed interval.
These facts are `isMax_between` and `isMax_unique_between`.

## 3. Recursive consecutive construction

A `TransitionState` records a positive radius, a lower and upper tied index,
their strict order, their actual `IsMax` proofs and the starting-radius
bound. Tomar's event theorem supplies an initial state beyond any prescribed
threshold.

The successor construction advances the upper index to its last active
radius. That index becomes the lower member of the next tie, and its greater
neighbour becomes the new upper member. A choice function is iterated to
obtain infinitely many states. The retained upper/lower equality guarantees
that the resulting indices really are successive elements of one chain.

Exclusion of triple ties identifies exactly the two active indices at each
knot. The open interval between knots has the single active index shared by
its endpoints, so no hidden transition has been skipped.

## 4. Why the radii tend to infinity

Strictly increasing natural-number indices satisfy `N(j)≥j`. Fix any finite
real bound `B` and take one active index `m` at a positive radius larger than
`B`. If the `(m+1)`st constructed radius were still below `B`, index
monotonicity would imply

\[
N(m+1)\le m,
\]

contradicting `N(m+1)≥m+1`. Thus the radii are unbounded. Their monotonicity
upgrades this to `Tendsto R atTop atTop`.

This argument is formalized independently as `exposed_radii_tendsto_atTop`.
It rules out accumulation of the constructed transitions at any finite
positive radius, without adding a separate local-finiteness assumption.

## 5. Positive gaps and divergent logarithmic plateau lengths

The following three additional consequences are proved:

\[
d_j=N(j+1)-N(j)>0,
\]

\[
\Delta_j=\log R(j+1)-\log R(j)>0,
\]

and

\[
\sum_{j\ge0}\Delta_j\quad\text{is not summable}.
\]

The last statement follows from the exact telescoping identity

\[
\sum_{j<n}\Delta_j=\log R(n)-\log R(0)
\]

and the proved divergence of `R(n)`. This discharges the plateau-length
nonsummability input needed by the separate reciprocal-gap comparison in
`GapSequence.lean`; the analytic uniform bound on `d_j·Δ_j` remains a separate
local-estimate obligation.

## Verification and remaining boundary

The module compiles with the pinned Lean 4.34.0 / Mathlib environment. The
complete theorem axiom audit is in `notes/exposed_sequence_axioms.txt`, with
commands in `lean/Erdos513/ExposedSequenceAxioms.lean`. No theorem declares a
new axiom, uses `sorry` or employs a native evaluation shortcut.

This closes construction, consecutiveness, strict progress, cofinality and
divergence of logarithmic plateau lengths under the actual cap assumption.
The finite Taylor truncation/reversal argument and the analytic exclusion of
the forbidden gap patterns remain separate. The new result does not assume
those exclusions or claim that their certificate proofs have been formalized.
