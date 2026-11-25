# Correction and gap-sequence formalization for Erdős 513

## Attribution and scope

The mathematical framework and sharp-constant claim are due to Will Howe,
Grant Huffman, Jensen Kohlmeyer and Liam Kruer, **The sharp constant in the
Erdős maximum-term problem**, [Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1).
The original problem is [Erdős 513](https://www.erdosproblems.com/513).

This note records a local correction to Section 9.2 and the accompanying Lean
proofs, together with the discrete and series-theoretic part of the universal
reduction in Section 5. The correction and the formalizations here were produced
in this independent audit. They do not establish a complete Lean formalization
of the sharp maximum-term theorem. In particular, the analytic exclusions of
the forbidden gap patterns and the norm/certificate estimates are separate
dependencies.

The source audited is the v1 TeX whose SHA-256 is
`65f69f0830ba826306858504f0871579be3af2a21347020a9ba3ca438e6e358b`.
All decimal margins below are approximations of exact positive rational bounds
in the independent certificate replay.

## 1. The exact error in the residue classification

Section 9.2 considers three distinct residue characters `0, u, v`. It says that
the same-sign relation `(m,n)=(1,2)`, namely

\[
u+2v=0,
\]

gives an arithmetic progression. This assertion is false. In the additive group
of integers modulo 13 take

\[
\{0,u,v\}=\{0,1,6\}.
\]

Then `1+2·6=0`, and both nonzero characters have order 13. The three possible
midpoint equations fail: `0≠7`, `2≠6` and `12≠1` modulo 13. Therefore this set is
not an arithmetic progression under any ordering. The example also occurs in
the strict-peak residue notation for gaps `(d,E,D)=(12,13,6)`, where the exterior
residues modulo `E` are `-d=1` and `D=6`.

`Correction.lean` checks both the three failed midpoint equations and the
stronger finite statement

```lean
¬ ∃ a d : ZMod 13,
  ({0, 1, 6} : Finset (ZMod 13)) = {a, a + d, a + 2 • d}
```

The latter is proved by Lean's ordinary kernel-reduced `decide`, checking all
starting points and differences. It does not use `native_decide` or a native
evaluation axiom.

This is a counterexample to one classification assertion, not a counterexample
to the manuscript's maximum-term theorem or to every possible norm inequality
on that residue set.

## 2. Complete local repair

The relation gives `u=-2v`. The affine reflection

\[
r\longmapsto v-r
\]

sends the three-point set to

\[
\{0,v,3v\}.
\]

This is exactly the sparse pattern already treated in Section 8.1. The
reflection is an involution, so it preserves distinctness and carries no
implicit quotient or loss of residues. Since `u=-2v`, the additive order of
`u` divides the additive order of `v`. In a finite group this implies

\[
\operatorname{ord}(v)
 =\max\{\operatorname{ord}(u),\operatorname{ord}(v)\}.
\]

Thus the branch assumption that at least one exterior character has order at
least ten supplies the order-at-least-ten assumption for the existing sparse
estimate.

Translation multiplies a character polynomial by a unit character and preserves
its absolute value. Reflection reverses characters; conjugating the arbitrary
coefficient phases restores the original form. The applicable all-pairs
majorant is symmetric in the three component magnitudes. Its strict-peak model
uses unit ceilings and covers the full radial parameter square `[0,1]²`, so
the reassigned case stays in the checked parameter domain.

**Required correction to v1:** retain `(1,1)` in the arithmetic-progression
branch and send `(1,2)` to the sparse `{0,j,3j}` branch and the all-pairs
certificate. No new table, subdivision, radial reorder or numerical comparison
is required.

The independent directed replay of the existing all-pairs certificate checks
all 48 comparison boxes, with minimum certified margin greater than
`0.00177642368467654`. Its non-comparison boxes are included in the separate
exact geometry/pruning audit. The rest of the short-relation classification is
unchanged.

### Lean endpoints for the correction

All the following are in namespace `Erdos513` in
`lean/Erdos513/Correction.lean`:

| Declaration | Formal content |
|---|---|
| `sameSignRelation_reflection_image` | The exact set-image identity in every additive commutative group. |
| `affineReflection_involutive` | The reflection has an inverse, itself. |
| `sameSignRelation_order_dvd` | `addOrderOf u ∣ addOrderOf v`. |
| `sameSignRelation_order_max` | The maximum-order identity when `v` has positive finite order. |
| `sameSignRelation_finite_step_order_at_least` | The finite-group order bound, for any natural threshold. |
| `mod13_same_sign_relation` | The erroneous branch's relation holds at `(1,6)`. |
| `mod13_no_midpoint` | None of the three residues is a midpoint. |
| `mod13_not_affine_AP` | No affine three-term AP equals the witness set. |
| `mod13_orders` | Both exterior orders are 13. |
| `mod13_sparse_reflection` | The corrected sparse image of the concrete witness. |

These statements assume no analytic estimates.

## 3. From forbidden local patterns to the gap dichotomy

Let `d : ℕ → ℕ` be a natural-number sequence. Fix an index `K`, after which the
following three patterns are forbidden:

1. A strict peak: `d(n)<d(n+1)` and `d(n+2)<d(n+1)`.
2. An equal pair followed by a decrease: `d(n)=d(n+1)` and
   `d(n+2)<d(n+1)`.
3. An increase followed by equality: `d(n)<d(n+1)` and
   `d(n+1)=d(n+2)`.

The third condition is the reflected equal-pair exclusion in the manuscript.
Here these conditions are explicit hypotheses; their analytic derivation is
not hidden inside the formal theorem.

If `d(n+2)<d(n+1)`, the first two exclusions force `d(n+1)<d(n)`. Repeated
backward propagation gives the quantitative implication

\[
d(K+m+1)<d(K+m)
\quad\Longrightarrow\quad
d(K+m+1)+(m+1)\le d(K).
\]

Consequently no descent can start at an index at least `K+d(K)`. This proves
eventual nondecrease with an explicit threshold, using only that the sequence
takes values in the natural numbers. Strict positivity is unnecessary.

After that threshold, the third exclusion makes every strict increase
propagate forward. If no increase ever occurs, the tail is constant. If one
does occur, every subsequent step is strictly increasing. Thus

\[
\exists N\ge K,\qquad
\bigl[\forall j,\ d(N+j)=d(N)\bigr]
\quad\text{or}\quad
\bigl[j\mapsto d(N+j)\text{ is strictly increasing}\bigr].
\]

This entire implication is proved in `GapSequence.lean` as
`eventually_constant_or_strictlyIncreasing`. The supporting quantitative
theorems are `descent_chain_bound` and
`eventually_nondecreasing_of_forbidden_patterns`.

## 4. Divergent reciprocal sums force near-equal blocks

The preceding series comparison is also formalized. If the nonnegative
plateau lengths `Δ(n)` are nonsummable and satisfy the uniform bound
`d(n)·Δ(n)≤C` with `d(n)>0`, then `Δ(n)≤C/d(n)`. Summability of the reciprocals
would imply summability of the plateau lengths by comparison. This is
`nonsummable_reciprocal_of_plateau_bound`; the analytic plateau estimate remains
an explicit premise.

For a positive nondecreasing real sequence `d`, suppose

\[
\sum_{n\ge0}\frac1{d(n)}
\]

is not summable. Given any `q>1`, any positive block length `L`, and any starting
threshold `K`, there exists `N≥K` such that all `L` successive ratios in that
block satisfy

\[
d(N+i+1)\le q\,d(N+i),\qquad 0\le i<L.
\]

Indeed, if no such block exists, each block starting at `Ln+K` contains a jump
larger than `q`. Monotonicity on the rest of the block gives

\[
q\,d(Ln+K)<d(L(n+1)+K).
\]

The reciprocal subsequence therefore satisfies the ratio test with ratio
`1/q<1` and is summable. The reciprocal tail is nonnegative and nonincreasing;
summability on its residue class of multiples of `L` then implies summability
of the whole tail. Adding the finite prefix contradicts the premise.

The Lean proof uses Mathlib's ratio test and its antitone residue-class
summability equivalence to make this argument precise. The endpoints are
`nonsummable_reciprocal_nearEqual_blocks` and its `q=1+ε` corollary
`nonsummable_reciprocal_nearEqual_blocks_epsilon`.

The formal statement treats general positive real sequences. It applies to a
positive natural-number gap sequence by coercion. The explicit wrapper
`nonsummable_reciprocal_nearEqual_blocks_of_monotone_tail` handles eventual
monotonicity by discarding a finite initial segment and then restoring the
indices in its conclusion.

## 5. Verification boundary

The files are intended for Lean 4.34.0 with Mathlib revision
`5ed2965256430c3649e86755f9576b54eca72435`, pinned in the surrounding project.
Neither owned source declares a new axiom or contains `sorry` or `admit`.

Both modules compile successfully. The complete `#print axioms` report for
their 23 theorem declarations is saved in `notes/correction_gap_axioms.txt`;
the reproducible commands are in `lean/Erdos513/CorrectionGapAxioms.lean`.
Every reported dependency is one of Lean's standard `propext`,
`Classical.choice` and `Quot.sound` axioms. No theorem uses `sorryAx`,
`Lean.ofReduceBool` or a custom axiom.

The correction's group identities, the finite counterexample, the discrete
gap dichotomy and the reciprocal-series argument are mathematical proof
components. The external exact certificate replays are separately attributed
computations; they have not thereby become Lean proofs. A full Lean proof of
Erdős 513 still requires the analytic reductions, the sharp theta-family
minimization, the local norm estimates and the finite certificates to be
connected to the original entire-function statement inside the kernel.
