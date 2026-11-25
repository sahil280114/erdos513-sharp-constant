# Compact-alphabet periodic approximation

The periodic closing argument is a component of Section 12 of Howe, Huffman,
Kohlmeyer and Kruer, *The sharp constant in the Erdős maximum-term problem*,
[Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1).
The code here is a new formalization of that component. The mathematical
sharp-constant result and its broader proof remain attributed to those authors.

## Proved theorem

Let `K` be a compact subset of a pseudometric space. Let `u : ℕ → K` be an
infinite sequence and let

\[
F:K^{\{0,\ldots,n-1\}}\longrightarrow\mathbb R
\]

be continuous. Write `window u n k` for the length-`n` vector whose `i`th entry
is `u(k+i)`. If

\[
F(\operatorname{window}(u,n,k))\le C<A
\quad\text{for every } k\ge0,
\]

then there is a sequence `v : ℕ → K` with some positive integer period `L` such
that

\[
F(\operatorname{window}(v,n,k))<A
\quad\text{for every } k\ge0.
\]

The theorem holds for every natural window length, including zero. There is no
assumed bound on the resulting period, and the conclusion asserts a strict
energy bound because the original cap has a positive margin.

## Proof structure

Continuity on the compact finite product gives uniform continuity. Use the
positive energy margin `A−C` to choose a distance scale `δ>0` such that changing
every coordinate by less than `δ` changes the energy by less than `A−C`.

Compactness provides a finite collection of open `δ`-balls covering the
alphabet. Choose, for each alphabet element, one center whose ball contains
it. This quantization map takes values in a finite subtype of the original
alphabet, so the quantized sequence remains in `K`. Every quantized window
has energy strictly less than `A`.

Apply the finite-alphabet closing theorem in `Periodic.lean`. Two windows of
the same length repeat at different positions. Repeating the finite segment
between them produces a periodic word, and the equality of the boundary
windows shows that every window of that periodic word is a window of the
quantized infinite word. Decoding the centers therefore preserves the strict
energy bound.

All these steps, including construction of the finite approximation from
compactness, are formalized. The existence of a quantization map is not an
unproved premise of the compact theorem.

## Lean interfaces

The file is `lean/Erdos513/PeriodicApproximation.lean`, in namespace
`Erdos513.Periodic`.

| Declaration | Interface |
|---|---|
| `exists_periodic_of_quantization` | The finite-alphabet step for an explicit encoder and decoder; no topology is assumed. |
| `exists_periodic_of_compact_energy` | The theorem for a compact pseudometric type and a continuous energy on its finite product. |
| `exists_periodic_in_compact_set` | The theorem for a compact subset of an ambient pseudometric space. It states membership of every output value in the compact set and assumes continuity only after restricting all coordinates to that set. |
| `exists_periodic_of_uniform_window_approximation` | Transfers the compact-type theorem to a full energy admitting continuous finite-window approximations with a uniform error tending to zero. |
| `exists_periodic_in_compact_set_of_uniform_window_approximation` | The same full-energy transfer restricted to sequences lying in a given compact set. |

The last theorem accepts an ambient-valued sequence together with its
membership proof, so no separate reformulation of the application as a subtype
sequence is required. The restriction of the energy is represented by

```lean
Continuous (fun x : Fin n → K => F (fun i => (x i : α)))
```

The resulting sequence satisfies a positive period, membership in `K`, and the
strict bound for every forward window.

## Uniform-tail transfer is also formalized

Let `energy(v,k)` be a real-valued energy of an entire sequence at index `k`.
Suppose there are window lengths `length(m)`, continuous local energies `F_m`,
and errors `ε_m→0` such that

\[
\left|\operatorname{energy}(v,k)
 -F_m(\operatorname{window}(v,\operatorname{length}(m),k))\right|
 \le\varepsilon_m
\]

uniformly for **every** admissible sequence `v` and index `k`. If the original
word has full energy at most `C<A` everywhere, then a positive-period word has
full energy strictly below `A` everywhere. The compact-set version retains
membership in `K` and requires the approximation estimate only for words
whose values lie in `K`.

The proof chooses `m` with `ε_m<(A−C)/3`. The original local energies are at
most `C+ε_m`, and this is strictly below `A−ε_m`. Apply compact finite-window
closing with those two caps; the uniform error at the resulting periodic word
then gives full energy below `A`. Both sides of the transfer are explicit:
uniformity for just the original word would not suffice.

No growth assumption on the length function is needed: all relevant
approximation content is in the uniform error hypothesis. The formal
interfaces use natural-number-indexed words and forward windows, consistently
with `Periodic.lean`.

## Verification and remaining connection

The module compiles with the pinned Lean 4.34.0 / Mathlib environment. It
contains no `sorry`, `admit`, new axiom, or native evaluation shortcut. The
axiom report is in `notes/periodic_approximation_axioms.txt`, reproduced by
`lean/Erdos513/PeriodicApproximationAxioms.lean`.

This proves both the compact finite-window approximation step and its abstract
uniform-tail transfer. To apply it to the full analytic profile in Section 12,
one must still prove the required uniform truncation bound for the actual
profile, continuity of the chosen local energies, compactness of the actual
alphabet and the indexing connection to the profile's bilateral windows.
Those analytic connections are not hypotheses that have been silently
discharged by this module and are not claimed as completed here.
