# Validated Newton theorem

`Erdos513.ValidatedRoot` contains a proved Banach-contraction root theorem for
an actual function `F`, its actual Fréchet derivative `DF`, and a continuous
linear preconditioner `J`.

On the closed ball `B(c,r)`, the hypotheses are

\[
r\ge0,\quad \|J F(c)\|\le\eta,\quad
\|I-J\,DF(x)\|\le k<1,\quad \eta+kr\le r.
\]

The derivative is represented by genuine `HasFDerivAt F (DF x) x` facts at
every point of the ball. The conclusion is existence of a unique `x` in that
ball satisfying `F x=0`.

The proof defines the actual iteration `T(x)=x−J F(x)`, computes its derivative,
and uses the mean-value theorem on the convex ball to obtain the contraction
estimate. The residual and radius inequality prove that `T` maps the ball
into itself. Mathlib's Banach fixed-point theorem then supplies a fixed point.
Injectivity of `J` turns that fixed point into an actual root. Root uniqueness
follows directly from the contraction inequality.

The Banach-space version `existsUnique_root_closedBall` assumes injectivity
of `J`; `existsUnique_root_closedBall_equiv` takes an invertible continuous
linear map. In finite dimension, `existsUnique_root_closedBall_finiteDimensional`
requires neither assumption: the same certified bound at the center forces
`J∘DF(c)` to be injective. Finite dimensionality makes it surjective, hence
forces `J` to be surjective and injective.

`root_distance_le_residual` proves the sharper enclosure

\[
\|x-c\|\le\eta/(1-k).
\]

`exists_root_with_enclosure` bundles this with existence and uniqueness.

The direct finite-coordinate endpoint is `existsUnique_root_fin_box`. On
`Fin n → ℝ`, the norm is the standard sup norm, so its box is exactly
`∀i, |x i−c i|≤r`. In particular, it applies directly to `Fin 3 → ℝ`.

## Matrix certificate interface

`ValidatedMatrix.lean` constructs `matrixCLM A` from an ordinary real matrix,
acting on column vectors. Its identity, composition, and subtraction formulas
are proved. Absolute row-sum bounds are then converted to bounds on the
actual induced sup operator norm.

The endpoint `ValidatedMatrix.existsUnique_root_fin_three` accepts:

- Actual `HasFDerivAt F (matrixCLM (A x)) x` facts on the coordinate box.
- Three bounds `|(J *ᵥ F c) i|≤η`.
- Nine bounds `|(I−J*A x) i j|≤k/3` throughout the box.
- `r≥0`, `k<1`, and `η+kr≤r`.

It proves a unique actual zero in that box. Neither preconditioner
invertibility nor a fixed point is assumed. The matrix module's nine named
theorems are audited separately in `notes/validated_matrix_axioms.txt`, with
hashes in `notes/validated_matrix_source_manifest.json`.

## Generic theorem audit

All 16 named theorems are audited in `notes/validated_root_axioms.txt`; the
source hash is recorded in `notes/validated_root_source_manifest.json`.
Only `propext`, `Classical.choice`, and `Quot.sound` occur. The source contains
no placeholder proof, additional axiom, or assumed fixed point.

This module was prepared with AI assistance for the theta parameter equations
in the Howe–Huffman–Kohlmeyer–Kruer sharp maximum-term proof. It does not assert
that any particular theta residual, Jacobian, or numerical enclosure has
satisfied its hypotheses. Connecting those actual analytic and numerical
certificates is a separate task.
