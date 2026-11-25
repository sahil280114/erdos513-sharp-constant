# Section 12: actual infinite spectral matrix bound

## Completed theorem

The main theorem is
`Erdos513.Certificates.Spectral.actual_spectral_matrix_positive`, in
`lean/Erdos513/Certificates/SpectralInfinite.lean`.

Let

\[
w=q\,e(t),\qquad
q\in[.28010,.28040],\quad t\in[.43450,.43472],\quad
X\in[-1,1],\quad y\in[.633,.643],\quad
\lambda\in[7/25,3/10].
\]

Form the seven **actual convergent infinite complex sums**
`H, Hp, U, V, Up, Vp, Zraw` defined in `RawSpectral.lean`, at the zero angle
(`y=1`) and at the interior angle parameter `y`. Insert those sums into the
explicit real symmetric forms `zeroForm` and `interiorForm` from
`SpectralFormulas.lean`. For every nonzero real vector `(a,b)`, Lean proves

\[
\bigl[\lambda Q_0+(1-\lambda)Q_1\bigr](a,b)
  >\frac43(a^2+b^2).
\]

The named `excessForm` subtracts `(4/3)I`, so its value on every nonzero
vector is strictly positive. This is now a theorem about the actual infinite
sums. It does not retain an assumed bound on an unidentified tail variable.

## How the semantic gap was closed

The finite graph certificate was already proved. The following new layers
connect it to the mathematical expressions:

1. `SpectralFormulas.lean` defines the seven-value complex record, the
   symmetric forms, the value and derivative row matrices, and the retained
   quadratic form directly with complex and real arithmetic. These
   definitions do not mention the certificate graph.
2. `SpectralNodeEquations.lean` proves the usual real arithmetic meaning of
   all 2,050 individual graph instructions. Every statement is checked
   against the original balanced graph table by Lean's kernel.
3. `SpectralLandmarks.lean` identifies the graph curvature with `q*e(t)`,
   all 37 complex powers from degree 0 through degree 36, the angular
   sine/cosine polynomials, and the weighted frequency polynomials with
   their independently specified definitions.
4. `SpectralFiniteIdentity.lean` proves all 28 real/imaginary coordinate
   identities for the seven finite raw sums at the two angles. Its right
   sides are the exact `RawSpectral.finitePart` sums, with `n` from 0 to 8.
   These identities hold for arbitrary real graph inputs and need no
   interval hypotheses.
5. `SpectralFormulaIdentity.lean` proves that the six graph matrix entries
   are the corresponding entries of `excessForm`, at the two endpoint
   weights `7/25` and `3/10`.
6. `SpectralInfinite.lean` fills the graph's 28 error inputs with the actual
   real and imaginary parts of `RawSpectral.error = full - finitePart`.
   The proved Gaussian majorant bounds every coordinate by `10^-12`.
   Consequently the finite certificate applies to those actual errors.
7. The same file proves affinity in the weight and extends the two
   endpoint matrix inequalities to the entire closed weight interval.

The proof uses a local graph equation for each arithmetic operation instead
of expanding the entire shared graph at once. The complex powers and
polynomial landmarks keep repeated expressions compact. All equalities are
proved in Lean; the temporary Python generation of repetitive statements
is not an oracle or a mathematical assumption.

The semantic identities are stronger than a single numerical evaluation:
they cover arbitrary real inputs. The interval assumptions enter only when
applying the previously checked matrix positivity certificate and the
actual analytic tail estimates.

## What this still does not prove

This theorem establishes the matrix inequality in Section 12. It does not
by itself prove that this matrix is the Fourier representation of the
averaged perturbation energy for every periodic curvature sequence.
That Fourier identity, the remainder estimates, the active-angle and
weight conditions, and the reductions/localization for arbitrary entire
functions must still be connected to the final sharp theorem.

In particular, neither this module nor a successful project build proves
`Erdos513.Target.SharpMaximumTermTheorem`. The project must not be submitted
as a complete solution until the remaining hypotheses and reductions are
proved and the final theorem is actually present.

## Attribution and reproduction

The mathematical forms and argument are from Section 12 of Will Howe,
Grant Huffman, Jensen Kohlmeyer, and Liam Kruer's *The sharp constant in the
Erdős maximum-term problem*, Hexagon2611.00583v1. Original sources and
license are preserved in `references/original/`. The new Lean formalization
was prepared with AI assistance at the user's request. Reused Tomar
interval infrastructure remains credited in the existing attribution files.

From `lean/`:

```bash
python run_lake.py build Erdos513.Certificates.SpectralInfinite
python run_lake.py env lean Erdos513/Certificates/SpectralFormulaAxioms.lean
```

`logs/spectral_infinite_build.log` records the dependency build.
`logs/spectral_formula_axioms.log` records the selected theorem axiom audit.
`notes/spectral_formula_manifest.json` records the source hashes for this
bridge. The whole-project audit additionally checks every imported project
theorem, including the generated local equations.
