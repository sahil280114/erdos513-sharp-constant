# Section 3 certificate formalization

## Completed infinite-series endpoint

The module `Erdos513.Certificates.Section3Infinite` now additionally proves

`Erdos513.Certificates.Section3.full_theta_squared_bound`:

\[
\forall y\in[0,1],\qquad
\operatorname{Theta.squaredValue}(q,t,y)\le (U+10^{-20})^2.
\]

This is the actual **infinite** theta series, with summability proved in Lean.
The strict numerical corollary `full_theta_squared_lt` bounds it by
\(1.70917143^2\); `explicit_activeNorm_lt` gives the corresponding bound on the
project's `Theta.activeNorm` at the explicit parameters.

The analytic tail proof uses an elementary majorant instead of the
manuscript's cosine estimate. The recurrence gives
\(|S_n(y)|\le3^n\) for \(y\in[0,1]\), and the triangular exponents satisfy
\(T_{n+9}\ge45+10n\). Thus the tail's norm is at most

\[
\frac{3^9q^{45}}{1-3q^{10}},
\qquad
\frac{2\cdot3^9q^{45}}{1-3q^{10}}<10^{-20}.
\]

The last inequality is kernel checked. Lean proves convergence by comparison
with that geometric series, the exact prefix/tail decomposition, the norm
bound, and the final square-root scaling needed to combine it with the
finite certificate.

## Completed finite certificate and its theta bridge

The module `Erdos513.Certificates.Section3Theta` builds successfully with the
project's pinned Lean 4.34.0 and Mathlib revision. Its theorem

`Erdos513.Certificates.Section3.truncated_theta_bound`

proves the following statement for every real `y` with `0 ≤ y ≤ 1`:

\[
4y\left\lvert\sum_{n=0}^{8}
\bigl(qe(t)\bigr)^{n(n+1)/2}S_n(y)\right\rvert^2\le U^2,
\]

where

\[
q=\frac{200000000000000}{713637088446737},\qquad
t=\frac{4346017547}{10000000000},\qquad
U=\frac{17091714299}{10^{10}},
\]

and `e(t)` and `S_n` are the actual definitions `Theta.arc` and
`Theta.oddCosine` in the project. The theorem uses `Complex.normSq` for the
squared modulus. The intermediate theorem `R8_theta_identity` proves the
identity between this actual truncated theta expression and the explicit
integer-polynomial certificate. The statement has no assumed certificate,
assumed polynomial identity, or assumed numeric bound.

The mathematical construction and numerical choices are due to Will Howe,
Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Section 3 of *The sharp constant
in the Erdős maximum-term problem*,
[Hexagon 2611.00583v1](https://hexagonmath.org/pdf/2611.00583v1).
The present work is a new formalization and independent certificate
implementation, with AI assistance; it is not a claim of mathematical priority
for their construction.

## Proof chain

1. `Section3Data.lean` checks the printed polynomial data entirely within Lean:
   the finite odd-cosine coefficient recurrence; all nine Gaussian integer
   coefficient identities for `L`; all 18 coefficient identities for
   `4*y*L*conj(L)`; the common binomial denominator; and all **216** cleared
   integer Bernstein inequalities.
2. `DensePolynomial.lean` supplies a computable list representation of
   polynomials and proves evaluation soundness for addition, scaling,
   multiplication, powers, composition, finite sums, and zero padding.
3. `Bernstein.lean` proves the general real bound from nonnegative Bernstein
   basis functions and their sum being one, using Mathlib's established
   Bernstein-polynomial results.
4. `Section3.lean` checks **all 12** affine-to-Bernstein polynomial identities,
   derives each closed interval's bound, proves that the intervals cover the
   unit interval, and obtains `R8_le` for every real point in that interval.
5. `Section3Theta.lean` proves the bridge to the paper's expression: each of the
   nine finite `S_n` polynomials evaluates to `Theta.oddCosine`; Gaussian
   multiplication and powers commute with their complex interpretation; the
   real and imaginary coefficient polynomials equal their defining sums;
   `D * (q * arc t) = W`; and the complex polynomial scales by `D^36`.
   These facts yield `R8_theta_identity` and `truncated_theta_bound`.

The separate exact rational theorems `q_positive_small`, `tail_bound`, and
`final_upper_bound` prove

\[
0<q<3/10,\qquad
\frac{2q^{45}}{1-q^{10}}<10^{-20},\qquad
U+10^{-20}<1.70917143.
\]

`tail_bound` certifies the manuscript's sharper rational quantity. The complete
infinite-series argument uses the separate, sufficient majorant described
above and does not assume that the rational inequality alone bounds a series.

## Trust and reproducibility

All finite checks use `decide` or `decide +kernel`. The latter requests actual
Lean kernel reduction, needed to unfold the irreducible rational arithmetic
operations. It does not use native evaluation as a proof oracle. There are no
unfinished proof terms or added axioms in these modules.

The Python data generator is outside the trusted proof boundary: Lean checks
the generated data against the constructions and checks the inequalities.
The ordinary polynomial representation cannot be fully reduced by these
deciders because of noncomputable choices; the proved dense representation
provides a small, transparent alternative for finite identities.

`Certificates/AxiomAudit.lean` prints dependencies of the construction checks,
the finite inequalities, the polynomial bound, and the actual theta endpoint.
The results in `logs/certificate_axioms.log` contain only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`; some integer checks use only
`propext`.

From the package root:

```bash
python scripts/certificates/generate_section3.py
python lean/run_lake.py build Erdos513.Certificates.Section3Infinite
python lean/run_lake.py env lean \
  /absolute/path/to/lean/Erdos513/Certificates/AxiomAudit.lean
```

The rational polynomial-identity module took about 15 seconds to build; the
theta bridge took about 2.5 seconds and the infinite-series module about
2.2 seconds with dependencies already built. These
times describe this environment, not a required bound.

## Scope remaining outside these modules

This formalization establishes the full **finite degree-17 certificate** in
Section 3, its exact connection to the truncated theta sum, and the uniform
upper bound for the actual infinite theta series at the explicit rational
parameters. It does not yet establish the global theta minimax of Section
4, the later finite S/D/A/K certificates in Lean, the universal sharp bound for
arbitrary transcendental entire functions, or the final prize problem.
Those are separate project obligations and must not be presented as completed
by this module.
