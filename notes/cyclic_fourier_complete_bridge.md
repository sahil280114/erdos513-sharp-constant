# Complete cyclic Fourier bridge for Section 12

## Status

The equality between the **actual production weighted quadratic mean** and
the **actual infinite spectral Fourier energy** is now proved in Lean.
The endpoint is:

```lean
Erdos513.CyclicFourier.weightedQuadraticMean_eq_fourierEnergy
```

It is in `lean/Erdos513/CurvatureSpectralIdentity.lean` and has the following
signature, with `{N : ℕ} [NeZero N]`:

```lean
theorem weightedQuadraticMean_eq_fourierEnergy
    {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e)
    (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w + v k‖ ≤ SpectralTail.radius)
    (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (weight : ℝ) :
    PeriodicMeanComparison.weightedQuadraticMean w v y weight =
      SpectralCoercivity.fourierEnergy w y weight v
```

There is no assumed Fourier decomposition, moment formula, spectral matrix
identification, convergence of the raw series, derivative identification, or
quadratic coefficient formula in this endpoint. Those identities are proved
from the production definitions. The displayed radius and deviation bounds
are the existing hypotheses under which the actual product-variation series
are proved to converge.

The identity holds for every positive cyclic period, including period one,
zero frequencies, self-opposite frequencies, and windows whose repeated
shifts wrap around the period. The weight is arbitrary; positivity and the
certified interval for the actual active weight belong to the separate
coercivity argument.

This closes the Fourier-identification portion of Section 12. It does not by
itself assert the complete sharp maximum-term theorem, establish existence
of the theta critical parameters, or replace the separate localization and
periodic-closing arguments.

## Source and attribution

The source analytic formulas are those in Section 12 of the manuscript by
Howe, Huffman, Kohlmeyer, and Kruer, identifier `Hexagon2611.00583v1`.
The Lean formalization and the explicit production-to-spectral bridges were
prepared with AI assistance at the user's request in November 2026.
The source attribution remains with those authors. This note describes the
new formal verification work, not a claim of original authorship of the
underlying manuscript.

## Normalization and exact identities

Write `χ` for the actual standard additive character of `ZMod N`. The
normalized Fourier transform is

\[
\widehat v(\omega)=\frac1N\sum_k v(k)\chi(-k\omega),
\qquad
v(k)=\sum_\omega\widehat v(\omega)\chi(k\omega).
\]

The development starts from Mathlib's actual `ZMod.dft`, proves the
normalization, and proves inversion, shift multiplication, Parseval,
opposite-frequency bilinear pairing, and the real-component decomposition.
In particular,

\[
\operatorname{mean}(v(k)u(k+r))
=\sum_\omega\widehat v(-\omega)\widehat u(\omega)\chi(r\omega).
\]

The direct real symmetric form on complex Fourier components is

\[
\mathcal H(a,b,c;\alpha,\beta)
=a|\alpha|^2+2b\Re(\overline\alpha\beta)+c|\beta|^2.
\]

Its equality to two ordinary real quadratic forms, one on real parts and
one on imaginary parts, is proved. Thus the certified real matrix
inequalities apply to the actual complex Fourier coefficients.

### Actual first variation

Put `θ = 2π ω.val / N`, `X = Re χ(ω)`, and `a = arccos √y`. With `U,V`
denoting the actual convergent `RawSpectral.full` series,

\[
\widehat{L_a v}(\omega)
=e^{-i\theta/2}
\left(\cos(\theta/2)U-\sin(\theta/2)V\right)\widehat v(\omega).
\]

Here `L_a v` is the actual `CurvatureVariations.linearSeries` with the
production forward shifts `r` and backward shifts `-1-r`.
After averaging the energies at `a` and `-a`, the scalar energy is exactly

\[
E=|U|^2\frac{1+X}{2}+|V|^2\frac{1-X}{2}.
\]

An even-frequency pairing argument gives the real-component expression

\[
\sum_\omega E_\omega
\left(|\widehat{\Re v}(\omega)|^2+
      |\widehat{\Im v}(\omega)|^2\right).
\]

No division by a half-angle sine or cosine occurs, so endpoints are covered.

### Actual second variation

The finite multiplier identity is proved for every `n`:

\[
2K_n(X)
=\left|\sum_{r<n}(n-r)\chi(r\omega)\right|^2-T_n.
\]

The production `weightedQuadratic` is linked through the separately proved
square-minus-diagonal identity in `ProductQuadratic.lean`. Both the forward
and backward quadratic product means have the same `K_n` multiplier. Their
phase sum gives the cosine term. Summation then proves

\[
\operatorname{mean}(E_{2,a})
=2\sum_\omega\widehat v(-\omega)\widehat v(\omega)
             Z_{\mathrm{raw}}(w,X_\omega,y).
\]

The mean at the reflected angle is equal. Pairing with the actual base
profile gives the exact traceless real form with entries

\[
\Re Z,\quad-\Im Z,\quad-\Re Z,
\qquad Z=4\overline H Z_{\mathrm{raw}}.
\]

### Actual linear value and angular derivative squares

For a complex scalar `z`, the row action on complex Fourier components is

\[
R_z(\alpha,\beta)=\Re z\,\alpha-\Im z\,\beta.
\]

The first-variation value uses the rows

\[
u=2\overline H U,\qquad v=2\overline H V\,i.
\]

Its reflection-averaged square is exactly `SpectralFormulas.valueForm`.
The angular derivative uses

\[
u'=2(\overline{H'}U+\overline H U'),\qquad
v'=2(\overline{H'}V+\overline H V')i,
\]

and its reflection-averaged square is exactly
`SpectralFormulas.derivativeForm`. In these identities, the derivative is
the actual `deriv` of `CurvatureMeanTest.linearValue`; differentiation of
the base profile is included. The derivative identities are obtained by
differentiating the verified finite Fourier coefficient identity, using
the proved differentiability of the production variation and the actual
`RawSpectral.Hp, Up, Vp` series.

Conjugation of the production variation supplies the same-frequency
real-linear calculation. This avoids a case split on the representative
angle of the opposite residue and includes self-opposite modes directly.

## Final assembly

For arbitrary `K,c,p,q`, the theorem
`reflected_quadraticMean_eq_spectral` proves

\[
\frac{Q(a)+Q(-a)}2
=\sum_\omega\mathcal H\!left(
  \operatorname{spectralForm}(X_\omega,Kp,cq),
  \widehat{\Re v}(\omega),\widehat{\Im v}(\omega)\right),
\]

where `Q` is the actual `PeriodicMeanComparison.quadraticMean` and the
central retention coefficient is exactly `24/25`.

`quadraticMean_zero_eq_spectral` specializes this to `y=1`, where
`a=0`. The final theorem uses the precise source constants:

| Angle | K | c | p | q |
|---|---:|---:|---:|---:|
| Zero | 14/5 | 31/1000 | 5/8 | 1/4 |
| Interior and reflected | 1/5 | 17/500 | 7/10 | 3/4 |

It identifies the weighted production test with the same
`SpectralCoercivity.fourierEnergy` already used by the certified
`4/3` lower bound. The separate mean-test upper bound can therefore be
applied to the same mathematical quantity.

## Files and verification

All theorem namespaces in the following eight modules are
`Erdos513.CyclicFourier`.

| Module | Explicit theorems | Principal role |
|---|---:|---|
| `CyclicFourier.lean` | 25 | Actual normalized DFT, Parseval, shifts, bilinear pairing |
| `CyclicFourierQuadratic.lean` | 10 | Real-component and Hermitian quadratic algebra |
| `CyclicFourierSpectral.lean` | 10 | Characters, Chebyshev terms, exact half-angle symbols |
| `CurvatureFourier.lean` | 16 | Actual infinite first variation and its energy |
| `CyclicQuadraticSymbols.lean` | 4 | Exact `K_n` weighted-character identity |
| `CurvatureQuadraticFourier.lean` | 27 | Actual infinite second variation and real pairing |
| `CurvatureLinearFourier.lean` | 22 | Actual value and derivative row forms |
| `CurvatureSpectralIdentity.lean` | 12 | Complete weighted quadratic-mean identity |
| **Total** | **126** | |

The full dependency build was run with:

```text
python run_lake.py build Erdos513.CurvatureSpectralIdentity
```

It completed successfully. Existing harmless linter warnings remain.
The complete declaration audit is generated in
`lean/Erdos513/CurvatureSpectralAxioms.lean`; its output is
`notes/cyclic_fourier_complete_axioms.txt`.
The audit completed with Lean exit code zero. Across all 126 theorem
dependencies, the only axioms reported are `propext`, `Classical.choice`,
and `Quot.sound`.

There are no `sorry`, `admit`, custom axiom declarations, or `native_decide`
proofs in these eight modules. The audit checks the transitive axiom
dependencies of every one of their 126 explicit theorems.
