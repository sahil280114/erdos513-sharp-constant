# Active-angle identities and the spectral lower bound

These modules formalize parts of Section 12 of Will Howe, Grant Huffman,
Jensen Kohlmeyer and Liam Kruer, *The sharp constant in the Erdős maximum-term
problem*, [Hexagon 2611.00583v1](https://hexagonmath.org/2611.00583v1).
The new formalization was prepared with AI assistance. The original theorem
and argument retain the authors' credit.

## Actual curvature coordinates

`ActiveGradients.lean` differentiates the actual infinite profile in the radial
and phase parameters. The rational circle parameter has derivative

\[
e'(t)=\left(\frac{4t}{(1+t^2)^2},\frac{2(1-t^2)}{(1+t^2)^2}\right).
\]

Its two real parameter directions have determinant
`det(e(t), q e'(t)) = -2q/(1+t²)`, which is nonzero for `q≠0`.
For the complex gradient `z_i=2 conjugate(H_i) U_i`, the genuine partial
derivatives are `Re(z_i e(t))` and `Re(z_i q e'(t))`. The determinant equation
in `Target.criticalEquations` consequently makes `z_0,z_1` collinear.

The independently certified signs of their real parts make the paper's
weight well-defined. `activeWeight_cancels_complexGradient` then proves
`λ z_0 + (1−λ) z_1 = 0` as a complex equality. Both real directions are
included. The general theorem retains its critical-equation hypothesis;
`ThetaRoot.lean` now proves existence of the canonical solution separately.

## Active angles and actual averages

`ActiveAngles.lean` proves, for every real angle,
`normSq(baseProfile(q e(t),x)) = R(q,t,cos(x)²)`.
It identifies the base derivative at zero and at `a=arccos(sqrt(y))`, proves
the base profile is even, and transfers the first critical equation to
stationarity of the actual squared profile at the interior angle. Equal
critical values give equality of the two active profile norms.

`MeanCancellation.lean` uses the actual cyclic Fourier coefficient at frequency
zero to show that the spatial mean of the first variation is exactly the
constant-curvature variation under the mean deviation. It then proves

\[
\lambda\langle\ell(0)\rangle+
\frac{1-\lambda}{2}\bigl(\langle\ell(a)\rangle+
\langle\ell(-a)\rangle\bigr)=0.
\]

The reflected mean is proved equal to the positive-angle mean. No pointwise
evenness of a perturbed profile is assumed.

## Actual angular windows

`AngularWindows.lean` proves the zero and interior angle windows are contained
in the certificate ranges for `y=cos²(x)`. Its direct trigonometric proof gives
`|cos²(x)−cos²(a)|≤|x−a|`. The second derivative of the actual even base squared
profile is identified with the raw `H,Hp,Hpp` expression at every angle in the
central half-period, including negative angles.

The companion certificate modules prove the actual base curvature margins
above `−6` and `−14`. `CurvatureTestCap.lean` proves the perturbation and Taylor
lemmas; the final window-cap wrappers are tracked in `mean_test.md`.

## Actual Fourier coercivity

`SpectralCoercivity.lean` turns the kernel-checked actual infinite matrix bound
into the normalized Fourier sum inequality

\[
\mathcal Q(v)\ge\frac43\langle|v_k|^2\rangle.
\]

`fourierEnergy` uses the actual Fourier coefficients of the real and imaginary
parts of the finite periodic deviation. The matrices use the actual infinite
`RawSpectral` series and the actual certified weight. The proof splits each
complex Fourier coordinate into real and imaginary parts and applies Parseval.
It includes period one, self-opposite frequencies and repeated shifts.

## Exact remaining boundary

The complete production Fourier identities and pointwise caps have now been
assembled in `PeriodicComparison.lean`; see `periodic_comparison.md`. The actual
periodic bound and its transfer to localized bilateral profiles are proved.
`ThetaRoot.lean` now supplies the unique exact critical triple, its norm enclosure
and the actual attaining family member. The angular certificates are complete.
The localization and reduction from arbitrary entire functions remain substantive
obligations. No theorem proving the full sharp target has been declared.
