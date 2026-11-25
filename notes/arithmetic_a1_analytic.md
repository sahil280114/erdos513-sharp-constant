# Actual first localization theorem

The production endpoint is `Erdos513.ArithmeticLocalizationA1.norm_lt`.
For any bilateral curvature sequence bounded by some positive constant
strictly below one, if every actual infinite profile has norm at most 1.71,
then every curvature modulus is strictly less than 17/25.

The proof uses actual Fourier coefficients of the entire Laurent profiles,
finite Bessel energy, adjacent-product estimates, the reflected adjacent
profile, exact positive weighted row moments, an infinite geometric tail,
and the complete Table A1 rational cover. All these premises are discharged.
The phase parametrization by chi(t)^2 for 0 <= t <= 1 includes both endpoints;
conjugating the entire sequence supplies the lower half-plane.

The supporting analytic modules are FourierCoefficientSeries,
CurvatureProfileFourier, CurvaturePairProducts, CurvatureSymmetricSeries,
ArithmeticRowsAlgebra, ArithmeticA1Analytic, ArithmeticPhase, and
CurvatureConjugate. The certificate closure is described separately in
arithmetic_a1_certificate.md.

The Fourier series interchange is justified by summable coefficient norms.
The coefficient decay uses the actual adjacent energy bound
|w(j-1)|^2 + |w(j)|^2 <= C^2 - 2. The retained six terms are compared with
the exact moments of the original positive row weights; the omitted terms
are bounded by 2*rho*P^9/(1-P^3).

These are formalizations of the Section 11/Table A1 argument of Will Howe,
Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, *The sharp constant in the
Erdos maximum-term problem*, Hexagon2611.00583v1. The separate Fourier,
phase-coverage, and conjugation lemmas are implementation proof choices
prepared with AI assistance at the user's request. No claim of an independent
discovery of the original mathematical argument is made.

This is one localization stage, not the full sharp theorem. Later
localization stages, global gap classification, and assembly of the universal
upper bound remain unfinished.
