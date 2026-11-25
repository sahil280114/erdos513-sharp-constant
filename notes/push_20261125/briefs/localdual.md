# Stream `localdual` — three-knot duality for `LocalKnots`, with attenuation
Prefix: `LocalKnotsDuality`. Notes: `notes/push_20261125/localdual.md`. Budget: ~1.5 h.
Two other streams program against the signature below from minute one, so
deliver exactly it (or tell the coordinator at once if it must change).

Port `ThreeKnotTransport.lean`, `ThreeKnotDuality.lean`, `ThreeKnotAnchors.lean`
(stated for `Knots f` and an index `k`) to `LocalKnots f` (`LocalKnots.lean`):
radii `K.radius 0,1,2`, frequencies relative to `K.index 1`, middle gap `K.gap 1`.

    namespace Erdos513.LocalKnotsDuality
    def knotCoefficients {f : ℂ → ℂ} (K : LocalKnots f) (j : ℤ) (l : Fin 3) : ℂ :=
      ThreeKnotProfiles.coefficient f (K.radius l) (K.index 1) j
    -- actual_transport: knotCoefficients K j l = knotCoefficients K j (pivot (K.gap 1) j) *
    --   factors (K.radius 0/K.radius 1) (K.radius 1/K.radius 2) (K.gap 1) j l
    -- norm_pivot_of_known: the four tied coefficients (j = -(gap 0), 0, gap 1, gap 1+gap 2)
    --   have norm 1 at their pivots, and equal `ThreeKnotProfiles.phase f (K.index i)`.

    variable {ι : Type*} [Fintype ι] {M D : ℕ} [NeZero D]
    def frequencies (r : ι → ℤ) (v : ι × Fin M) : ℤ := r v.1+(D:ℤ)*(v.2.val:ℤ)

    theorem attenuated_margin_nonpos {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f)
        (r : ι → ℤ) (F : MagnitudeNorm ι) (hcyclic : CyclicCap (D:=D) F r)
        (g : ι × Fin M → Fin 3 → ℝ) (pivot : ι × Fin M → Fin 3)
        (known : ι × Fin M → Bool) (phase amplitude : ι × Fin M → ℂ)
        (raw : Fin 3 → ι × Fin M → ℂ) (atten : ι → Fin 3 → ℝ)
        (hatten0 : ∀ i l, 0≤atten i l) (hatten1 : ∀ i l, atten i l≤1)
        (hpivot : ∀ v, g v (pivot v)=1) (hphase : ∀ v, ‖phase v‖=1)
        (hknown : ∀ v, known v=true → amplitude v=phase v)
        (hmodel : ∀ v l, amplitude v*(g v l:ℂ)=
          (atten v.1 l:ℂ)*knotCoefficients K (frequencies (D:=D) r v) l)
        {C : ℝ} (hcap : K.Capped C) :
        SurrogateTransport.numerator g known raw-
          C*∑ l, SurrogateCoefficientMean.value F
            (WithLp.toLp 2 (SurrogateTransport.testRows g pivot known phase raw l))≤0

Meaning: `g` are the MODEL transport factors (artificial exponents), `atten`
the per-component, per-knot attenuation factors in `[0,1]` of Sections 9.2/10,
`amplitude v` the virtual pivot coefficient. Proof: `transported_margin_nonpos`
with `means l = value F (rows l)`; for each knot `l` rewrite with `hmodel`,
absorb `atten v.1 l` into the test row, apply
`SurrogateFourierDuality.re_pairing_le` to the scaled row, then use that
`value F` does not increase when each component is multiplied by a real factor
in `[0,1]` (coordinatewise monotonicity of `MagnitudeNorm`; find or prove it
from the fields of `MagnitudeNorm`, pointwise in θ, then integrate).
Also deliver the unattenuated corollary (`atten = 1`, `g = radial factors`)
mirroring `ThreeKnotDuality.actual_margin_nonpos`.
