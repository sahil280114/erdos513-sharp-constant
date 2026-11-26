# Stream `dropprune` — energy and known-test prunes of Section 10

Prefix `DropPrune`. All modules live in `lean/Erdos513/DropPrune*.lean`,
namespace `Erdos513.DropPrune`. Paper: tex 570-575.

Status legend: PLANNED (statement fixed, not yet compiled), BUILT (exit=0 on
the VM), STABLE (BUILT and frozen; will not be edited again).

## Setting used by every statement

    variable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f)
      (hd : K.gap 0=K.gap 1) (hE : K.gap 2<K.gap 1)
      (hcap : K.Capped (85459/50000))
    open SurrogateDModels DropParameters   -- height, ceiling, Model, model, a, b, t, xi, point

## Planned deliverable statements (written before proving; see below for status)

    -- quadratic weight of the model norm (0, 1/5, 1/4)
    def eta : Model → ℚ | .order2 => 0 | .orders3to5 => 1/5 | .order6up => 1/4

    def knownN (X Y : ℝ) : ℝ := 2+X^2+Y^2
    def knownM (X Y : ℝ) : ℝ := (2+X)^2+Y^2
    def knownV (X c : ℝ) : ℝ := 2*(1+2*X^2+2*X*c)
    def knownBound (η X Y c : ℝ) : ℝ :=
      Real.sqrt (knownN X Y)-
        knownV X c/(2*Real.sqrt (knownN X Y)*(Real.sqrt (knownM X Y)+Real.sqrt (knownN X Y))^2)-
        η*(2+X^2)*Y^2/(knownM X Y*Real.sqrt (knownM X Y))

    -- 1. energy
    theorem energy : (a K)^(2*height (model K))+(b K)^(2*ceiling (model K))≤(85459/50000)^2-2

    -- 2. known test
    theorem known_test {X Y : ℝ} (hX0 : 0≤X) (hX : X≤(a K)^height (model K))
        (hY0 : 0≤Y) (hY : Y≤(b K)^ceiling (model K)) :
        knownN X Y≤(85459/50000)*knownBound (eta (model K)) X Y (Real.cos (Real.pi*t K))

    -- 3. rational box tests (kernel-checkable) and soundness
    def InBox (lo hi : Fin 3 → ℚ) (p : Fin 3 → ℝ) : Prop := ∀ i, (lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)
    def energyPrune (m : Model) (lo hi : Fin 3 → ℚ) : Bool
    def knownPrune (m : Model) (lo hi : Fin 3 → ℚ) : Bool
    theorem energyPrune_sound (lo hi : Fin 3 → ℚ) (h : energyPrune (model K) lo hi=true) :
        ¬InBox lo hi (point K)
    theorem knownPrune_sound (lo hi : Fin 3 → ℚ) (h : knownPrune (model K) lo hi=true) :
        ¬InBox lo hi (point K)

`lo`/`hi` are the lower/upper corners `![a_lo,b_lo,t_lo]`, `![a_hi,b_hi,t_hi]`.

## Files and status

All in `lean/Erdos513/`, namespace `Erdos513.DropPrune`. `[remote] exit=0` on the VM for each BUILT file.

| File | Status | Contents |
|---|---|---|
| `DropPruneBasic.lean` | BUILT, STABLE | `eta`, `order_data`, `two_le_order`, `model_cases`, `three_le_order`, `six_le_order`, `ratio_le`, `a_pos`, `a_lt_one`, `b_pos`, `b_lt_one`, `a_pow_height`, `b_pow_ceiling_le`, `norm_phase_index`, `star_phase_mul`, `norm_xi`, `xi_re_mem`, `cos_t`, `t_nonneg`, `t_le_one`, `point_mem` |
| `DropPruneCyclic.lean` | BUILT, STABLE | `sampleNorm_cap`, `cyclicCap`, `residues`, `cyclicCap_residues` |
| `DropPruneMiddle.lean` | BUILT, STABLE | `middle_left`, `middle_right`, `testVector`, `pairing_value`, `pairing_le`, `value_le_norm`, `norm_testVector_sq` |
| `DropPruneEnergy.lean` | BUILT, STABLE | `middle_energy`, `energy` (deliverable 1) |
| `DropPruneScalar.lean` | BUILT, STABLE | `knownN`, `knownM`, `knownV`, `knownBound`, `sampleNorm_complex_le`, `sqrt_tangent_le`, `correction_le`, `pointwise_le`, `domC0/1/2`, `dominating_eq`, `dominating_mean` |
| `DropPruneMean.lean` | BUILT, STABLE | `polynomial_three`, `sq_polynomial_three`, `average_normSq_three`, `average_normSq_sq_three`, `norm_cross`, `value_testVector_le` |
| `DropPruneKnown.lean` | BUILT, STABLE | `known_test_xi`, `known_test`, `known_test_explicit` (deliverable 2) |
| `DropPruneRoots.lean` | BUILT, STABLE | `sqrtUpQ`, `sqrt_le_sqrtUpQ`, `cosPiLower`, `cosPiValid`, `cosPiLower_le` |
| `DropPruneTests.lean` | BUILT | `InBox`, `energyPrune`, `knownBoundQ`, `knownPrune`, `prune`, soundness (deliverable 3) |

### Proved signatures (copied from the sources)

`DropPruneBasic.lean` (useful to `dropsem` too):

    theorem order_data (K : LocalKnots f) (hE : K.gap 2<K.gap 1) :
        ∃ g e : ℕ, 0<g ∧ 0<e ∧ e<order K ∧ K.gap 1=g*order K ∧ K.gap 2=g*e
    theorem two_le_order (K : LocalKnots f) (hE : K.gap 2<K.gap 1) : 2≤order K
    theorem model_cases (K : LocalKnots f) (hE : K.gap 2<K.gap 1) :
        (model K=.order2 ∧ order K=2) ∨ (model K=.orders3to5 ∧ 3≤order K ∧ order K≤5) ∨
          (model K=.order6up ∧ 6≤order K)
    theorem ratio_le (K : LocalKnots f) (hE : K.gap 2<K.gap 1) :
        K.gap 2*height (model K)≤K.gap 1*ceiling (model K)
    theorem a_pow_height (K : LocalKnots f) :
        (a K)^height (model K)=(K.radius 0/K.radius 1)^K.gap 1
    theorem b_pow_ceiling_le (K : LocalKnots f) (hE : K.gap 2<K.gap 1) :
        (b K)^ceiling (model K)≤(K.radius 1/K.radius 2)^K.gap 2
    theorem norm_xi (K : LocalKnots f) : ‖xi K‖=1
    theorem cos_t (K : LocalKnots f) : Real.cos (Real.pi*t K)=(xi K).re
    theorem point_mem (K : LocalKnots f) : ∀ i, point K i∈Set.Icc (0:ℝ) 1

`DropPruneCyclic.lean` (the cyclic caps of the three Table D model norms; `dropsem` can use
`cyclicCap` with its own residues, only the difference `r 1-r 0 ≡ gap 2 (mod gap 1)` matters):

    theorem sampleNorm_cap (m : Model) {D : ℕ} [NeZero D] (r0 r1 : ZMod D) (hne : r0≠r1)
        (h3 : m=.orders3to5 → 3≤addOrderOf (r1-r0)) (h6 : m=.order6up → 6≤addOrderOf (r1-r0))
        (z : Fin 2 → ℂ) :
        (∑ j : ZMod D,(D:ℝ)⁻¹*‖z 0*ZMod.stdAddChar (r0*j)+z 1*ZMod.stdAddChar (r1*j)‖)≤
          (sampleNorm m).complex z
    theorem cyclicCap (K : LocalKnots f) (hE : K.gap 2<K.gap 1) [NeZero (K.gap 1)]
        (r : Fin 2 → ℤ) (hr : ((r 1-r 0:ℤ):ZMod (K.gap 1))=(K.gap 2:ZMod (K.gap 1))) :
        CyclicCap (D:=K.gap 1) (sampleNorm (model K)) r
    def residues (K : LocalKnots f) : Fin 2 → ℤ := ![-(K.gap 1:ℤ),(K.gap 1:ℤ)+(K.gap 2:ℤ)]
    theorem cyclicCap_residues (K : LocalKnots f) (hE : K.gap 2<K.gap 1) [NeZero (K.gap 1)] :
        CyclicCap (D:=K.gap 1) (sampleNorm (model K)) (residues K)

`DropPruneMiddle.lean`:

    theorem middle_left (K : LocalKnots f) :
        knotCoefficients K (-(K.gap 0:ℤ)) 1=
          (((K.radius 0/K.radius 1)^K.gap 0:ℝ):ℂ)*phase f (K.index 0)
    theorem middle_right (K : LocalKnots f) :
        knotCoefficients K ((K.gap 1:ℤ)+(K.gap 2:ℤ)) 1=
          (((K.radius 1/K.radius 2)^K.gap 2:ℝ):ℂ)*phase f (K.index 3)
    def testVector (K : LocalKnots f) (X Y : ℝ) : Coefficients (Fin 2) 3   -- Xφ₀+φ₁z+φ₂z², Yφ₃
    theorem pairing_le (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
        [NeZero (K.gap 1)] (F : MagnitudeNorm (Fin 2))
        (hcyclic : CyclicCap (D:=K.gap 1) F (residues K)) {C : ℝ} (hcap : K.Capped C)
        (X Y : ℝ) :
        X*(K.radius 0/K.radius 1)^K.gap 1+2+Y*(K.radius 1/K.radius 2)^K.gap 2≤
          C*value F (testVector K X Y)

`DropPruneEnergy.lean` — DELIVERABLE 1, proved:

    theorem middle_energy (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
        (hE : K.gap 2<K.gap 1) {C : ℝ} (hC : 0≤C) (hcap : K.Capped C) :
        ((K.radius 0/K.radius 1)^K.gap 1)^2+2+((K.radius 1/K.radius 2)^K.gap 2)^2≤C^2
    theorem energy (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
        (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) :
        (a K)^(2*height (model K))+(b K)^(2*ceiling (model K))≤(85459/50000)^2-2

`DropPruneScalar.lean` (BUILT, STABLE) — definitions and scalar inequalities:

    def knownN (X Y : ℝ) : ℝ := 2+X^2+Y^2
    def knownM (X Y : ℝ) : ℝ := (2+X)^2+Y^2
    def knownV (X c : ℝ) : ℝ := 2*(1+2*X^2+2*X*c)
    def knownBound (η X Y c : ℝ) : ℝ :=
      Real.sqrt (knownN X Y)-
        knownV X c/(2*Real.sqrt (knownN X Y)*(Real.sqrt (knownM X Y)+Real.sqrt (knownN X Y))^2)-
        η*(2+X^2)*Y^2/(knownM X Y*Real.sqrt (knownM X Y))
    theorem sampleNorm_complex_le (m : Model) (z : Fin 2 → ℂ) :
        (sampleNorm m).complex z≤Real.sqrt (‖z 0‖^2+‖z 1‖^2)-
          (eta m:ℝ)*(‖z 0‖^2*‖z 1‖^2)/(Real.sqrt (‖z 0‖^2+‖z 1‖^2))^3
    theorem sqrt_tangent_le {S N M : ℝ} (hS : 0≤S) (hN : 0<N) (hSM : S≤M) :
        Real.sqrt S≤Real.sqrt N+(S-N)/(2*Real.sqrt N)-
          (S-N)^2/(2*Real.sqrt N*(Real.sqrt M+Real.sqrt N)^2)
    theorem pointwise_le (m : Model) {X Y : ℝ} (z : Fin 2 → ℂ) (hz0 : ‖z 0‖≤2+X) (hz1 : ‖z 1‖=Y) : ...

`DropPruneMean.lean` (BUILT, STABLE):

    theorem average_normSq_three (u : Fin 3 → ℂ) :
        average (fun θ => ‖PlateauFourier.polynomial u θ‖^2)=‖u 0‖^2+‖u 1‖^2+‖u 2‖^2
    theorem average_normSq_sq_three (u : Fin 3 → ℂ) :
        average (fun θ => (‖PlateauFourier.polynomial u θ‖^2)^2)=
          ‖u 0^2‖^2+‖2*u 0*u 1‖^2+‖2*u 0*u 2+u 1^2‖^2+‖2*u 1*u 2‖^2+‖u 2^2‖^2
    theorem value_testVector_le (K : LocalKnots f) (m : Model) {X Y : ℝ} (hX : 0≤X) (hY : 0≤Y) :
        value (sampleNorm m) (testVector K X Y)≤knownBound (eta m) X Y (xi K).re

`DropPruneKnown.lean` (BUILT, STABLE) — DELIVERABLE 2, proved:

    theorem known_test_xi (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
        (hE : K.gap 2<K.gap 1) {C : ℝ} (hC : 0≤C) (hcap : K.Capped C) {X Y : ℝ}
        (hX0 : 0≤X) (hX : X≤(a K)^height (model K)) (hY0 : 0≤Y)
        (hY : Y≤(b K)^ceiling (model K)) :
        knownN X Y≤C*knownBound (eta (model K)) X Y (xi K).re
    theorem known_test (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
        (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) {X Y : ℝ}
        (hX0 : 0≤X) (hX : X≤(a K)^height (model K)) (hY0 : 0≤Y)
        (hY : Y≤(b K)^ceiling (model K)) :
        knownN X Y≤(85459/50000)*knownBound (eta (model K)) X Y (Real.cos (Real.pi*t K))
    theorem known_test_explicit ... :   -- same hypotheses, all abbreviations unfolded
        2+X^2+Y^2≤(85459/50000)*(Real.sqrt (2+X^2+Y^2)-
          2*(1+2*X^2+2*X*Real.cos (Real.pi*t K))/
            (2*Real.sqrt (2+X^2+Y^2)*(Real.sqrt ((2+X)^2+Y^2)+Real.sqrt (2+X^2+Y^2))^2)-
          (eta (model K):ℝ)*(2+X^2)*Y^2/(((2+X)^2+Y^2)*Real.sqrt ((2+X)^2+Y^2)))

Build lines: `DropPruneBasic` exit=0 (20261125-204904), `DropPruneCyclic` exit=0 (204926),
`DropPruneMiddle` exit=0 (205003), `DropPruneEnergy` exit=0 (205035), `DropPruneScalar`
exit=0 (205534), `DropPruneMean` exit=0 (205616), `DropPruneKnown` exit=0 (205639).

`DropPruneRoots.lean` (BUILT, STABLE) — directed rational ingredients:

    def sqrtScale : ℕ := 2^40
    def sqrtUpQ (q : ℚ) : ℚ := (sqrtUp (q.num.toNat*sqrtScale^2/q.den+1):ℚ)/(sqrtScale:ℚ)
    theorem sqrt_le_sqrtUpQ {q : ℚ} (hq : 0≤q) : Real.sqrt (q:ℝ)≤(sqrtUpQ q:ℝ)
    def cosPiLower (t : ℚ) : ℚ := (phasePoint 40 24 t).1-phaseError 40 24 t
    def cosPiValid (t : ℚ) : Bool :=
      decide (2*|(piApprox*t).num|≤((24+1:ℕ):ℤ)*(piApprox*t).den)
    theorem cosPiLower_le (t : ℚ) (h : cosPiValid t=true) :
        (cosPiLower t:ℝ)≤Real.cos (Real.pi*(t:ℝ))

`DropPruneTests.lean` (BUILT) — DELIVERABLE 3, proved:

    def InBox (lo hi : Fin 3 → ℚ) (p : Fin 3 → ℝ) : Prop := ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)
    def energyPrune (m : Model) (lo _hi : Fin 3 → ℚ) : Bool :=
      decide (0≤lo 0 ∧ 0≤lo 1 ∧ (85459/50000:ℚ)^2-2<lo 0^(2*height m)+lo 1^(2*ceiling m))
    def knownBoundQ (η X Y V : ℚ) : ℚ :=
      sqrtUpQ (2+X^2+Y^2)-
        V/(2*sqrtUpQ (2+X^2+Y^2)*(sqrtUpQ ((2+X)^2+Y^2)+sqrtUpQ (2+X^2+Y^2))^2)-
        η*(2+X^2)*Y^2/(((2+X)^2+Y^2)*sqrtUpQ ((2+X)^2+Y^2))
    def knownPrune (m : Model) (lo hi : Fin 3 → ℚ) : Bool :=
      let X := lo 0^height m
      let Y := lo 1^ceiling m
      let V := max 0 (2*(1+2*X^2+2*X*cosPiLower (hi 2)))
      decide (0≤lo 0 ∧ 0≤lo 1 ∧ hi 2≤1 ∧ cosPiValid (hi 2)=true ∧
        (85459/50000)*knownBoundQ (eta m) X Y V<2+X^2+Y^2)
    def prune (m : Model) (lo hi : Fin 3 → ℚ) : Bool := energyPrune m lo hi || knownPrune m lo hi

    theorem energyPrune_sound (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
        (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (lo hi : Fin 3 → ℚ)
        (h : energyPrune (model K) lo hi=true) : ¬InBox lo hi (point K)
    theorem knownPrune_sound (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
        (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (lo hi : Fin 3 → ℚ)
        (h : knownPrune (model K) lo hi=true) : ¬InBox lo hi (point K)
    theorem prune_sound ... (h : prune (model K) lo hi=true) : ¬InBox lo hi (point K)
    theorem prune_excludes (m : Model) (lo hi : Fin 3 → ℚ) (h : prune m lo hi=true)
        {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
        (hE : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (hm : model K=m) :
        ¬InBox lo hi (point K)
    -- also energyPrune_excludes, knownPrune_excludes with the same shape

`lo`/`hi` are the corners `![a_lo,b_lo,t_lo]`, `![a_hi,b_hi,t_hi]`. Only `lo 0`, `lo 1`, `hi 2`
are read by the tests (as in the paper and the audit). Differences from the audit script
`check_d_prune`, all on the safe side and all proved: roots are rounded up at scale 2^-40
(audit: 2^-56); `V` is replaced by `max 0 V` instead of asserting `V≥0`; the lower cosine
is the Taylor enclosure of `exp(iπt)` already in the repository (error about 1e-11) and
needs no monotonicity case split at `t` near 1.

Build lines: `DropPruneBasic` exit=0 (20261125-204904), `DropPruneCyclic` exit=0 (204926),
`DropPruneMiddle` exit=0 (205003), `DropPruneEnergy` exit=0 (205035), `DropPruneScalar`
exit=0 (205534), `DropPruneMean` exit=0 (205616), `DropPruneKnown` exit=0 (205639),
`DropPruneRoots` exit=0 (210029), `DropPruneTests` exit=0 (210133).

## In progress / remaining (as of 21:03 CET)

- Deliverables 1, 2, 3 are DONE and built (no sorry / axiom / native_decide).
- In progress: (a) Python mirror of the two Boolean tests run on all 559 prune boxes of
  Table D, to confirm that the Lean tests accept every one; (b) a generated Lean file with
  those boxes checked by `decide +kernel` (kernel time to be reported); (c) axiom audit file.
