# Stream `dropsem` — Table D model inequality for actual configurations

Prefix `DropModel`. Owner files: `lean/Erdos513/DropModel*.lean`, this note.
Last update: 2026-11-25 21:10 CET. **Status: DONE. All files below are STABLE.**

## Deliverables (both proved, no extra hypotheses)

    -- lean/Erdos513/DropModelMargin.lean, namespace Erdos513.DropModelMargin
    theorem drop_margin_nonpos {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f)
        (h01 : K.gap 0=K.gap 1) (h21 : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) :
        ∀ raw : Fin 3 → SurrogateDModels.Index → ℂ,
          DropParameters.complexMargin (DropParameters.model K) raw (DropParameters.point K)≤0

    -- lean/Erdos513/DropModelParameters.lean, namespace Erdos513.DropModelParameters
    theorem point_mem {f : ℂ → ℂ} (K : LocalKnots f) (i : Fin 3) :
        DropParameters.point K i ∈ Set.Icc (0:ℝ) 1

Box-by-box corollaries (`DropModelExclusion.lean`, namespace `Erdos513.DropModelMargin`),
shaped like `DropPrune.prune_excludes`:

    theorem drop_margin_nonpos_of_model (hf : Differentiable ℂ f) (K : LocalKnots f)
        (h01 : K.gap 0=K.gap 1) (h21 : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000))
        {m : Model} (hm : model K=m) (raw : Fin 3 → Index → ℂ) :
        complexMargin m raw (point K)≤0
    theorem margin_excludes (m : Model) (S : Set (Fin 3 → ℝ))
        (hS : ∀ p ∈ S, ∃ raw : Fin 3 → Index → ℂ, 0<complexMargin m raw p)
        (hf : Differentiable ℂ f) (K : LocalKnots f) (h01 : K.gap 0=K.gap 1)
        (h21 : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (hm : model K=m) :
        point K∉S

`#print axioms` (in `DropModelAxioms.lean`) for `drop_margin_nonpos`, `point_mem`,
`cyclicCap`, `margin_twist`, `margin_conj`, `model_transport`, `margin_excludes`:
`[propext, Classical.choice, Quot.sound]` each. No `sorry`, axiom, `native_decide`.

## Build status (VM)

All eight modules in one invocation, after the last edit:

    scripts/remote/build Erdos513.DropModelParameters Erdos513.DropModelCyclic Erdos513.DropModelGauge \
      Erdos513.DropModelGaugeMargin Erdos513.DropModelTransport Erdos513.DropModelMargin \
      Erdos513.DropModelExclusion Erdos513.DropModelAxioms
    [remote] exit=0 log=/home/ubuntu/buildlogs/20261125-210329-28427.log lines=885
    [remote] exit=0 log=/home/ubuntu/buildlogs/20261125-210502-29596.log lines=884   (re-run, sources unchanged;
                                                     md5 of the eight files equal on Mac and VM)

Zero warnings in the `DropModel*` files. Each file compiles in about 2.5 s.
Not yet imported by `lean/Erdos513.lean` (coordinator-owned): add
`import Erdos513.DropModelExclusion` (and `Erdos513.DropModelAxioms` if wanted) there.

## Files (all STABLE; do not edit, add new files instead)

| File | Lines | Contents |
|---|---|---|
| `DropModelParameters.lean` | 172 | order/ceiling facts, unit cube, phase |
| `DropModelCyclic.lean` | 92 | residues, cyclic cap |
| `DropModelGauge.lean` | 182 | invariance of `value`, twisted/conjugated test rows |
| `DropModelGaugeMargin.lean` | 97 | margin-level gauge and conjugation reductions |
| `DropModelTransport.lean` | 274 | model factors = attenuation × actual factors; anchors |
| `DropModelMargin.lean` | 203 | final theorem |
| `DropModelExclusion.lean` | 37 | box-by-box corollaries |
| `DropModelAxioms.lean` | 30 | `#check` / `#print axioms` |

### Signatures

`DropModelParameters` (namespace `Erdos513.DropModelParameters`):

    instance gapNeZero (K : LocalKnots f) (l : Fin 3) : NeZero (K.gap l)      -- GLOBAL instance
    theorem coeff_ne_zero (K : LocalKnots f) (i : Fin 4) : Mt51a.coeff f (K.index i)≠0
    theorem norm_phase_index (K : LocalKnots f) (i : Fin 4) : ‖ThreeKnotProfiles.phase f (K.index i)‖=1
    theorem phase_index_ne_zero (K : LocalKnots f) (i : Fin 4) : ThreeKnotProfiles.phase f (K.index i)≠0
    theorem height_pos (m : Model) : 0<height m
    theorem ceiling_pos (m : Model) : 0<ceiling m
    theorem ceiling_le_height (m : Model) : ceiling m≤height m
    theorem two_le_order (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) : 2≤order K
    theorem ceiling_bound (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) :
        K.gap 2*height (model K)≤ceiling (model K)*K.gap 1
    theorem ratio01_pos / ratio01_lt_one / ratio12_pos / ratio12_lt_one   -- r₀/r₁, r₁/r₂ ∈ (0,1)
    theorem a_pos, b_pos, a_le_one, b_le_one, t_nonneg, t_le_one
    theorem point_mem (K : LocalKnots f) (i : Fin 3) : point K i ∈ Set.Icc (0:ℝ) 1
    theorem norm_xi (K : LocalKnots f) : ‖xi K‖=1
    theorem pi_mul_t (K : LocalKnots f) : Real.pi*t K=Real.arccos (xi K).re
    theorem phase_t_re (K) : (SurrogateMonomialRows.phase (t K)).re=(xi K).re
    theorem phase_t_im (K) : (SurrogateMonomialRows.phase (t K)).im=|(xi K).im|
    theorem phase_t_of_im_nonneg (K) (h : 0≤(xi K).im) : SurrogateMonomialRows.phase (t K)=xi K
    theorem phase_t_of_im_nonpos (K) (h : (xi K).im≤0) :
        SurrogateMonomialRows.phase (t K)=(starRingEnd ℂ) (xi K)

`DropModelCyclic` (namespace `Erdos513.DropModelCyclic`):

    def residues (K : LocalKnots f) (i : Fin 2) : ℤ :=
      if i=0 then -10*(K.gap 1:ℤ) else -10*(K.gap 1:ℤ)+(K.gap 2:ℤ)-(K.gap 1:ℤ)
    theorem addOrderOf_residue (K) :
        addOrderOf (((residues K 1:ℤ):ZMod (K.gap 1))-((residues K 0:ℤ):ZMod (K.gap 1)))=order K
    theorem cyclicCap (K : LocalKnots f) (h21 : K.gap 2<K.gap 1) :
        SurrogateFourierDuality.CyclicCap (D:=K.gap 1) (sampleNorm (model K)) (residues K)

`DropModelGauge` / `DropModelGaugeMargin` (namespace `Erdos513.DropModelGauge`; generic in
`ι`, `M`, `κ`, no knots involved — reusable for the Section 9 gauge as well):

    def twist (c : ι → ℂ) (θ₀ : ℝ) (p : Coefficients ι M) : Coefficients ι M :=
      WithLp.toLp 2 (fun v : ι × Fin M => c v.1*Fejer.character (v.2.val:ℤ) θ₀*p v)
    def conjugate (p : Coefficients ι M) : Coefficients ι M :=
      WithLp.toLp 2 (fun v : ι × Fin M => (starRingEnd ℂ) (p v))
    theorem value_twist (F : MagnitudeNorm ι) (c : ι → ℂ) (hc : ∀ i, ‖c i‖=1) (θ₀ : ℝ)
        (p : Coefficients ι M) : value F (twist c θ₀ p)=value F p
    theorem value_conjugate (F : MagnitudeNorm ι) (p : Coefficients ι M) :
        value F (conjugate p)=value F p
    theorem testRows_twist (g) (pivot) (known) (phase u : α → ℂ) (raw) (k) (a) :
        testRows g pivot known (fun a => u a*phase a)
          (fun j a => if known a then raw j a else u a*raw j a) k a=
            u a*testRows g pivot known phase raw k a
    theorem numerator_twist, testRows_conj, numerator_conj, toLp_testRows_twist, toLp_testRows_conj
    theorem margin_twist (F : MagnitudeNorm ι) (C : ℝ) (g : ι × Fin M → κ → ℝ)
        (pivot : ι × Fin M → κ) (known : ι × Fin M → Bool) (phase : ι × Fin M → ℂ)
        (c : ι → ℂ) (hc : ∀ i, ‖c i‖=1) (θ₀ : ℝ)
        (h : ∀ raw : κ → ι × Fin M → ℂ, numerator g known raw-
          C*∑ l, value F (WithLp.toLp 2 (testRows g pivot known
            (fun v => c v.1*Fejer.character (v.2.val:ℤ) θ₀*phase v) raw l))≤0)
        (raw : κ → ι × Fin M → ℂ) :
        numerator g known raw-
          C*∑ l, value F (WithLp.toLp 2 (testRows g pivot known phase raw l))≤0
    theorem margin_conj (F) (C) (g) (pivot) (known) (phase)
        (h : ∀ raw, numerator g known raw-
          C*∑ l, value F (WithLp.toLp 2 (testRows g pivot known phase raw l))≤0) (raw) :
        numerator g known raw-C*∑ l, value F (WithLp.toLp 2 (testRows g pivot known
          (fun v => (starRingEnd ℂ) (phase v)) raw l))≤0

`DropModelTransport` (namespace `Erdos513.DropModelTransport`):

    theorem exponents_factors (h : ℕ) (j : ℤ) (a b : ℝ) (k : Fin 3) :
        a^(exponents h j k).1*b^(exponents h j k).2=ThreeKnotTransport.factors a b h j k
    theorem factors_columns (m : Model) (v : Index) (a b : ℝ) (k : Fin 3) :
        SurrogateMonomialRows.factors (columns m v) a b k=
          ThreeKnotTransport.factors a b (height m) (mode m v) k
    theorem factors_pivot (m : Model) (v : Index) (a b : ℝ) :
        SurrogateMonomialRows.factors (columns m v) a b (columns m v).pivot=1
    def frequency (K : LocalKnots f) (v : Index) : ℤ := residues K v.1+(K.gap 1:ℤ)*(v.2.val:ℤ)
    def shift (K : LocalKnots f) (i : Fin 2) : ℝ :=
      if i=0 then 0 else (ceiling (model K):ℝ)*((K.gap 1:ℝ)/(height (model K):ℝ))-(K.gap 2:ℝ)
    def atten (K : LocalKnots f) (i : Fin 2) : Fin 3 → ℝ :=
      ![(K.radius 0/K.radius 1)^shift K i*(K.radius 1/K.radius 2)^shift K i,
        (K.radius 1/K.radius 2)^shift K i,1]
    theorem shift_nonneg (K) (h21) (i) : 0≤shift K i
    theorem atten_nonneg (K) (i) (l) : 0≤atten K i l
    theorem atten_le_one (K) (h21) (i) (l) : atten K i l≤1
    theorem mode_scaled (K) (v : Index) :
        (K.gap 1:ℝ)/(height (model K):ℝ)*(mode (model K) v:ℝ)=(frequency K v:ℝ)+shift K v.1
    def amplitude (K : LocalKnots f) (v : Index) : ℂ :=
      (atten K v.1 (columns (model K) v).pivot:ℂ)*
        knotCoefficients K (frequency K v) (columns (model K) v).pivot
    theorem model_transport (K : LocalKnots f) (v : Index) (l : Fin 3) :
        amplitude K v*(SurrogateMonomialRows.factors (columns (model K) v) (a K) (b K) l:ℂ)=
          (atten K v.1 l:ℂ)*knotCoefficients K (frequency K v) l
    theorem amplitude_anchor9 (K) (h01 : K.gap 0=K.gap 1) (n : Fin 19) (hn : n.val=9) :
        amplitude K (0,n)=ThreeKnotProfiles.phase f (K.index 0)
    theorem amplitude_anchor10 (K) (n) (hn : n.val=10) : amplitude K (0,n)=phase f (K.index 1)
    theorem amplitude_anchor11 (K) (n) (hn : n.val=11) : amplitude K (0,n)=phase f (K.index 2)
    theorem amplitude_anchor12 (K) (n) (hn : n.val=12) : amplitude K (1,n)=phase f (K.index 3)

`DropModelMargin` (namespace `Erdos513.DropModelMargin`): `g`, `piv`, `kn`, `modelPhase`,
`complexMargin_eq` (the margin in `testRows` form, by `rfl`), `margin_of_phases` (the instance
of `LocalKnotsDuality.attenuated_margin_nonpos`), `rot`, `gaugeConst`, `gauge`, `gauge_known`,
`xi_margin`, `drop_margin_nonpos`.

## How the proof goes (matches the paper, tex 556-568 and 344-360)

1. Cyclic modulus `d=K.gap 1`; residues `-10d` (class F) and `-10d+E-d` (class J), so the
   model column `(i,n)` has actual frequency `d(n-10)` resp. `d(n-10)+E-d` relative to
   `K.index 1`, and model mode `h(n-10)` resp. `h(n-10)+r-h`.
2. `(d/h)·mode = frequency + shift`, `shift=0` on F and `d·r/h-E ≥ 0` on J (from
   `E·h ≤ r·d`, `ceiling_bound`). Feeding the attenuated actual coefficients
   `atten·coefficient` into `ThreeKnotTransport.factors_transport` with base `(a K,b K)`,
   height `h`, mode `μ` gives `hmodel` directly; the pivots of model and actual columns never
   have to be compared. Attenuation `((r₀/r₂)^s,(r₁/r₂)^s,1)` is 1 at the last knot, so the
   J anchor (pivot 2) is preserved; class F is not attenuated.
3. Cyclic caps: `addOrderOf (E : ZMod d)=d/gcd(d,E)=order K`; `euclidean_cap`,
   `two_fifth_cap`, `two_extra_cap` for the three models.
4. Anchors `(0,9),(0,10),(0,11),(1,12)` have amplitudes `φ₀,φ₁,φ₂,φ₃`
   (`φ_i=phase f (K.index i)`); `K.gap 0=K.gap 1` is used only for `(0,9)`.
5. Gauge `u(i,n)=c_i·w^n`, `w=φ₁/φ₀=e^{i·arg w}`, `c₀=φ₀/w^9`, `c₁=φ₃/w^12`; then
   `u=φ₀,φ₁,φ₃` at `(0,9),(0,10),(1,12)` and `u·ξ=φ₂` at `(0,11)`. Raw rows are kept on known
   columns and multiplied by `u` on unknown ones (`margin_twist`).
6. `exp(iπ·t K)=ξ` if `Im ξ ≥ 0`, `conj ξ` otherwise; the second case is `margin_conj`.

## Notes for other streams

- `DropModelParameters` and `DropPrune` both define `two_le_order`, `norm_xi`, `point_mem`,
  `a_pos`, `b_pos`, `t_nonneg`, `t_le_one`, `norm_phase_index`; `DropModelCyclic` and
  `DropPrune` both define `residues` (different values) and `cyclicCap`. A file opening both
  namespaces must qualify these names.
- `DropModelParameters.gapNeZero` is a global instance `NeZero (K.gap l)`; it also discharges
  the `[NeZero (K.gap 1)]` arguments of the `DropPrune` lemmas.
- VM toolchain facts met here: `if_pos`/`if_neg` are deprecated (`ite_eq_left`/`ite_eq_right`),
  `if_true`/`if_false` likewise (`ite_true`/`ite_false`), `mul_le_one₀` is deprecated;
  `simp only [hk]` with `hk : ¬b=true` rewrites `b` to `false`, so `Bool.false_eq_true` is
  needed next to `ite_false`; `simp` rewrites `(j-↑h).toNat` to `j.toNat-h`.

## Not done / open

- Nothing in this stream's brief is left open. The energy/known-test prunes and the box
  interpolation are other streams (`dropprune`, `box`); combining them with
  `margin_excludes` and the Table D cover into `DropExclusion` is the coordinator's step.
