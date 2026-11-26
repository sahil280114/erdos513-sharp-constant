# Stream `smodels` — Table S models and their model inequalities (Sections 9.2-9.3)

Prefixes `SurrogateSModels`, `PeakModel`. Brief: `notes/push_20261125/briefs/smodels.md`.
Last update: 2026-11-25 21:30 CET.

## Part A — DONE, STABLE

| File | Status | Build |
|---|---|---|
| `lean/Erdos513/SurrogateSModels.lean` (228 lines) | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-212553-42545.log lines=721` |
| `lean/Erdos513/SurrogateSModelsChecks.lean` (generated) | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-212722-43776.log lines=721` |
| `scripts/certificates/SurrogateSModels_checks.py` | generator of the checks file | stdlib only |

No warnings in either file. `SurrogateSModelsChecks.lean` proves by `decide +kernel`, for
all eight models and every column inside the table degree (298 columns), that the Lean
`columns` (pivot, the three exponent pairs, known flag, phase flag) equal the audit table
of `audit/analytic_reduction/check_s_peaks.py: make_columns`, including the coordinate map.

### Layout (mirrors `SurrogateDModels` name for name)

Two sub-namespaces with identical names, so a Table D checker ports by replacing
`open SurrogateDModels` with `open SurrogateSModels.Three` or `open SurrogateSModels.Two`:

    namespace Erdos513.SurrogateSModels.Three          -- classes F,H,G, `Fin 3` components
    inductive Model | euclidean | apMiddleF | apMiddleH | allPairs | twoEdgesF | twoEdgesG
    def height   : Model → ℕ      -- h : 9,1,1,1,1,3
    def ceilingH : Model → ℕ      -- r : 8,1,1,1,1,2
    def ceilingG : Model → ℕ      -- s₁: 8,1,1,1,1,3
    def cls : Model → Fin 3 → Fin 3   -- class (0=F,1=H,2=G) carried by each coordinate
    def offset (m : Model) (c : Fin 3) : ℤ   -- 0, -r, h+s₁ for class F, H, G
    def mask, starMask : Fin 3 → Fin 3 → Bool;  kernel_mask, kernel_starMask
    noncomputable def sampleNorm : Model → MagnitudeNorm (Fin 3)
    def sampleBound : Model → (Fin 3 → GI) → ℤ
    theorem sample_bound (m : Model) (z : Fin 3 → GI) :
        (sampleNorm m).complex (fun i => (z i).toC)≤(sampleBound m z:ℝ)
    abbrev Index := Fin 3 × Fin 19
    abbrev Raw := Fin 3 → Index → GI
    def mode (m : Model) (v : Index) : ℤ := (height m:ℤ)*((v.2.val:ℤ)-9)+offset m (cls m v.1)
    def columns (m : Model) (v : Index) : Column
    def rawPoints (raw : Raw) (k : Fin 3) (v : Index) : QPoint := point 30 (raw k v)
    noncomputable def actualCoefficients / actualNumerator / margin   -- as in SurrogateDModels, cap 171/100
    noncomputable def complexMargin (m : Model) (raw : Fin 3 → Index → ℂ) (p : Fin 3 → ℝ) : ℝ
    theorem margin_eq_complexMargin (m) (raw : Raw) (p) :
        margin m raw p=complexMargin m (fun k v => pointValue (rawPoints raw k v)) p     -- rfl
    theorem complexMargin_congr (m) (raw) {p q} (h0 : p 0=q 0) (h1 : p 1=q 1) :
        complexMargin m raw p=complexMargin m raw q
    theorem margin_congr (m) (raw : Raw) {p q} (h0 : p 0=q 0) (h1 : p 1=q 1) :
        margin m raw p=margin m raw q

    namespace Erdos513.SurrogateSModels.Two            -- classes F,J, `Fin 2` components
    inductive Model | order2 | order3
    def height : Model → ℕ         -- h : 2,3
    def ceiling : Model → ℕ        -- r = h·u : 1,1
    def ceilingRight : Model → ℕ   -- s₁ = h-r : 1,2
    def normModel : Model → SurrogateDModels.Model     -- order2 ↦ .order2, order3 ↦ .orders3to5
    noncomputable def sampleNorm (m) := SurrogateDModels.sampleNorm (normModel m)
    def sampleBound (m) := SurrogateDModels.sampleBound (normModel m)
    theorem sample_bound (m : Model) (z : Fin 2 → GI) : ...
    abbrev Index := Fin 2 × Fin 19;  abbrev Raw := Fin 3 → Index → GI
    def mode (m : Model) (v : Index) : ℤ :=
      (height m:ℤ)*((v.2.val:ℤ)-9)+(if v.1=0 then 0 else -(ceiling m:ℤ))
    def columns, rawPoints, actualCoefficients, actualNumerator, margin, complexMargin,
    theorem margin_eq_complexMargin       -- same shapes as above, cap 171/100

Because `Two.sampleNorm m` is literally `SurrogateDModels.sampleNorm (Two.normModel m)`, the
natural-number bound `SurrogateNatBounds.natBound (Two.normModel m)` and its soundness apply
to the coincident models unchanged.

### Conventions common to all eight models

- Parameters `p : Fin 3 → ℝ`, `(p 0,p 1,p 2)=(a,b,t)`, exactly as in Table D. The
  three-component models have no phase column, so `p 2` is ignored there
  (`complexMargin_congr`, `margin_congr`); a generator may put `p 2 = 0`.
- Mode index `Fin 19`: `n = v.2.val - 9`, i.e. JSON mode `n ∈ [-deg,deg]` sits at Lean index
  `n+9`; the remaining Lean indices (`n` outside the table degree) take zero raw weights.
- Knot index `k : Fin 3` = JSON knot (0 first, 1 middle, 2 last).
- Raw entries are Gaussian integers at scale `2^30`: `rawPoints raw k v = point 30 (raw k v)`.
- Scaled frequency (mode): `h·n` on class F, `h·n-r` on class H (or J), `h·n+h+s₁` on class G.
  Pivot `ThreeKnotTransport.pivot h mode`, exponents `SurrogateDModels.exponents h mode`
  (the same functions as Table D).
- Cap `C₁ = 171/100` in `margin` and `complexMargin`.

### Per model: coordinates, norm, JSON map

`deg` and `grid` are the JSON fields; `L = 2·deg+1`.

| JSON model | Lean | (h,r,s₁) | deg, grid | coord 0 | coord 1 | coord 2 | `sampleNorm` | `sampleBound` |
|---|---|---|---|---|---|---|---|---|
| `Euclidean` | `Three.Model.euclidean` | (9,8,8) | 7, 512 | F | H | G | complete graph, η=0 (Euclidean) | `rootBound` |
| `AP-middle-F` | `.apMiddleF` | (1,1,1) | 7, 512 | **F** (AP middle) | H | G | `apMagnitudeNorm` | `apBound` |
| `AP-middle-H` | `.apMiddleH` | (1,1,1) | 6, 256 | **H** (AP middle) | F | G | `apMagnitudeNorm` | `apBound` |
| `All-pairs` | `.allPairs` | (1,1,1) | 6, 256 | F | H | G | `completeKernel`, η=21/125 | `graphBound mask 21 125` |
| `Two-edges-F` | `.twoEdgesF` | (1,1,1) | 6, 256 | **F** (star centre) | H | G | `starKernel`, η=1/5 | `graphBound starMask 1 5` |
| `Two-edges-G` | `.twoEdgesG` | (3,2,3) | 6, 256 | **G** (star centre) | H | F | `starKernel`, η=1/5 | `graphBound starMask 1 5` |
| `Coincident-2` | `Two.Model.order2` | (2,1,1) | 6, 256 | F | J | – | complete graph (2 comps), η=0 | `SurrogateDModels.sampleBound .order2` |
| `Coincident-3` | `Two.Model.order3` | (3,1,2) | 6, 256 | F | J | – | complete graph (2 comps), η=1/5 | `SurrogateDModels.sampleBound .orders3to5` |

`Three.cls m` gives the JSON component (0=F, 1=H, 2=G) carried by each Lean coordinate:
`![0,1,2]` for euclidean, apMiddleF, allPairs, twoEdgesF; `![1,0,2]` for apMiddleH;
`![2,1,0]` for twoEdgesG. It is an involution, so JSON component `c` sits at Lean coordinate
`cls m c` as well.

**Three-component models — real weights.** `row["weights"]` is a flat list of `3·3·L`
integers (real parts at scale `2^30`; there are no imaginary parts):

    weights[(k*3 + c)*L + (n + deg)]      k = knot, c = JSON component (0=F,1=H,2=G), n ∈ [-deg,deg]
    Lean:  raw k (cls m c, ⟨n+9,_⟩) = ⟨weights[(k*3+c)*L+(n+deg)], 0⟩,   all other entries ⟨0,0⟩

(sizes: 135 = 3·3·15 for degree 7, 117 = 3·3·13 for degree 6).

**Coincident models — complex weights.** `row["weights"]` is a flat list of `3·2·13·2 = 156`
integers, real and imaginary parts interleaved:

    weights[((k*2 + c)*13 + (n + 6))*2 + part]     c = 0 (F), 1 (J);  part 0 = re, 1 = im
    Lean:  raw k (c, ⟨n+9,_⟩) = ⟨weights[idx], weights[idx+1]⟩,  idx = ((k*2+c)*13+(n+6))*2

**Known columns (anchors)** in Lean indices `(coordinate, v.2.val)`:
- three-component: class F at `v.2.val = 9, 10` (`F₀,F₁`), classes H and G at `v.2.val = 9`
  (`H₀,G₀`). In coordinates: `(0,9),(0,10),(1,9),(2,9)` for the four models with
  `cls = ![0,1,2]`; `(1,9),(1,10),(0,9),(2,9)` for apMiddleH; `(2,9),(2,10),(1,9),(0,9)` for
  twoEdgesG. No phase column.
- coincident: `(0,9),(0,10)` (`F₀,F₁`), `(1,9)` (`J₀`), `(1,11)` (`J₂`); phase `exp(iπt)` on
  `(1,11)` only.

**Boxes.** `box = [a_lo,a_hi,b_lo,b_hi]` (three-component) or
`[a_lo,a_hi,b_lo,b_hi,t_lo,t_hi]` (coincident 2 and 3).

### Sources used for the conventions

`audit/analytic_reduction/check_s_peaks.py` (`CONFIG`, `make_columns`, `norms`),
`audit/analytic_reduction/check_s_peaks_exact.py` (`int_row`, `transport`, `norm_parameters`),
`audit/certificates/generate_s_surrogate_lean.py` (All-pairs corner), the JSON itself
(weights lengths 135/117/156), paper tex 512-548.

## Part B — in progress

Goal: for each of the eight models, parameters read off `K : LocalKnots f`
(`a=(r₀/r₁)^(E/h)`, `b=(r₁/r₂)^(E/h)`, `E=K.gap 1`, plus `t` for the coincident models),
point in the unit cube, and `∀ raw, complexMargin μ raw (point μ K) ≤ 0` for
`K.Capped (171/100)`, with the cyclic cap and ceiling conditions as explicit hypotheses.

Built (exit=0), not yet marked stable:

- `PeakModelParameters.lean` (`[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-213259-47599.log`):
  `a K h`, `b K h` (`=(r₀/r₁)^(E/h)`, `(r₁/r₂)^(E/h)`), `a_pos`, `a_le_one`, `b_pos`, `b_le_one`,
  `phase_arccos_of_im_nonneg/nonpos` (any unit `z` is `exp(iπ·arccos(re z)/π)` or its conjugate),
  `nu K = φ₃φ₁²/(φ₀φ₂²)`, `norm_nu`, `t K`, `t_mem`, `phase_t_of_im_nonneg/nonpos`,
  `pointThree μ K = ![a,b,0]`, `pointTwo μ K = ![a,b,t K]`, `pointThree_mem`, `pointTwo_mem`.
- `PeakModelTransport.lean` (`[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-213350-48181.log`):
  two-sided `atten K lo hi = ![A^hi·B^hi, A^lo·B^hi, A^lo·B^lo]`, `atten_nonneg`, `atten_le_one`,
  `attenuated_transport` (if `(E/h)·μ=j+hi-lo` the attenuated actual coefficients transport by
  the model factors), `anchor_amplitude`, `character_arg`, and the generic
  `model_margin_nonpos` (instance of `LocalKnotsDuality.attenuated_margin_nonpos` for any
  column family with `pivot = ThreeKnotTransport.pivot h mode`, `powers = exponents h mode`).

- `PeakModelThree.lean` (`[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-213709-50835.log`,
  no warnings) — THE SIX THREE-COMPONENT MODELS ARE PROVED:

      namespace Erdos513.PeakModelThree      -- opens SurrogateSModels.Three
      def classResidue (K : LocalKnots f) (c : Fin 3) : ℤ :=
        if c=0 then -9*(K.gap 1:ℤ) else if c=1 then -9*(K.gap 1:ℤ)-(K.gap 0:ℤ)
        else -9*(K.gap 1:ℤ)+(K.gap 1:ℤ)+(K.gap 2:ℤ)
      def residues (μ : Model) (K : LocalKnots f) (i : Fin 3) : ℤ := classResidue K (cls μ i)
      theorem peak_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f) (μ : Model)
          (hcyc : CyclicCap (D:=K.gap 1) (sampleNorm μ) (residues μ K))
          (hH : K.gap 0*height μ≤ceilingH μ*K.gap 1) (hG : K.gap 2*height μ≤ceilingG μ*K.gap 1)
          (hcap : K.Capped (171/100)) :
          ∀ raw : Fin 3 → Index → ℂ, complexMargin μ raw (pointThree μ K)≤0
      theorem peak_margin_nonpos_of_eq ... (p : Fin 3 → ℝ) (h0 : p 0=a K (height μ))
          (h1 : p 1=b K (height μ)) (raw) : complexMargin μ raw p≤0

  No gap inequality (`d<E`, `D<E`, `d+D≠E`) is needed by the model inequality itself; those
  enter only through the cyclic-cap hypothesis.

Remaining: `PeakModelTwo.lean` (coincident order 2/3 with the phase `ν`), `PeakModelAxioms.lean`.

Mathematical plan (checked on paper):
- Three: class residues relative to `K.index 1`: F `-9E`, H `-9E-d`, G `-9E+E+D`
  (`d=K.gap 0`, `E=K.gap 1`, `D=K.gap 2`); `residues μ K i = classResidue K (cls μ i)`.
  Shifts: `lo = r·E/h-d` on H, `hi = s₁·E/h-D` on G, else 0; `(E/h)·mode = freq+hi-lo`.
  Anchors: F₀ (class F, index 9, pivot 0) = φ₁; F₁ (class F, index 10, pivot 1) = φ₂;
  H₀ (class H, index 9, pivot 0) = φ₀; G₀ (class G, index 9, pivot 2) = φ₃.
  Gauge `w=φ₂/φ₁`, class constants `φ₁/w⁹`, `φ₀/w⁹`, `φ₃/w⁹`; model phases are all 1.
- Two: residues F `-9E`, J `-9E-d`; no attenuation (`d·h = r·E` exactly);
  anchors (0,9)=φ₁, (0,10)=φ₂, (1,9)=φ₀, (1,11)=φ₃ (needs `d+D=E`); gauge `w=φ₂/φ₁`,
  `c₀=φ₁/w⁹`, `c₁=φ₀/w⁹`, and `φ₀w²·ν=φ₃`; conjugation when `Im ν<0`.

---

# Second agent (brief `briefs/peaksem_b.md`), started 2026-11-26 02:25 CET

Status of the predecessor's Part B files, checked against the sources: `PeakModelParameters.lean`,
`PeakModelTransport.lean`, `PeakModelThree.lean` are **STABLE** (the signatures listed above
for `PeakModelThree` are exactly those in the file: `classResidue`, `residues`,
`peak_margin_nonpos`, `peak_margin_nonpos_of_eq`; nothing was changed).

## `PeakModelTwo.lean` — BUILT, **STABLE** (332 lines, no warnings)

`[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-023623-11036.log lines=733`

    namespace Erdos513.PeakModelTwo        -- opens SurrogateSModels.Two
    def residues (K : LocalKnots f) (i : Fin 2) : ℤ :=
      if i=0 then -9*(K.gap 1:ℤ) else -9*(K.gap 1:ℤ)-(K.gap 0:ℤ)        -- F ↦ -9E, J ↦ -9E-d
    theorem residues_sub (K : LocalKnots f) : residues K 1-residues K 0=-(K.gap 0:ℤ)

    /-- FINAL: the two coincident integer models (order2: h=2,r=1; order3: h=3,r=1). -/
    theorem peak_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f) (μ : Model)
        (hcyc : CyclicCap (D:=K.gap 1) (sampleNorm μ) (residues K))
        (hord : K.gap 0*height μ=ceiling μ*K.gap 1) (hsum : K.gap 0+K.gap 2=K.gap 1)
        (hcap : K.Capped (171/100)) :
        ∀ raw : Fin 3 → Index → ℂ, complexMargin μ raw (pointTwo μ K)≤0

`hord` is `2d=E` for `order2` and `3d=E` for `order3` (the exact ratio `d/E=r/h`; a ceiling
inequality is not enough here because `J` has anchors at both ends, so it cannot be attenuated).
Point in the unit cube: `PeakModelParameters.pointTwo_mem μ K i : pointTwo μ K i ∈ Set.Icc 0 1`
(no hypothesis), `pointTwo μ K = ![a K (height μ),b K (height μ),t K]`.

Model-independent lemmas in the same file, reused by the ninth model (`v : Fin 2 × Fin 19`):

    theorem freq_F (K) (v) (hc : v.1=0) :
        frequencies (D:=K.gap 1) (residues K) v=(K.gap 1:ℤ)*((v.2.val:ℤ)-9)
    theorem freq_J (K) (v) (hc : v.1≠0) :
        frequencies (D:=K.gap 1) (residues K) v=(K.gap 1:ℤ)*((v.2.val:ℤ)-9)-(K.gap 0:ℤ)
    theorem coeff_F0 / coeff_F1 / coeff_J0 / coeff_J2    -- tied coefficients φ₁,φ₂,φ₀,φ₃ at knots 0,1,0,2
    def gaugeConst (K) (i : Fin 2) : ℂ      -- φ₁/w⁹ on F, φ₀/w⁹ on J, w = PeakModelThree.rot K
    theorem norm_gaugeConst (K) (i) : ‖gaugeConst K i‖=1
    def flagPhase (ph : Fin 2 × Fin 19 → Bool) (z : ℂ) (v) : ℂ := if ph v then z else 1
    theorem flagPhase_of_true / flagPhase_of_not / norm_flagPhase / flagPhase_conj / norm_gaugePhase
    theorem gauge_known (K) (hsum : K.gap 0+K.gap 2=K.gap 1) (ph) (piv : Fin 2 × Fin 19 → Fin 3) (v)
        (hph : ph v=true ↔ (v.1=1 ∧ v.2.val=11))
        (hv : (v.1=0 ∧ (v.2.val=9 ∨ v.2.val=10)) ∨ (v.1=1 ∧ (v.2.val=9 ∨ v.2.val=11)))
        (hp9 : v.2.val=9 → piv v=0) (hp10 : v.1=0 → v.2.val=10 → piv v=1)
        (hp11 : v.1=1 → v.2.val=11 → piv v=2) :
        knotCoefficients K (frequencies (D:=K.gap 1) (residues K) v) (piv v)=
          gaugeConst K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (PeakModelThree.rot K))*
            flagPhase ph (nu K) v

Model-specific: `mode_F`, `mode_J`, `mode_scaled` (needs `hord`), `pivot_nine/ten/eleven`,
`atten_unit`, `known_phase`, `complexMargin_eq` (rfl), `nu_margin`.

In progress next: `PeakModelNine.lean`, then `PeakModelAxioms.lean`.

## `PeakModelNine.lean` — BUILT, **STABLE** (341 lines, no warnings)

`[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-024327-15909.log lines=733`

    namespace Erdos513.PeakModelNine       -- opens SurrogateS9Model, PeakModelTwo
    def u (K : LocalKnots f) : ℝ := (K.gap 0:ℝ)/(K.gap 1:ℝ)
    def point (K : LocalKnots f) : Fin 4 → ℝ := ![a K 8,b K 8,u K,t K]
        -- a K 8 = (r₀/r₁)^(E/8), b K 8 = (r₁/r₂)^(E/8)  (PeakModelParameters.a/b), t K = PeakModelParameters.t K
    theorem gap_mul_u (K) : (K.gap 1:ℝ)*u K=(K.gap 0:ℝ)
    theorem u_pos (K) : 0<u K
    theorem u_lt_one (K) (hsum : K.gap 0+K.gap 2=K.gap 1) : u K<1
    theorem u_le_half (K) (h : 2*K.gap 0≤K.gap 1) : u K≤1/2
    theorem point_mem (K) (hsum : K.gap 0+K.gap 2=K.gap 1) (i : Fin 4) : point K i ∈ Set.Icc (0:ℝ) 1

    /-- FINAL: the ninth model (coincident, h=8, real exponents). -/
    theorem peak_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f)
        (hcyc : CyclicCap (D:=K.gap 1) SurrogateS9Model.sampleNorm (PeakModelTwo.residues K))
        (hsum : K.gap 0+K.gap 2=K.gap 1) (hcap : K.Capped (171/100)) :
        ∀ raw : Fin 3 → Index → ℂ, complexMargin9 raw (point K)≤0

No order or orientation hypothesis is needed by the inequality itself (`u<1/2`, order ≥ 4 enter
only through the cyclic cap and the box cover); the residues are the SAME function
`PeakModelTwo.residues` as for the integer coincident models.

Supporting statements (all proved):

    theorem a_rpow (K) {s : ℝ} {m : ℤ} (h : (K.gap 1:ℝ)/8*s=(m:ℝ)) : (a K 8)^s=(K.radius 0/K.radius 1)^m
    theorem b_rpow (K) {s : ℝ} {m : ℤ} (h : (K.gap 1:ℝ)/8*s=(m:ℝ)) : (b K 8)^s=(K.radius 1/K.radius 2)^m
    theorem factors_scaled {A B α β : ℝ} {E : ℕ}
        (hα : ∀ (s : ℝ) (m : ℤ), (E:ℝ)/8*s=(m:ℝ) → α^s=A^m)
        (hβ : ∀ (s : ℝ) (m : ℤ), (E:ℝ)/8*s=(m:ℝ) → β^s=B^m)
        (x : ℝ) (c d j : ℤ) (hj : (E:ℝ)/8*((c:ℝ)+(d:ℝ)*x)=(j:ℝ))
        (h0 : 4*c+d≤0 ↔ j≤0) (h1 : 4*c+d≤32 ↔ j≤(E:ℤ)) (k : Fin 3) :
        α^(((exponents c d k).p:ℝ)+((exponents c d k).dp:ℝ)*x)*
            β^(((exponents c d k).q:ℝ)+((exponents c d k).dq:ℝ)*x)=
          ThreeKnotTransport.factors A B E j k
    theorem pivot_scaled (E : ℕ) (c d j : ℤ) (h0 : 4*c+d≤0 ↔ j≤0) (h1 : 4*c+d≤32 ↔ j≤(E:ℤ)) :
        SurrogateS9Model.pivot c d=ThreeKnotTransport.pivot E j
    theorem scaled_mode (K) (v : Index) : (K.gap 1:ℝ)/8*((modeConst v:ℝ)+(modeSlope v:ℝ)*u K)=
        (frequencies (D:=K.gap 1) (residues K) v:ℝ)
    theorem regimes (K) (v) (hlt : K.gap 0<K.gap 1) :
        (4*modeConst v+modeSlope v≤0 ↔ frequencies (D:=K.gap 1) (residues K) v≤0) ∧
          (4*modeConst v+modeSlope v≤32 ↔ frequencies (D:=K.gap 1) (residues K) v≤(K.gap 1:ℤ))
    theorem pivot_eq (K) (v) (hlt : K.gap 0<K.gap 1) : (columns v).pivot=
        ThreeKnotTransport.pivot (K.gap 1) (frequencies (D:=K.gap 1) (residues K) v)
    theorem factors_eq (K) (v) (hlt : K.gap 0<K.gap 1) (l : Fin 3) :
        factors (columns v) (a K 8) (b K 8) (u K) l=
          ThreeKnotTransport.factors (K.radius 0/K.radius 1) (K.radius 1/K.radius 2) (K.gap 1)
            (frequencies (D:=K.gap 1) (residues K) v) l
    theorem complexMargin9_eq (raw) (p : Fin 4 → ℝ) : complexMargin9 raw p= … (testRows form, rfl)
    theorem margin_nu …            -- the margin with anchor phases 1,1,1,ν

In progress next: `PeakModelAxioms.lean`.
