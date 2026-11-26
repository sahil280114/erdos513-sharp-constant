# Stream `sprune` — prune boxes of Table S (Section 9.3, tex 529-531)

Prefix `PeakPrune` (Lean, `lean/Erdos513/`), generator
`scripts/certificates/PeakPrune_generate.py`, manifests `data/s_prunes/`.
Namespace `Erdos513.PeakPrune` (analytic part and tests), `Erdos513.PeakPrune.Box`
(generated per-box theorems). Started 2026-11-26 02:46 CET, resumed 07:22 CET,
finished 07:42 CET.

**State: DONE (updated 07:42 CET with the cover interface fixed by the assembly stream).**
All 734 prune boxes of the nine models have a kernel-checked per-box theorem, built on the
VM (exit=0), and the 509 non-reflection ones also exist in the interface of
`PeakCover.excluded3_of_prune` / `excluded2_of_prune` / `excluded9_of_prune`. The hypothesis
`Certificates.SurrogateSCover.<tag>.Prunes` of the cover module of each of the eight integer
models is PROVED (`PeakPrune.Cover.prunes_<tag>`). The only thing not proved is the weighted
tail bound of stream `w2`: the 4 `weighted-two-point` boxes of the ninth model take it as ONE
explicit named hypothesis (`PeakWeighted.WeightedTailBound` in the cover interface,
`PeakPrune.WeightedExclusion K` in the general shape). No `sorry`, no `native_decide`, no
new axiom; `#print axioms` gives `[propext, Classical.choice, Quot.sound]` only.

## NAMING RULE AND COVER INTERFACE (what the cover/assembly consumes)

Model tags: `euclidean`, `apMiddleF`, `apMiddleH`, `allPairs`, `twoEdgesF`, `twoEdgesG`,
`order2`, `order3` (the tags of `generate_s_cover.py`), `coincident4` (ninth model).
Index `b` = 0-based position in the model's `boxes` list of `S-peaks.json`.

    Erdos513.PeakPrune.Cover.prune_<tag>_<b:05d>      -- e.g. prune_twoEdgesG_00009

exists for EVERY prune box that is not a reflection box (97 energy boxes of the eight integer
models; 412 boxes of the ninth model), in exactly the shape taken by the `PeakCover` leaves
(corners are literal vectors copied from the JSON box):

    -- three-component tag μ; lo hi : Fin 2 → ℚ = ![a_lo,b_lo], ![a_hi,b_hi]
    theorem prune_<tag>_<b> : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,
        PeakCover.Peak K → PeakCover.Class3 Three.Model.<tag> K →
        ¬(∀ i,((lo i:ℚ):ℝ)≤PeakCover.point3 Three.Model.<tag> K i ∧
          PeakCover.point3 Three.Model.<tag> K i≤((hi i:ℚ):ℝ))
    -- order2, order3; lo hi : Fin 3 → ℚ = ![a_lo,b_lo,t_lo], ![a_hi,b_hi,t_hi]
    theorem prune_<tag>_<b> : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,
        PeakCover.Peak K → PeakCover.Class2 Two.Model.<tag> K →
        ¬(∀ i,((lo i:ℚ):ℝ)≤pointTwo Two.Model.<tag> K i ∧ pointTwo Two.Model.<tag> K i≤((hi i:ℚ):ℝ))
    -- coincident4, kinds central-energy / radial / two-point;
    -- lo hi : Fin 4 → ℚ = ![a_lo,b_lo,u_lo,t_lo], ![a_hi,b_hi,u_hi,t_hi]
    theorem prune_coincident4_<b> : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,
        PeakCover.Peak K → PeakCover.Class9 K →
        ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))
    -- coincident4, kind weighted-two-point (b = 1141, 1142, 1143, 1144): ONE extra argument
    theorem prune_coincident4_<b> (hW : PeakWeighted.WeightedTailBound) : (same statement)

Use: `PeakCover.excluded3_of_prune _ _ _ @PeakPrune.Cover.prune_<tag>_<b>` (resp.
`excluded2_of_prune`, `excluded9_of_prune _ _ @…`; for the four weighted boxes
`excluded9_of_prune _ _ (PeakPrune.Cover.prune_coincident4_<b> hW)`).

For the eight integer models this is already done, in `lean/Erdos513/PeakPrunePrunes.lean`
(imports the eight built `Certificates.SurrogateSCover_<tag>` modules):

    theorem Erdos513.PeakPrune.Cover.prunes_<tag> : Certificates.SurrogateSCover.<tag>.Prunes
    -- so  Certificates.SurrogateSCover.<tag>.cover PeakPrune.Cover.prunes_<tag>
    --     : ∀ x,(unitBox n).Contains x → Tree3/Tree2 .<tag> x   has no remaining hypothesis.

Reflection boxes: nothing is needed by the cover (it proves them itself); the general-shape
set below still contains a `b<a` theorem for each of the 225.

Helpers behind the cover-shape theorems (`lean/Erdos513/PeakPruneCover.lean`, namespace
`Erdos513.PeakPrune`, `open PeakModelParameters SurrogateSModels PeakCover`):

    theorem three_cover (μ : Three.Model) (lo hi : Fin 2 → ℚ)
        (h : energyTest (Three.ceilingH μ) (Three.ceilingG μ) (lo 0) (lo 1)=true) :
        ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class3 μ K →
          ¬(∀ i,(lo i:ℝ)≤point3 μ K i ∧ point3 μ K i≤(hi i:ℝ))
    theorem two_cover (μ : Two.Model) (lo hi : Fin 3 → ℚ)
        (h : energyTest (Two.ceiling μ) (Two.ceilingRight μ) (lo 0) (lo 1)=true) :
        ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class2 μ K →
          ¬(∀ i,(lo i:ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤(hi i:ℝ))
    theorem central_cover (lo hi : Fin 4 → ℚ) (va vb : ℚ) (h : centralTest lo hi va vb=true) : <C9>
    theorem radial_cover (lo hi : Fin 4 → ℚ) (h : radialTest hi=true) : <C9>
    theorem twoPoint_cover (lo hi : Fin 4 → ℚ) (h : twoPointTest hi=true) : <C9>
    theorem weighted_cover (hW : PeakWeighted.WeightedTailBound) (lo hi : Fin 4 → ℚ)
        (h : weightedTest hi=true) : <C9>
    -- <C9> := ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
    --           ¬(∀ i,(lo i:ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤(hi i:ℝ))
    theorem weightedExclusion_of_tailBound (hW : PeakWeighted.WeightedTailBound) {f : ℂ → ℂ}
        (hf : Differentiable ℂ f) (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ}
        (hC : C≤171/100) (hcap : K.Capped C) : WeightedExclusion K

Only `Peak.capped1`, `Class3.ceilH/ceilG`, `Class2` and the first component of `Class9`
(`d+D=E`) are used; the strict peak inequalities and the cyclic cap are not needed by any prune.

## Files (all BUILT on the VM, all STABLE)

| File | Lines | Contents |
|---|---|---|
| `lean/Erdos513/PeakPruneEnergy.lean` | 118 | `middle_energy`, `rpow_div_pow_le`, `energy_of_ceilings`, `a_pow_eight`, `b_pow_eight`, `central_energy` |
| `lean/Erdos513/PeakPruneTests.lean` | 232 | Boolean tests and their soundness in the general shape: `energyTest`, `three_energy`, `two_energy`, `centralTest`, `central`, `radialTest`, `radial`, `twoPointTest`, `twoPoint`, `WeightedExclusion`, `weightedTest`, `weighted`, `reflection2`, `reflection3` |
| `lean/Erdos513/PeakPruneCover.lean` | 81 | the same tests in the `PeakCover` interface: `three_cover`, `two_cover`, `central_cover`, `radial_cover`, `twoPoint_cover`, `weighted_cover`, `weightedExclusion_of_tailBound` |
| `lean/Erdos513/PeakPruneCover<Model>Part<k>.lean` (15 generated modules) | – | 509 theorems `Erdos513.PeakPrune.Cover.prune_<tag>_<b>` (cover interface, no reflection boxes), each by `decide +kernel` |
| `lean/Erdos513/PeakPruneCovers.lean` (generated) | 19 | imports the 15 cover-interface modules |
| `lean/Erdos513/PeakPrunePrunes.lean` (generated) | 146 | `Erdos513.PeakPrune.Cover.prunes_<tag> : Certificates.SurrogateSCover.<tag>.Prunes` for the eight integer models (97 fields in all) |
| `lean/Erdos513/PeakPruneCoverAxioms.lean` | 40 | `#check` / `#print axioms` of the cover-interface theorems |
| `lean/Erdos513/PeakPruneBox<Model>Part<k>.lean` (17 generated modules) | – | 734 theorems `Erdos513.PeakPrune.Box.prune_<tag>_<b>` in the general shape (all kinds, incl. reflection), each by `decide +kernel` |
| `lean/Erdos513/PeakPruneBoxes.lean` (generated) | 22 | imports the 17 general-shape modules |
| `lean/Erdos513/PeakPruneAxioms.lean` | 45 | `#check` / `#print axioms` (11 theorems + one general-shape box of every model and kind) |
| `scripts/certificates/PeakPrune_generate.py` | 513 | stdlib-only mirror of the Lean tests + generator (`--emit`) of both sets, `PeakPrunePrunes.lean` and the manifests |
| `data/s_prunes/<tag>.json` (9 manifests) | – | box index → kind, corners, general-shape module/theorem, `cover_module`/`cover_theorem`, `va`,`vb` for central-energy; per model `prunes_theorem` |

Cover-interface modules: `PeakPruneCoverEuclideanPart0`, `PeakPruneCoverApMiddleFPart0`,
`PeakPruneCoverApMiddleHPart0`, `PeakPruneCoverAllPairsPart0`, `PeakPruneCoverTwoEdgesFPart0`,
`PeakPruneCoverTwoEdgesGPart0`, `PeakPruneCoverOrder2Part0`, `PeakPruneCoverOrder3Part0`,
`PeakPruneCoverCoincident4Part0..6`. General-shape modules: `PeakPruneBoxEuclideanPart0`,
`PeakPruneBoxApMiddleFPart0/1`, `PeakPruneBoxApMiddleHPart0`, `PeakPruneBoxAllPairsPart0`,
`PeakPruneBoxTwoEdgesFPart0`, `PeakPruneBoxTwoEdgesGPart0`, `PeakPruneBoxOrder2Part0/1`,
`PeakPruneBoxOrder3Part0`, `PeakPruneBoxCoincident4Part0..6`.

VM build lines:
- `PeakPruneEnergy`: `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-072944-69477.log lines=853`
- `PeakPruneTests`: `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073115-70533.log lines=889`
- `PeakPruneBoxEuclideanPart0`, `PeakPruneBoxOrder2Part0`, `PeakPruneBoxCoincident4Part2`:
  `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073309-71925.log lines=892`
- `PeakPruneAxioms` (imports `PeakPruneBoxes`, i.e. all 17 general-shape modules):
  `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073325-72163.log lines=1022`
- `PeakPruneCover`: `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073853-75683.log lines=890`
- `PeakPruneCovers` (all 15 cover-interface modules):
  `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-074009-76515.log lines=905`
- `PeakPruneCoverAxioms` (imports `PeakPrunePrunes` and `PeakPruneCovers`):
  `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-074027-76894.log lines=4072`
  (each box module 2.3–4.9 s; at most 60 boxes per module; only `PeakPrune*` modules were
  compiled by these builds, the `SurrogateSCover_*` modules were replayed).

## Counts (from `references/original/source/anc/S-peaks.json`): 734 prune boxes, all checked

| JSON model | Lean name in theorem names | boxes | energy | reflection | other |
|---|---|---|---|---|---|
| Euclidean | `euclidean` (`Three.Model.euclidean`) | 143 | 1 | 45 | |
| AP-middle-F | `apMiddleF` | 144 | 8 | 53 | |
| AP-middle-H | `apMiddleH` | 83 | 6 | 0 | |
| All-pairs | `allPairs` | 81 | 6 | 27 | |
| Two-edges-F | `twoEdgesF` | 81 | 6 | 27 | |
| Two-edges-G | `twoEdgesG` | 81 | 2 | 0 | |
| Coincident-2 | `order2` (`Two.Model.order2`) | 446 | 44 | 73 | |
| Coincident-3 | `order3` | 336 | 24 | 0 | |
| Coincident-4 | `coincident4` (ninth model) | 1628 | | | central-energy 196, radial 180, two-point 32, weighted-two-point 4 (indices 1141–1144) |

Totals by kind: energy 97, reflection 225, central-energy 196, radial 180, two-point 32,
weighted-two-point 4 (conditional).

## Analytic statements (exact, from `PeakPruneEnergy.lean`)

`open ThreeKnotProfiles LocalKnotsDuality PeakModelParameters`; `a K h`, `b K h` are
`PeakModelParameters.a/b` (`(r₀/r₁)^(E/h)`, `(r₁/r₂)^(E/h)`, real powers).

    /-- general four-coefficient middle-knot Parseval bound: NO gap hypothesis, any cap -/
    theorem middle_energy (hf : Differentiable ℂ f) (K : LocalKnots f) {C : ℝ} (hcap : K.Capped C) :
        ((K.radius 0/K.radius 1)^K.gap 0)^2+2+((K.radius 1/K.radius 2)^K.gap 2)^2≤C^2
    theorem rpow_div_pow_le {x : ℝ} (hx0 : 0<x) (hx1 : x≤1) {d E h r : ℕ} (hh : 0<h)
        (hd : d*h≤r*E) : (x^((E:ℝ)/(h:ℝ)))^r≤x^d
    theorem energy_of_ceilings (hf : Differentiable ℂ f) (K : LocalKnots f) {h r s : ℕ}
        (hh : 0<h) (hH : K.gap 0*h≤r*K.gap 1) (hG : K.gap 2*h≤s*K.gap 1) {C : ℝ}
        (hC : C≤171/100) (hcap : K.Capped C) :
        (a K h)^(2*r)+(b K h)^(2*s)≤(171/100)^2-2
    theorem a_pow_eight (K : LocalKnots f) : (a K 8)^8=PeakRadial.y K
    theorem b_pow_eight (K : LocalKnots f) : (b K 8)^8=PeakRadial.β K
    theorem central_energy (hf : Differentiable ℂ f) (K : LocalKnots f)
        (hsum : K.gap 0+K.gap 2=K.gap 1) {C : ℝ} (hC : C≤171/100) (hcap : K.Capped C) :
        (a K 8)^(16*PeakModelNine.u K)+(b K 8)^(16*(1-PeakModelNine.u K))≤(171/100)^2-2

`middle_energy` is Bessel (`PeakRadial.coefficient_energy`) at the middle knot on the four
frequencies `-d, 0, E, E+D`, with `DropPrune.middle_left/right` for the two exterior ties.

## Tests and soundness (exact, from `PeakPruneTests.lean`)

`open PeakModelParameters SurrogateSModels`.

    def energyTest (r s : ℕ) (alo blo : ℚ) : Bool :=
      decide (0≤alo ∧ 0≤blo ∧ (171/100:ℚ)^2-2<alo^(2*r)+blo^(2*s))
    theorem three_energy (μ : Three.Model) (alo ahi blo bhi : ℚ)
        (h : energyTest (Three.ceilingH μ) (Three.ceilingG μ) alo blo=true) :
        ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
          K.gap 0*Three.height μ≤Three.ceilingH μ*K.gap 1 →
          K.gap 2*Three.height μ≤Three.ceilingG μ*K.gap 1 → K.Capped (171/100) →
          ¬((alo:ℝ)≤pointThree μ K 0 ∧ pointThree μ K 0≤(ahi:ℝ) ∧
            (blo:ℝ)≤pointThree μ K 1 ∧ pointThree μ K 1≤(bhi:ℝ))
    theorem two_energy (μ : Two.Model) (lo hi : Fin 3 → ℚ)
        (h : energyTest (Two.ceiling μ) (Two.ceilingRight μ) (lo 0) (lo 1)=true) :
        ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
          K.gap 0*Two.height μ=Two.ceiling μ*K.gap 1 → K.gap 0+K.gap 2=K.gap 1 →
          K.Capped (171/100) →
          ¬(∀ i,((lo i:ℚ):ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤((hi i:ℚ):ℝ))
    def centralTest (lo hi : Fin 4 → ℚ) (va vb : ℚ) : Bool :=
      decide (SurrogateS9Powers.powerCheck (lo 0) (16*hi 2) va 1=true ∧
        SurrogateS9Powers.powerCheck (lo 1) (16*(1-lo 2)) vb 1=true ∧
        0<lo 0 ∧ 0<lo 1 ∧ 0≤hi 2 ∧ lo 2≤1 ∧ (171/100:ℚ)^2-2<va+vb)
    def radialTest (hi : Fin 4 → ℚ) : Bool :=
      decide ((hi 0^8≤19/100 ∧ hi 1^8≤19/100) ∨ (hi 0^8≤3/20 ∧ hi 1^8≤23/100) ∨
        (hi 0^8≤23/100 ∧ hi 1^8≤3/20))
    def twoPointTest (hi : Fin 4 → ℚ) : Bool := decide (hi 0≤65/100 ∧ hi 1≤87/100)
    def weightedTest (hi : Fin 4 → ℚ) : Bool := decide (hi 0≤72/100 ∧ hi 1≤87/100 ∧ hi 2≤2/25)
    theorem central (lo hi : Fin 4 → ℚ) (va vb : ℚ) (h : centralTest lo hi va vb=true) : <NINE>
    theorem radial (lo hi : Fin 4 → ℚ) (h : radialTest hi=true) : <NINE>
    theorem twoPoint (lo hi : Fin 4 → ℚ) (h : twoPointTest hi=true) : <NINE>
    -- <NINE> :=
    --   ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
    --     K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) →
    --     ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))
    /-- NAMED HYPOTHESIS (stream `w2`), NOT proved here -/
    def WeightedExclusion {f : ℂ → ℂ} (K : LocalKnots f) : Prop :=
      PeakRadial.y K≤(72/100)^8 → PeakRadial.β K≤(87/100)^8 → 25*K.gap 0≤2*K.gap 1 → False
    theorem weighted (lo hi : Fin 4 → ℚ) (h : weightedTest hi=true) :
        ∀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f),
          K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) → WeightedExclusion K →
          ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))
    theorem reflection2 (alo ahi blo bhi : ℚ) (h : decide (bhi<alo)=true) :
        ∀ p : Fin 3 → ℝ,(alo:ℝ)≤p 0 → p 0≤(ahi:ℝ) → (blo:ℝ)≤p 1 → p 1≤(bhi:ℝ) → p 1<p 0
    theorem reflection3 (lo hi : Fin 3 → ℚ) (h : decide (hi 1<lo 0)=true) :
        ∀ p : Fin 3 → ℝ,(∀ i,((lo i:ℚ):ℝ)≤p i ∧ p i≤((hi i:ℚ):ℝ)) → p 1<p 0

`radial`, `twoPoint` use `PeakRadial.radial_exclusion_19/_15_23/_23_15` and
`PeakRadial.ordinary_exclusion_roots` (stream `w1`) with `y=a⁸`, `β=b⁸`; the strict peak
`d<E`, `D<E` they need follows from `d+D=E`.

## General-shape per-box theorems (generated; namespace `Erdos513.PeakPrune.Box`)

This is the first set (built before the cover interface was fixed). It is kept because it is
more general (no `Peak`/`Class` structure, any `K.Capped (171/100)`) and contains the
reflection boxes; the cover should use the `PeakPrune.Cover` set described at the top.
Index `NNNNN` = 0-based position in the model's `boxes` list of `S-peaks.json` (5 digits).
Hypotheses mirror `PeakModelExclusion.three_excludes` / `two_excludes` / `nine_excludes`
WITHOUT the cyclic cap (not needed by any prune); the conclusion is "the actual point is
not in the box", i.e. `point ∉ {p | …}` unfolded. Binders are written
`∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f, …` (the same type as with named
binders). `μ` below is the concrete constructor, e.g. `Three.Model.euclidean`.

    -- three-component models (euclidean, apMiddleF, apMiddleH, allPairs, twoEdgesF, twoEdgesG),
    -- kind `energy`; JSON box [a_lo,a_hi,b_lo,b_hi], rational literals inlined
    theorem prune_<model>_NNNNN : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f,
        K.gap 0*Three.height μ≤Three.ceilingH μ*K.gap 1 →
        K.gap 2*Three.height μ≤Three.ceilingG μ*K.gap 1 → K.Capped (171/100) →
        ¬(((a_lo:ℚ):ℝ)≤pointThree μ K 0 ∧ pointThree μ K 0≤((a_hi:ℚ):ℝ) ∧
          ((b_lo:ℚ):ℝ)≤pointThree μ K 1 ∧ pointThree μ K 1≤((b_hi:ℚ):ℝ))
    -- three-component symmetric models (euclidean, apMiddleF, allPairs, twoEdgesF), kind `reflection`
    theorem prune_<model>_NNNNN : ∀ p : Fin 3 → ℝ,((a_lo:ℚ):ℝ)≤p 0 → p 0≤((a_hi:ℚ):ℝ) →
        ((b_lo:ℚ):ℝ)≤p 1 → p 1≤((b_hi:ℚ):ℝ) → p 1<p 0
    -- coincident integer models (order2, order3), kind `energy`;
    -- lo = ![a_lo,b_lo,t_lo], hi = ![a_hi,b_hi,t_hi] : Fin 3 → ℚ (literal vectors)
    theorem prune_<model>_NNNNN : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f,
        K.gap 0*Two.height μ=Two.ceiling μ*K.gap 1 → K.gap 0+K.gap 2=K.gap 1 →
        K.Capped (171/100) →
        ¬(∀ i,((lo i:ℚ):ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤((hi i:ℚ):ℝ))
    -- order2, kind `reflection`
    theorem prune_order2_NNNNN : ∀ p : Fin 3 → ℝ,
        (∀ i,((lo i:ℚ):ℝ)≤p i ∧ p i≤((hi i:ℚ):ℝ)) → p 1<p 0
    -- ninth model, kinds `central-energy`, `radial`, `two-point`;
    -- lo = ![a_lo,b_lo,u_lo,t_lo], hi = ![a_hi,b_hi,u_hi,t_hi] : Fin 4 → ℚ
    theorem prune_coincident4_NNNNN : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f,
        K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) →
        ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))
    -- ninth model, kind `weighted-two-point` (indices 01141..01144): one extra named hypothesis
    theorem prune_coincident4_NNNNN : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f,
        K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) → WeightedExclusion K →
        ¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))

Reflection boxes carry no analytic content: only `b<a` on the box (`b_hi<a_lo`); the
assembly handles them by reversal.

## The one remaining named hypothesis (weighted two-point boxes)

Stream `w2` has built `PeakWeighted.weighted_box_exclusion` (tex 531) modulo its own named
proposition `PeakWeighted.WeightedTailBound` (`lean/Erdos513/PeakWeightedBound.lean`, the bound
`B_w` of `eq:weighted`; still unproved there at 07:40 CET). So:
- cover interface: the four theorems `PeakPrune.Cover.prune_coincident4_01141..01144` take
  `(hW : PeakWeighted.WeightedTailBound)` as their first argument;
- general shape: `PeakPrune.Box.prune_coincident4_01141..01144` take `WeightedExclusion K`,
  i.e. `PeakRadial.y K≤(72/100)^8 → PeakRadial.β K≤(87/100)^8 → 25*K.gap 0≤2*K.gap 1 → False`,
  which `PeakPrune.weightedExclusion_of_tailBound hW hf K hsum hC hcap` provides.
Once `w2` proves `theorem … : PeakWeighted.WeightedTailBound`, all 734 boxes are unconditional.

## Differences from the audit `check_s_prune` (all on the safe side, all proved)

- `central-energy`: same arithmetic (`va`, `vb` = largest multiples of `2^-42` below the real
  powers; exponent denominators at most 25), checked through
  `SurrogateS9Powers.powerCheck … va 1`; least margin `va+vb-T ≈ 0.00377`.
- `radial`, `two-point`, `weighted-two-point`: the audit recomputes `B` at the box ceilings;
  here only the paper's ceiling conditions are tested (`max≤.19` or `min≤.15, max≤.23`;
  `a≤.65, b≤.87`; `a≤.72, b≤.87, u≤.08`) and the fixed exclusions of `w1` are applied by
  monotonicity (`PeakRadial.two_point_bound_ceil`).
- `energy`: identical test `a_lo^{2r}+b_lo^{2s₁}>T`; least margins 0.0099 (order2), 0.01
  (apMiddleF), 0.0105 (order3).

## Regenerating

    python3 -u scripts/certificates/PeakPrune_generate.py          # check only (734 accepted)
    python3 -u scripts/certificates/PeakPrune_generate.py --emit   # rewrite Lean + manifests
    scripts/remote/build Erdos513.PeakPruneAxioms                  # general-shape set (17 modules)
    scripts/remote/build Erdos513.PeakPruneCoverAxioms             # cover-interface set, the eight `Prunes`

## Not done

- `PeakWeighted.WeightedTailBound` is not proved (stream `w2`); 4 boxes of the ninth model are
  conditional on it (explicit argument `hW`).
- Ninth model: there is no cover module yet, so no `Prunes`-style aggregate for it; only the
  412 per-box theorems in the `excluded9_of_prune` shape are delivered.
- The general-shape set `PeakPrune.Box.*` duplicates the kernel checks of the cover-interface
  set (both are small); it was not removed because it was already listed as STABLE.

## Log

- 02:46 read briefs and templates (cut off by a usage limit shortly after).
- 07:22 resumed; notes created with the intended statements.
- 07:30 `PeakPruneEnergy` built; 07:31 `PeakPruneTests` built (one fix: `Rat.cast_le` +
  `push_cast` instead of `exact_mod_cast` for `q ≤ 65/100`).
- 07:33 generator written, 734 boxes accepted by the mirror; all 17 general-shape modules and
  `PeakPruneAxioms` built.
- 07:35 coordinator: interface fixed by `PeakCover.lean`. 07:39 `PeakPruneCover` built;
  07:40 15 cover-interface modules built; 07:41 `PeakPrunePrunes` (the eight `Prunes`) and
  `PeakPruneCoverAxioms` built.
