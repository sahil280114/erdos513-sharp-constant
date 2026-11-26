# Stream `snum` — kernel-checked corner certificates for Table S

Brief: `notes/push_20261125/briefs/snum.md`. Prefixes: `SurrogateSNat` (Lean),
`scripts/certificates/generate_s_corners_nat.py`, `data/s_corners/`.
Last update: 2026-11-26 02:50 CET (second agent). Status: items 1-4 DONE; all 704 certificate
modules generated but NOT built (only the 16 smoke certificates are kernel-checked). The
coordinator starts the batch. Current state is in the appended log at the end of this file.
Nothing below is proved until its module is listed under "Built on the VM".

## Naming decision (deviation from the brief, on purpose)

The brief names item 2 `Certificates/SurrogateSCornerNat.lean`, but the
ownership rule only lets this stream create files starting with
`SurrogateSNat`. I therefore use `Certificates/SurrogateSNatCorner.lean`.

## Built on the VM

### 1. `lean/Erdos513/SurrogateSNatBounds.lean` — STABLE (do not edit)

`[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-213444-48856.log lines=729`
(`✔ [3803/3803] Built Erdos513.SurrogateSNatBounds (2.5s)`, no warnings, no
`sorry`, no axioms beyond the imports). Imports `SurrogateNatBounds` and
`SurrogateSModels`. Namespace `Erdos513.SurrogateSNatBounds`; `E i` is the
component energy `energyNat (z i)`; coordinate 0 is the AP middle / star centre.

    theorem totalEnergy_three (z : Fin 3 → GI) :
        totalEnergy z=((energyNat (z 0)+energyNat (z 1)+energyNat (z 2):ℕ):ℤ)
    theorem graphSum_complete (z : Fin 3 → GI) :
        graphSum SurrogateSModels.Three.mask z=
          ((2*(energyNat (z 0)*energyNat (z 1)+energyNat (z 0)*energyNat (z 2)+
            energyNat (z 1)*energyNat (z 2)):ℕ):ℤ)
    theorem graphSum_star (z : Fin 3 → GI) :
        graphSum SurrogateSModels.Three.starMask z=
          ((2*(energyNat (z 0)*(energyNat (z 1)+energyNat (z 2))):ℕ):ℤ)

    -- Euclidean, three components
    theorem euclidean_le_of_sq3 (z : Fin 3 → GI) (R : ℕ)
        (h : energyNat (z 0)+energyNat (z 1)+energyNat (z 2)≤R*R) :
        euclidean (fun i => (z i).toC)≤(R:ℝ)
    def rootNat3 (E : Fin 3 → ℕ) : ℕ := sqrtFast (E 0+E 1+E 2)
    theorem euclidean_le_rootNat3 (z : Fin 3 → GI) :
        euclidean (fun i => (z i).toC)≤((rootNat3 (fun i => energyNat (z i)):ℕ):ℝ)

    -- AP, coordinate 0 the middle (mirror of `apBound` / `apCheck_sound`)
    theorem cast_tsub_max (a b u : ℕ) : ((a+b-2*u:ℕ):ℤ)=max 0 ((a:ℤ)+(b:ℤ)-2*(u:ℤ))
    def apNat (E : Fin 3 → ℕ) : ℕ :=
      let S := E 0+E 1+E 2
      let P := E 1*E 2
      let R := sqrtFast S
      let U := sqrtFast P
      let F := 16*S^2
      let L := 4*P+E 0*(E 1+E 2-2*U)
      let B := (R*(F-L)+F-1)/F
      if 0<F ∧ L≤F ∧ S≤R^2 ∧ P≤U^2 ∧ R*(F-L)≤F*B then B else R
    theorem apCheck_of_nat (z : Fin 3 → GI) (R L U F B : ℕ) ... :
        apCheck z (R:ℤ) (L:ℤ) (U:ℤ) (F:ℤ) (B:ℤ)=true
    theorem apNat_sound (z : Fin 3 → GI) :
        complexAP (fun i => (z i).toC)≤((apNat (fun i => energyNat (z i)):ℕ):ℝ)

    -- graph norms, three components (mirror of `graphBound` / `graphCheck_sound`)
    def correctedNat (num den S G : ℕ) : ℕ :=
      let R := sqrtFast S
      let F := 2*den*S^2
      let L := num*G
      let B := (R*(F-L)+F-1)/F
      if 0<den ∧ 0<F ∧ L≤F ∧ S≤R^2 ∧ R*(F-L)≤F*B then B else R
    theorem graphCheck_of_nat3 (mask : Fin 3 → Fin 3 → Bool) (z : Fin 3 → GI)
        (num den G R L F B : ℕ) (hG : graphSum mask z=((G:ℕ):ℤ)) ... :
        graphCheck mask (num:ℤ) (den:ℤ) z (R:ℤ) (L:ℤ) (F:ℤ) (B:ℤ)=true
    theorem correctedNat_sound (mask : Fin 3 → Fin 3 → Bool) (num den G : ℕ) (z : Fin 3 → GI)
        (hk : admissible (kernel mask)) (hG : graphSum mask z=((G:ℕ):ℤ)) :
        complexSurrogate (kernel mask) ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
          ((correctedNat num den (energyNat (z 0)+energyNat (z 1)+energyNat (z 2)) G:ℕ):ℝ)
    def completeNat3 (num den : ℕ) (E : Fin 3 → ℕ) : ℕ :=
      correctedNat num den (E 0+E 1+E 2) (2*(E 0*E 1+E 0*E 2+E 1*E 2))
    theorem completeNat3_sound (num den : ℕ) (z : Fin 3 → GI) :
        complexSurrogate completeKernel ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
          ((completeNat3 num den (fun i => energyNat (z i)):ℕ):ℝ)
    def starNat (num den : ℕ) (E : Fin 3 → ℕ) : ℕ :=
      correctedNat num den (E 0+E 1+E 2) (2*(E 0*(E 1+E 2)))
    theorem starNat_sound (num den : ℕ) (z : Fin 3 → GI) :
        complexSurrogate starKernel ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
          ((starNat num den (fun i => energyNat (z i)):ℕ):ℝ)

    -- model level
    def Three.natBound : SurrogateSModels.Three.Model → (Fin 3 → ℕ) → ℕ
      | .euclidean => rootNat3 | .apMiddleF => apNat | .apMiddleH => apNat
      | .allPairs => completeNat3 21 125 | .twoEdgesF => starNat 1 5 | .twoEdgesG => starNat 1 5
    theorem Three.natBound_sound (m : SurrogateSModels.Three.Model) (z : Fin 3 → GI) :
        (SurrogateSModels.Three.sampleNorm m).complex (fun i => (z i).toC)≤
          ((Three.natBound m (fun i => energyNat (z i)):ℕ):ℝ)
    def Two.natBound (m : SurrogateSModels.Two.Model) : (Fin 2 → ℕ) → ℕ :=
      SurrogateNatBounds.natBound (SurrogateSModels.Two.normModel m)
    theorem Two.natBound_sound (m : SurrogateSModels.Two.Model) (z : Fin 2 → GI) :
        (SurrogateSModels.Two.sampleNorm m).complex (fun i => (z i).toC)≤
          ((Two.natBound m (fun i => energyNat (z i)):ℕ):ℝ)

Two components, norm level: nothing new was needed. `SurrogateNatBounds.rootNat`
/ `euclidean_le_rootNat` (Euclidean) and `SurrogateNatBounds.graphNat num den` /
`graphNat_sound num den z` (complete graph, any weight, in particular 1/5 and
1/4) already cover them.

## Planned (not built yet)

### 2. `lean/Erdos513/Certificates/SurrogateSNatCorner.lean`

`NatData` analogue, one structure per shape, cap `171/100`, grid 512, 19 modes:

    structure Three.NatData (m : Three.Model) (raw : Three.Raw) (p : Fin 3 → ℚ)
    def Three.NatData.lower : ℚ
    theorem Three.NatData.margin_lower (d : Three.NatData m raw p) :
        (d.lower:ℝ)≤Three.margin m raw (fun i => (p i:ℝ))
    structure Two.NatData (m : Two.Model) (raw : Two.Raw) (p : Fin 3 → ℚ)
    theorem Two.NatData.margin_lower (d : Two.NatData m raw p) :
        (d.lower:ℝ)≤Two.margin m raw (fun i => (p i:ℝ))

Three-component certificates use `p = ![a,b,0]` (the third coordinate is
ignored by those models: `SurrogateSModels.Three.margin_congr`).

### 3. Generator and manifests

`scripts/certificates/generate_s_corners_nat.py`; manifests
`data/s_corners/<tag>.json`; certificate modules
`Certificates/SurrogateSNat_<tag>_<nnnnn>.lean` (eight certificates each);
import lists `Certificates/SurrogateSNatAll_<tag>.lean`.
Tags: `euclidean, apMiddleF, apMiddleH, allPairs, twoEdgesF, twoEdgesG,
order2, order3`.

## Not done / open (predecessor's entry, superseded by the appended log below)

Items 2, 3, 4.

---

# Second agent (from 2026-11-26 02:25 CET) — appended log

## Built on the VM (continued)

### 2. `lean/Erdos513/Certificates/SurrogateSNatCorner.lean` (199 lines) — STABLE (do not edit), no warnings

`[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-023018-7156.log lines=729`
(`✔ [3807/3807] Built Erdos513.Certificates.SurrogateSNatCorner (2.4s)`). No `sorry`,
no axioms. Verbatim port of `Certificates/SurrogateDCornerNat.lean`, cap `171/100`, 512 grid,
19 modes, coefficient scale `2^40`, root/phase allowance `1/2^37`. Imports
`Certificates.SurrogateDCornerFast`, `Certificates.SurrogateRootRows`, `SurrogateSNatBounds`.
Namespace `Erdos513.Certificates.SurrogateSNatCorner`, sub-namespaces `Three` and `Two`
(`Three` opens `SurrogateSModels.Three`, `Two` opens `SurrogateSModels.Two`):

    namespace Three
    def roundedOf (coeffs : Fin 3 → Fin 3 → List GI) (k : Fin 3) (i : Fin 3) (n : Fin 19) : GI
    def roundError (m : Model) (raw : Raw) (p : Fin 3 → ℚ) (ph : QPoint)
        (rounded : Fin 3 → Fin 3 → Fin 19 → GI) (k : Fin 3) : ℚ
    def intBound (m : Model) (z : Fin 3 → GI) : ℤ
    theorem intBound_sound (m : Model) (z : Fin 3 → GI) :
        (sampleNorm m).complex (fun i => (z i).toC)≤(intBound m z:ℝ)
    structure NatData (m : Model) (raw : Raw) (p : Fin 3 → ℚ) where
      coeffs : Fin 3 → Fin 3 → List GI
      ph : QPoint
      shifts : Fin 3 → Fin 3 → ℤ
      moments : Fin 3 → ℚ
      totals : Fin 3 → ℕ
      uppers : Fin 3 → ℚ
      coeffs_ok : ∀ k i,List.ofFn (roundedOf coeffs k i)=coeffs k i
      digits_ok : ∀ k i,∀ x∈coeffDigits (coeffs k i),x≤2^64
      phase_degree : 2*|(piApprox*p 2).num|≤(49:ℤ)*(piApprox*p 2).den
      phase_exact : phasePoint 40 48 (p 2)=ph
      phase_error : phaseError 40 48 (p 2)≤1/2^37
      moment_checks : ∀ k,0≤moments k ∧
        rationalMoment (fun i n => point 40 (roundedOf coeffs k i n)) (shifts k)≤(moments k)^2
      sum_checks : ∀ k,natTotal SurrogateRootRows.rows (SurrogateSNatBounds.Three.natBound m)
        (fun i => packL (coeffDigits (coeffs k i)))≤totals k
      upper_checks : ∀ k,fastUpper (J:=512) 40 (roundedOf coeffs k) ((totals k:ℕ):ℤ)
        (1/2^37) (moments k)≤uppers k
    def NatData.lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p) : ℚ :=
      numeratorQ (columns m) (p 0) (p 1) (rawPoints raw)-
        (171/100:ℚ)*∑ k,(d.uppers k+roundError m raw p d.ph (roundedOf d.coeffs) k)
    theorem NatData.sample_total {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p)
        (k : Fin 3) :
        sampleSum (roundedOf d.coeffs k) SurrogateRoots512.roots (intBound m)≤((d.totals k:ℕ):ℤ)
    theorem NatData.margin_lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p) :
        (d.lower:ℝ)≤margin m raw (fun i => (p i:ℝ))          -- SurrogateSModels.Three.margin
    end Three

    namespace Two      -- identical, with `Fin 2` components; `roundedOf` is
                       -- `SurrogateDCornerFast.roundedOf`; bound `SurrogateSNatBounds.Two.natBound m`
    def roundError (m : Model) (raw : Raw) (p : Fin 3 → ℚ) (ph : QPoint)
        (rounded : Fin 3 → Fin 2 → Fin 19 → GI) (k : Fin 3) : ℚ
    def intBound (m : Model) (z : Fin 2 → GI) : ℤ
    theorem intBound_sound (m : Model) (z : Fin 2 → GI) :
        (sampleNorm m).complex (fun i => (z i).toC)≤(intBound m z:ℝ)
    structure NatData (m : Model) (raw : Raw) (p : Fin 3 → ℚ)   -- same fields, `Fin 2` components
    def NatData.lower ... : ℚ        -- same formula, cap 171/100
    theorem NatData.sample_total ...
    theorem NatData.margin_lower {m : Model} {raw : Raw} {p : Fin 3 → ℚ} (d : NatData m raw p) :
        (d.lower:ℝ)≤margin m raw (fun i => (p i:ℝ))          -- SurrogateSModels.Two.margin
    end Two

The three-component structure keeps the phase fields of Table D unchanged (no column
carries a phase there; certificates use `p 2 = 0` and `ph = (1,0)`).

### 3. Generator, shared rows, manifests

`scripts/certificates/generate_s_corners_nat.py` (368 lines, stdlib only, `python3 -u`; reuses the
validated helpers of `generate_d_corners_fast.py` / `generate_d_corners_nat.py`: `phase`,
`exponents`, `sqrt_fast`, `pack`, `load_roots`). Source data
`references/original/source/anc/S-peaks.json`. It is an exact Python mirror of
`Three.natBound` / `Two.natBound`, `columns`, the rounding at scale `2^40` and `NatData.lower`.

    python3 -u scripts/certificates/generate_s_corners_nat.py --model Euclidean --limit 2   # smoke module only
    python3 -u scripts/certificates/generate_s_corners_nat.py --model Euclidean --all       # everything for one model
    models: Euclidean AP-middle-F AP-middle-H All-pairs Two-edges-F Two-edges-G Coincident-2 Coincident-3
    (all eight with --all take about 45 s in total when run in parallel)

Generated files (all under `lean/Erdos513/Certificates/`, tags `euclidean, apMiddleF,
apMiddleH, allPairs, twoEdgesF, twoEdgesG, order2, order3`):

- `SurrogateSNatRows_<tag>.lean` — ADDITION to the Table D layout: every raw row used by a
  comparison box, defined once: `rowTensor<id:05d>` and `row<id:05d> : Raw`
  (`fun k v => rowTensor<id> k v.1 v.2`). Reason: stream `sbox` checks a box with ONE raw row
  `r` for all corners, so all corner theorems of a box must mention the same constant.
  Imports only `SurrogateSModels`. BUILT (see below).
- `SurrogateSNat_<tag>_<nnnnn>.lean` — eight certificates per module, in first-use (box) order.
- `SurrogateSNatAll_<tag>.lean` — the import list of the model.
- `data/s_corners/<tag>.json` — manifest.

Interface of a certificate with key `K = R<row:05d>c<j:03d>` (`j` = index of the distinct point
within that row), in namespace `Erdos513.Certificates.SurrogateSNat.<tag>`:

    def pK : Fin 3 → ℚ := ![a,b,t]            -- t = 0 for the six three-component models
    def certificateK : NatData .<tag> row<row> pK
    theorem literalK : (floor:ℚ)≤certificateK.lower
    theorem marginK : ((floor:ℚ):ℝ)≤margin .<tag> row<row> (fun i => (pK i:ℝ))
      -- margin = SurrogateSModels.Three.margin (six models) or SurrogateSModels.Two.margin

Manifest fields: `model, tag, prefix, shape ("Three"/"Two"), namespace, import_list,
rows_module, rows` (used row ids), `modules`, `certificates` (key → `module, floor` (exact
rational string, the certified bound floored to 1e-12), `row, point` (three strings), `raw`
(= `row<id>`), `p` (= `pK`), `theorem` (= `marginK`)), `boxes` (box index in the JSON `boxes`
list → corner keys), `failures` (empty for all eight models).
Corner order in `boxes`: corner `v` takes the upper endpoint of coordinate `i` when bit
`dim-1-i` of `v` is set, i.e. `v = 2*v0+v1` for the four corners of an `(a,b)` box and
`v = 4*v0+2*v1+v2` for the eight corners of an `(a,b,t)` box — the order of `sbox`'s
`Three.boxCheck4` / `Two.boxCheck8`. Identical (row, point) pairs are deduplicated, so a
certificate can be shared by several boxes.

Counts (equal to the independent audit, asserted by the generator):

| JSON model | tag | comparison boxes | rows | certificates | modules |
|---|---|---|---|---|---|
| Euclidean | euclidean | 97 | 61 | 316 | 40 |
| AP-middle-F | apMiddleF | 83 | 34 | 232 | 29 |
| AP-middle-H | apMiddleH | 77 | 37 | 228 | 29 |
| All-pairs | allPairs | 48 | 23 | 141 | 18 |
| Two-edges-F | twoEdgesF | 48 | 23 | 141 | 18 |
| Two-edges-G | twoEdgesG | 79 | 45 | 247 | 31 |
| Coincident-2 | order2 | 329 | 230 | 2,232 | 279 |
| Coincident-3 | order3 | 312 | 207 | 2,078 | 260 |
| total | | 1,073 | 660 | 5,615 | 704 |

Import-list modules for the batch (plus 8 row modules, already built):

    Erdos513.Certificates.SurrogateSNatAll_euclidean   Erdos513.Certificates.SurrogateSNatAll_apMiddleF
    Erdos513.Certificates.SurrogateSNatAll_apMiddleH   Erdos513.Certificates.SurrogateSNatAll_allPairs
    Erdos513.Certificates.SurrogateSNatAll_twoEdgesF   Erdos513.Certificates.SurrogateSNatAll_twoEdgesG
    Erdos513.Certificates.SurrogateSNatAll_order2      Erdos513.Certificates.SurrogateSNatAll_order3

Proposer-side checks (Python only, not Lean): all 5,615 proposed margins are positive; the
smallest floors are euclidean 1.361e-3, apMiddleF 3.852e-4, apMiddleH 9.233e-4, allPairs
2.535e-3, twoEdgesF 5.262e-3, twoEdgesG 5.443e-3, order2 4.893e-3, order3 1.417e-2. Against the
audit's interpolation loss (`check_s_peaks_exact.interpolation`, the per-coordinate form) every
one of the 1,073 boxes has `min corner floor − loss > 0`; the per-model minima are
4.92e-5 (box 48), 7.81e-7 (box 63), 3.30e-4 (44), 1.90e-3 (77), 4.60e-3 (77), 1.05e-3 (19),
6.49e-4 (233), 1.60e-3 (317) — the same worst boxes as the audit and at least the audit's slack.

### 4. Smoke test (two certificates per model) — all 16 accepted by the kernel

Row modules + smoke modules: `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-023835-12401.log lines=744`
(first layout, raw tensors inside the modules, also accepted:
`[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-023432-9763.log lines=736`).
Structure + row modules after the full generation:
`[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-024352-16372.log lines=728`.
Row module build times: allPairs 7.8 s, twoEdgesF 7.8 s, apMiddleF 11 s, apMiddleH 11 s,
twoEdgesG 13 s, euclidean 17 s, order3 46 s, order2 51 s (one-off).

Per-module cost, measured on the idle VM with `/usr/bin/time -v lake env lean <module>` (whole
`lean` process: imports, elaboration and all kernel `decide`s; two certificates per module).
Imports alone: 2.54 s, 4.02 GB RSS (memory-mapped `.olean`s).

| tag | certificates checked | module wall | per certificate = (wall − 2.54)/2 | peak RSS |
|---|---|---|---|---|
| euclidean | R00003c000, R00003c001 | 12.52 s | 5.0 s | 4.47 GB |
| apMiddleF | R00004c000, R00004c001 | 19.25 s | 8.4 s | 4.77 GB |
| apMiddleH | R00002c000, R00002c001 | 18.21 s | 7.8 s | 4.78 GB |
| allPairs | R00002c000, R00002c001 | 14.20 s | 5.8 s | 4.55 GB |
| twoEdgesF | R00002c000, R00002c001 | 14.09 s | 5.8 s | 4.55 GB |
| twoEdgesG | R00003c000, R00003c001 | 14.02 s | 5.7 s | 4.55 GB |
| order2 | R00153c000 (the point (0,0,0)), R00153c001 | 10.63 s | 4.0 s | 4.40 GB |
| order3 | R00056c000, R00056c001 | 12.06 s | 4.8 s | 4.49 GB |

Extrapolated full batch: about 27,300 s of certificate work plus 704 × 2.5 s of imports, i.e.
roughly 8 core-hours (about 16 minutes if all 32 cores are free). Memory with eight
certificates per module was not measured.

## Decisions another stream must know

- File naming: `Certificates/SurrogateSNatCorner.lean` (not `SurrogateSCornerNat.lean`), see top.
- Corner theorems are stated for the shared constant `row<id>`, not a per-certificate raw.
- The module `SurrogateSNat_<tag>_00000` of every model was built on the VM in its
  two-certificate smoke form; the generated file now has eight certificates, so the VM
  `.olean` is stale and the batch rebuilds it. Nothing imports the certificate modules yet.
- All generated sources and the manifests are already pushed to the VM (`~/erdos513`).

## Not done / open (second agent)

- The full batch is NOT built: 5,599 of the 5,615 certificates have only been proposed by the
  Python mirror. No Lean failure is expected (16/16 accepted, the mirror is exact), but none is
  excluded until the kernel has checked them.
- Kernel-only time was not separated from elaboration; memory at eight certificates per module
  was not measured.
- Ninth model (coincident order ≥ 4): out of scope of this stream.
