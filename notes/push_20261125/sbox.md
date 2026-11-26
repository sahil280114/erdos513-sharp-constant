# Stream `sbox` — box interpolation for Table S (fixed raw row per box)

Prefix `SurrogateSBox`. Briefs: `notes/push_20261125/briefs/sbox_b.md`, `briefs/sbox.md`.
Last update: 2026-11-26 07:45 CET. Status: **Part 1 and Part 2 DONE, built, tested, STABLE.**

## Part 1 — files (all built on the VM; STABLE, do not edit)

| File | Lines | Build |
|---|---|---|
| `lean/Erdos513/SurrogateSBox.lean` (generic theorem) | 325 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-023542-10628.log lines=788` |
| `lean/Erdos513/SurrogateSBoxCheck.lean` (the two Boolean checks) | 229 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-023903-12676.log lines=788` |
| `lean/Erdos513/Certificates/SurrogateSBoxTest.lean` (generated test) | 132 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-024136-14462.log lines=824` |
| `scripts/certificates/SurrogateSBox_test_box.py` (generator, stdlib only) | – | – |

No warnings in the three modules. `#print axioms` of `box_margin_lower`,
`Three.boxCheck_margin4`, `Three.boxCheck_sound4`, `Two.boxCheck_margin8`,
`Two.boxCheck_sound8`: `[propext, Classical.choice, Quot.sound]` only.

## Delivered signatures (exact)

Namespace `Erdos513.SurrogateSBox`. `Model`, `Raw`, `Index`, `margin`,
`complexMargin`, `columns`, `sampleNorm` are those of `SurrogateSModels.Three`
resp. `SurrogateSModels.Two`; `GI = Certificates.IntervalKernel.GI`;
`Corner`, `corner`, `cornerQ`, `upperRoot`, `columnErrorQ`, `numErrorQ` are the
STABLE ones of `SurrogateBox`.

### Generic (`SurrogateSBox.lean`), `{ι : Type*} [Fintype ι] {M : ℕ}`

    def magQ (z : GI) : ℚ := if z.im=0 then (iabs z.re:ℚ)/2^30 else upperRoot ((gnorm2 z:ℚ)/2^60)
    def reQ (z : GI) : ℚ := (iabs z.re:ℚ)/2^30
    def coefErr (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ) (row : Fin 3 → ι × Fin M → GI)
        (k : Fin 3) (col : ι × Fin M) : ℚ :=
      ∑ i,columnErrorQ (cs col) lo hi (fun j => magQ (row j col)) (fun _ _ => 0) i k
    def numErr (cs) (lo hi) (row) (col : ι × Fin M) : ℚ :=
      ∑ i,numErrorQ (cs col) lo hi (fun j => reQ (row j col)) (fun _ _ => 0) i
    def allowance (cs : ι × Fin M → Column) (C : ℚ) (lo hi : Fin 3 → ℚ)
        (row : Fin 3 → ι × Fin M → GI) : ℚ :=
      (∑ a : ι,∑ n : Fin M,numErr cs lo hi row (a,n))+
        C*∑ k : Fin 3,upperRoot (∑ a : ι,∑ n : Fin M,(coefErr cs lo hi row k (a,n))^2)
    def rawV (row : Fin 3 → ι × Fin M → GI) : Fin 3 → ι × Fin M → ℂ :=
      fun k v => pointValue (SurrogateIntegerQuadrature.point 30 (row k v))
    def marginC (cs : ι × Fin M → Column) (F : MagnitudeNorm ι) (C : ℝ)
        (raw : Fin 3 → ι × Fin M → ℂ) (p : Fin 3 → ℝ) : ℝ :=
      numerator cs (p 0) (p 1) raw-C*∑ k,value F (coefficients cs (p 0) (p 1) (p 2) raw k)

    theorem box_margin_lower (cs : ι × Fin M → Column) (F : MagnitudeNorm ι) (C : ℚ)
        (hC : 0≤C) (lo hi : Fin 3 → ℚ) (row : Fin 3 → ι × Fin M → GI) (L : ℚ)
        (hbox : ∀ i,0≤lo i ∧ lo i≤hi i)
        (hL : ∀ v,(L:ℝ)≤marginC cs F (C:ℝ) (rawV row) (corner lo hi v))
        (p : Fin 3 → ℝ) (hp : ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) :
        (L:ℝ)-(allowance cs C lo hi row:ℝ)≤marginC cs F (C:ℝ) (rawV row) p
    theorem box_margin_pos … (hA : allowance cs C lo hi row<L) … :      -- same arguments + hA
        0<marginC cs F (C:ℝ) (rawV row) p

Also: `norm_le_magQ`, `abs_re_le_reQ`, `interp_const`, `allowance_eq`,
`unit_margin_lower`, `fN_defect_le`, `fC_defect_le`.

### Three components (`SurrogateSBoxCheck.lean`, namespace `SurrogateSBox.Three`)

Box in `(a,b)`: `lo hi : Fin 2 → ℚ`. Corner `k = 2*v0+v1` (`v_i = 1` the upper endpoint):
`p0=(lo 0,lo 1)`, `p1=(lo 0,hi 1)`, `p2=(hi 0,lo 1)`, `p3=(hi 0,hi 1)`; the third
coordinate of each `p_k` is NOT checked (any value; the corner certificates use `0`).

    def embed (x : Fin 2 → ℚ) : Fin 3 → ℚ := ![x 0,x 1,0]
    def boxCheck4 (m : Model) (lo hi : Fin 2 → ℚ) (r : Raw) (p0 p1 p2 p3 : Fin 3 → ℚ)
        (f0 f1 f2 f3 : ℚ) : Bool :=
      decide (p0 0=lo 0) && decide (p0 1=lo 1) && decide (p1 0=lo 0) && decide (p1 1=hi 1) &&
      decide (p2 0=hi 0) && decide (p2 1=lo 1) && decide (p3 0=hi 0) && decide (p3 1=hi 1) &&
      decide (0≤lo 0) && decide (lo 0≤hi 0) && decide (0≤lo 1) && decide (lo 1≤hi 1) &&
      decide (allowance (columns m) (171/100) (embed lo) (embed hi) r<min (min f0 f1) (min f2 f3))

    theorem boxCheck_sound4 (m : Model) (lo hi : Fin 2 → ℚ) (r : Raw)
        (p0 p1 p2 p3 : Fin 3 → ℚ) (f0 f1 f2 f3 : ℚ)
        (hcheck : boxCheck4 m lo hi r p0 p1 p2 p3 f0 f1 f2 f3=true)
        (h0 : (f0:ℝ)≤margin m r (fun i => (p0 i:ℝ)))
        (h1 : (f1:ℝ)≤margin m r (fun i => (p1 i:ℝ)))
        (h2 : (f2:ℝ)≤margin m r (fun i => (p2 i:ℝ)))
        (h3 : (f3:ℝ)≤margin m r (fun i => (p3 i:ℝ))) :
        ∀ p : Fin 3 → ℝ,(lo 0:ℝ)≤p 0 → p 0≤(hi 0:ℝ) → (lo 1:ℝ)≤p 1 → p 1≤(hi 1:ℝ) →
          ∃ raw : Fin 3 → Index → ℂ,0<complexMargin m raw p
    theorem boxCheck_margin4 …same arguments… :
        ∀ p : Fin 3 → ℝ,(lo 0:ℝ)≤p 0 → p 0≤(hi 0:ℝ) → (lo 1:ℝ)≤p 1 → p 1≤(hi 1:ℝ) → 0<margin m r p

### Coincident order 2 and 3 (`SurrogateSBoxCheck.lean`, namespace `SurrogateSBox.Two`)

Box in `(a,b,t)`: `lo hi : Fin 3 → ℚ`. Corner `k = 4*v0+2*v1+v2`, exactly as Table D;
all three coordinates of each `p_k` are checked (`SurrogateBox.pointEq`).

    def boxCheck8 (m : Model) (lo hi : Fin 3 → ℚ) (r : Raw)
        (p0 p1 p2 p3 p4 p5 p6 p7 : Fin 3 → ℚ) (f0 f1 f2 f3 f4 f5 f6 f7 : ℚ) : Bool :=
      pointEq p0 (cornerQ lo hi ![false,false,false]) && … && pointEq p7 (cornerQ lo hi ![true,true,true]) &&
      boxOrdered lo hi &&
      decide (allowance (columns m) (171/100) lo hi r<minOver (floors8 f0 f1 f2 f3 f4 f5 f6 f7) f0 corners)

    theorem boxCheck_sound8 (m : Model) (lo hi : Fin 3 → ℚ) (r : Raw)
        (p0 p1 p2 p3 p4 p5 p6 p7 : Fin 3 → ℚ) (f0 f1 f2 f3 f4 f5 f6 f7 : ℚ)
        (hcheck : boxCheck8 m lo hi r p0 p1 p2 p3 p4 p5 p6 p7 f0 f1 f2 f3 f4 f5 f6 f7=true)
        (h0 : (f0:ℝ)≤margin m r (fun i => (p0 i:ℝ))) … (h7 : (f7:ℝ)≤margin m r (fun i => (p7 i:ℝ))) :
        ∀ p : Fin 3 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
          ∃ raw : Fin 3 → Index → ℂ,0<complexMargin m raw p
    theorem boxCheck_margin8 …same arguments… :
        ∀ p : Fin 3 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) → 0<margin m r p

`boxOrdered lo hi` is `0≤lo i ≤ hi i` for `i=0,1,2`. The witness `raw` is the fixed
row itself (`fun k v => pointValue (rawPoints r k v)`).

Usage in a generated module (mirror of the Table D cover modules):

    SurrogateSBox.Three.boxCheck_sound4 .apMiddleF ![(9/25:ℚ),(23/50:ℚ)] ![(2/5:ℚ),(11/20:ℚ)]
      raw12 p0 p1 p2 p3 f0 f1 f2 f3 (by decide +kernel) margin0 margin1 margin2 margin3

## Decisions another stream must know

- **Allowance form (deviation from the brief's wording, on purpose; sound and
  never larger).** The check uses the combined-coordinate form
  `Σ_col Σ_i numErr + C₁·Σ_k upperRoot(Σ_col (Σ_i colErr_i)²)`, i.e. the paper's
  vertex-row formula with `D = 0` (tex: "Fixed rows are the special case D=0"),
  not the per-coordinate form `Σ_i w_i²/8·(D_{N,i}+C₁Σ_k√D_{k,i})` of eq. (interp)
  that `check_s_peaks_exact.py: interpolation` evaluates. By Minkowski the combined
  form is ≤ the per-coordinate form (up to root rounding `2^-50`), so every box
  the audit accepts passes here with at least the same slack. On the 1,073 real
  comparison boxes the ratio combined/per-coordinate is between 0.81 and 1.00.
  Reason: AP-middle-F table box 63 has slack 7.8e-7 under the per-coordinate form
  (floating corner margins) and 1.09e-5 under the combined form.
- Derivative factors are the audit's: `p(p-1)·a_hi^(p-2)·b_hi^q` (and the `b`
  analogue), `(22/7)²` for the phase column in `t`. Numerators use `|re|/2^30`
  (the audit uses `|z|`, which is larger for the complex coincident rows);
  coefficient magnitudes are exactly `|re|/2^30` for real entries and an upper
  root at scale `2^50` of `(re²+im²)/2^60` otherwise.
- `margin_floor_1e9` of `S-peaks.json` is the authors' floor of
  `min corner margin − interpolation loss`, NOT a corner floor. On the tightest
  boxes the loss exceeds it by orders of magnitude (AP-middle-F box 63: loss
  6.4e-4, floor 7.4e-7), so table floors cannot be used as corner floors. The
  test therefore uses made-up corner floors (floating corner margins − 1e-7).
- **Tight boxes the corner stream must hit** (smallest value over all comparison
  boxes of `floating min corner margin − Lean allowance`): Euclidean 1.2e-4 (box 99;
  box 52 1.4e-4, box 48 1.5e-4), AP-middle-F 1.09e-5 (box 63; next 6.3e-5 box 99),
  AP-middle-H 2.2e-4 (box 44), All-pairs 1.8e-3 (box 77), Two-edges-F 4.5e-3 (box 77),
  Two-edges-G 1.1e-3 (box 24), Coincident-2 1.1e-3 (box 233), Coincident-3 3.5e-3
  (box 295). No box has nonpositive slack. Corner floors must be within these
  distances of the true corner margins.

## Test (`Certificates/SurrogateSBoxTest.lean`) and kernel time

Generated by `python3 -u scripts/certificates/SurrogateSBox_test_box.py`
(`--scan` scans all boxes against floating corner margins; `--no-value` drops the
exact-value theorems). For each of the eight models the comparison box with the
smallest published `margin_floor_1e9`: Euclidean 48, AP-middle-F 63, AP-middle-H 44,
All-pairs 77, Two-edges-F 77, Two-edges-G 19, Coincident-2 200, Coincident-3 295.
Each box has two `decide +kernel` theorems: `box_<tag>` (`boxCheck4`/`boxCheck8 … = true`)
and `allowance_<tag>` (the Lean allowance EQUALS the rational computed by the
generator's `allowance` function, so that function is an exact mirror).
All 16 pass. Kernel time (`type checking`, profiler, `Elab.async false`):

- `Three.boxCheck4`: 0.98–1.00 s per box (six models: 998, 992, 991, 1000, 981, 996 ms).
- `Two.boxCheck8`: 0.74 s per box (738, 743 ms).
- exact-value theorems: the same (0.97–1.0 s and 0.73 s).

Raw rows in the test: `def tensor_<tag> : Fin 3 → Fin 3 → Fin 19 → GI := ![![![…]]]`
(`Fin 2` for the coincident models) and `def raw_<tag> : Raw := fun k v => tensor_<tag> k v.1 v.2`,
the Table D representation.

## Mathematical route (for a successor)

Fixed row, so no raw interpolation is needed: `fN s`, `fC k s` are the actual
numerator / coefficient vector at `point lo hi s`. The STABLE generic-column
lemmas `SurrogateBox.column_defect_le` and `numerator_column_defect_le` are
applied with the constant corner family `R l := fun _ => rawV row l col`
(`interp_const`), `M := magQ`/`reQ`, `D := 0`. Then exactly the route of
`SurrogateBox.lean`: `norm_remainder_le` per coefficient, Euclidean norm,
`upperRoot_spec`, `value_sub_le_norm`, `interpolant_margin_lower`.
The three-component models use the degenerate third coordinate `[0,0]`
(`embed`) and `Three.margin_congr`.

## Part 2 — ninth model (coincident order ≥ 4) — DONE, built, tested end to end, STABLE

No open hypothesis: `FactorDefect` is PROVED (`factorDefect`), so `boxCheck_sound16`
has exactly the corner-certificate hypotheses. `#print axioms` of `factorDefect`,
`box_margin_lower9`, `boxCheck_margin16`, `boxCheck_sound16` and of the end-to-end
theorem `Certificates.SurrogateSBox9Sound.box01533`: `[propext, Classical.choice, Quot.sound]`.

| File (all STABLE, do not edit) | Lines | Build |
|---|---|---|
| `lean/Erdos513/SurrogateSBoxRoots.lean` | 198 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-072458-66584.log lines=722` |
| `lean/Erdos513/SurrogateSBox9Allowance.lean` | 127 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-072647-67706.log lines=790` |
| `lean/Erdos513/SurrogateSBox9.lean` | 453 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073225-71332.log lines=808` |
| `lean/Erdos513/SurrogateSBox9Check.lean` | 139 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073309-71952.log lines=809` |
| `lean/Erdos513/SurrogateSBox9Factor.lean` | 425 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-074049-77233.log lines=812` |
| `lean/Erdos513/Certificates/SurrogateSBox9Test.lean` (generated) | 48 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-072808-68512.log lines=812` |
| `lean/Erdos513/Certificates/SurrogateSBox9Sound.lean` (generated) | 28 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-074114-77592.log lines=837` |
| `scripts/certificates/SurrogateSBox9_test_box.py` (stdlib only) | 341 | – |

### Delivered signatures (namespace `Erdos513.SurrogateSBox9`; import `Erdos513.SurrogateSBox9Factor`)

`Raw`, `Index`, `margin9`, `complexMargin9` are those of `SurrogateS9Model`. Box
`lo hi : Fin 4 → ℚ` in the order `(a,b,u,t)`. Corner `k = 8*v0+4*v1+2*v2+v3`
(`v_i = 1` the upper endpoint of coordinate `i`), i.e. the `(a,b,u,t)` product order
with `t` fastest — exactly the `corners` list of `data/s9_corners/coincident4.json`.

    def allowance9 (lo hi : Fin 4 → ℚ) (row : Raw) : ℚ
    def boxOK (lo hi : Fin 4 → ℚ) : Bool :=      -- 0<lo 0≤hi 0≤1, 0<lo 1≤hi 1≤1, 0≤lo 2≤hi 2≤1, lo 3≤hi 3
    def boxCheck16 (lo hi : Fin 4 → ℚ) (r : Raw)
        (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Fin 4 → ℚ)
        (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : ℚ) : Bool :=
      pointEq4 p0 (cornerQ4 lo hi ![false,false,false,false]) && … &&
      pointEq4 p15 (cornerQ4 lo hi ![true,true,true,true]) && boxOK lo hi &&
      decide (allowance9 lo hi r<minL f0 [f0,f1,…,f15])

    theorem boxCheck_sound16 (lo hi : Fin 4 → ℚ) (r : Raw)
        (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Fin 4 → ℚ)
        (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : ℚ)
        (hcheck : boxCheck16 lo hi r p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
          f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15=true)
        (h0 : (f0:ℝ)≤margin9 r (fun i => (p0 i:ℝ))) … (h15 : (f15:ℝ)≤margin9 r (fun i => (p15 i:ℝ))) :
        ∀ p : Fin 4 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
          ∃ raw : Fin 3 → Index → ℂ,0<complexMargin9 raw p
    theorem boxCheck_margin16 …same arguments… :
        ∀ p : Fin 4 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) → 0<margin9 r p

    theorem box_margin_lower9 (lo hi : Fin 4 → ℚ) (row : Raw) (L : ℚ) (hbox : boxOK lo hi=true)
        (hF : FactorDefect lo hi) (hL : ∀ v,(L:ℝ)≤margin9 row (corner4 lo hi v))
        (p : Fin 4 → ℝ) (hp : ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) :
        (L:ℝ)-(allowance9 lo hi row:ℝ)≤margin9 row p
    theorem factorDefect {lo hi : Fin 4 → ℚ} (hbox : boxOK lo hi=true) : FactorDefect lo hi

(`SurrogateSBox9Check.lean` also keeps `boxCheck_margin16_of` / `boxCheck_sound16_of`, the
same statements with the extra explicit hypothesis `hF : FactorDefect lo hi`; they are
superseded by the two theorems above.)

Usage in a generated module (this exact shape builds, see `SurrogateSBox9Sound.lean`):

    open Certificates.SurrogateS9Nat Certificates.SurrogateS9Rows
    theorem box01533 : ∀ p : Fin 4 → ℝ,(∀ i,((![…] : Fin 4 → ℚ) i:ℝ)≤p i ∧ p i≤((![…] : Fin 4 → ℚ) i:ℝ)) →
        ∃ raw : Fin 3 → SurrogateS9Model.Index → ℂ,0<SurrogateS9Model.complexMargin9 raw p :=
      SurrogateSBox9.boxCheck_sound16 ![lo…] ![hi…] raw883 p13239 … p13261 (f0:ℚ) … (f15:ℚ)
        (by decide +kernel) margin13239 … margin13261

### The allowance (what the kernel computes)

Combined-coordinate form, cap `171/100`, as in Part 1, with the audit's `factor_bounds`:
for a factor `a^(p+p'u)·b^(q+q'u)` and exponent endpoints `p0≤p1`, `q0≤q1` over `[u_lo,u_hi]`

- `a`: `max|p(p-1)|` (`scalarSecond p0 p1`: endpoints and `1/4` if `1/2∈[p0,p1]`) times an upper
  bound of `y^(p0-2)` (base `a_hi` if `p0≥2`, else `a_lo^{p0}/a_lo²`) times `b_hi^{q0}`;
- `b`: symmetric; `u`: `a_hi^{p0}·b_hi^{q0}·(|p'|Λ_a+|q'|Λ_b)²`; `t`: `0` (phase column `(22/7)²`).

Differences from the audit's arithmetic, all sound and tested against the real floors:
powers with a fractional exponent are bounded IN THE KERNEL, no witness arguments
(`rootPow 12`: fractional part truncated to 12 binary digits, repeated upper roots at
scale `2^50` clamped to `1`; relative excess below `2.4e-4`); `Λ_x = logUp 12 x =
2^12·(ρ-1)` with `ρ` twelve upper square roots of `1/x` (uses `log y ≤ y-1`; replaces the
audit's artanh series; relative excess below `1.2e-4`); numerators use `|re|`.
`rootPow` values for the two slopes `8,-8` are syntactically shared, so the kernel
evaluates them once per base.

### Test and kernel time

`python3 -u scripts/certificates/SurrogateSBox9_test_box.py` (`--scan`, default, `--sound`,
`--count N`). Its `allowance9` is an EXACT mirror of the Lean definition: the theorem
`allowance01533` (`allowance9 … = <rational>`, `decide +kernel`) passes.

- Scan of all 1,216 comparison boxes against the REAL kernel-checked corner floors of
  `data/s9_corners/coincident4.json`: nonpositive slack 0; smallest slack 3.28e-3 (table
  box 1533: allowance 1.335e-2, minimum corner floor 1.663e-2), then 3.92e-3 (1577),
  4.21e-3 (1397), 4.25e-3 (1394), 4.39e-3 (1531).
- `Certificates/SurrogateSBox9Test.lean`: `boxCheck16` on table box 1533 with its real
  floors: kernel time (`type checking`) **1.16 s**; exact-value theorem 1.14 s.
- `Certificates/SurrogateSBox9Sound.lean`: the same box closed END TO END with
  `boxCheck_sound16`, the shared row `raw883` and the sixteen real corner theorems
  `margin13239 … margin13261` of `Certificates.SurrogateS9Nat` (imports
  `SurrogateS9Nat_01654..01657`, `SurrogateS9Rows_08`): exit=0.

### Mathematical route (for a successor)

`SurrogateSBox9.lean` repeats the fixed-row argument of `SurrogateSBox.lean` with four
coordinates and its own `defect`; a coefficient's defect is `raw·(defect of a factor)`
(`defect_mul_ofReal`), the phase column uses `defect_line` with `hasDerivAt_phase`.
`SurrogateSBox9Factor.lean` proves the factor estimate with `defect_line`:
`y ↦ y^p·c` via `Real.hasDerivAt_rpow_const` (twice), `u ↦ exp(log a·(p+p'u)+log b·(q+q'u))`
via `HasDerivAt.exp`, and the rational bounds `rpow_le_powUp`, `rpow_sub_two_le`,
`abs_log_le`, `scalarSecond_spec`. Exponent nonnegativity comes from the kernel check
`exps_good` (constants ≥ 0, slopes `0,8,-8`, constant ≥ 8 when the slope is `-8`) and
`0≤u≤1`.

## Part 1 against the REAL corner floors (added 07:50 CET)

`python3 -u scripts/certificates/SurrogateSBox_test_box.py --scan-real` evaluates the exact
Lean allowance of every comparison box of the eight models against the corner floors of
`data/s_corners/<tag>.json` (stream `snum`; whether those certificates have all passed the
kernel is that stream's status). All 1,073 boxes are covered by the manifests and ALL have
positive slack. Smallest slack per model: Euclidean 1.225e-4 (box 99), AP-middle-F
1.090e-5 (box 63; next 6.28e-5 box 99), AP-middle-H 3.40e-4 (box 44), All-pairs 1.91e-3
(box 77), Two-edges-F 4.61e-3 (box 77), Two-edges-G 1.20e-3 (box 24), Coincident-2 1.22e-3
(box 233), Coincident-3 3.62e-3 (box 295).

## Not done

Nothing of the brief is open. Not attempted (outside the brief): generating the Table S
cover modules for all boxes (the coordinator's job; the usage shape is shown above for both
parts), and an end-to-end Lean build of a Part 1 box with real `snum` corner theorems (only
the Boolean and the exact allowance value were kernel-checked for Part 1; the Part 2
end-to-end module `SurrogateSBox9Sound` builds).
