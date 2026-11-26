# Stream `sbox` — box interpolation for Table S
Prefix: `SurrogateSBox` (Lean, under `lean/Erdos513/` and
`lean/Erdos513/Certificates/`; scripts `scripts/certificates/SurrogateSBox_*`).
Notes: `notes/push_20261125/sbox.md`.

Table S comparison boxes all use ONE fixed raw row per box (no vertex rows), so
the allowance is the plain second-derivative term
`Σ_i w_i²/8·(D_{N,i}+C₁·Σ_k √D_{k,i})` of tex 433-440; the exact arithmetic to
mirror is `interpolation` / `factor_bounds` in
`audit/analytic_reduction/check_s_peaks_exact.py`. Cap `C₁ = 171/100`.

Part 1 — the eight integer-exponent models (`SurrogateSModels.lean`, STABLE;
conventions in `notes/push_20261125/smodels.md`):
- `SurrogateSModels.Three` (six models, parameters `(a,b)` on `[0,1]²`, the
  third coordinate of `p` is ignored): four corners per box;
- `SurrogateSModels.Two` (order2, order3, parameters `(a,b,t)` on `[0,1]³`):
  eight corners per box, phase column as in Table D.
Deliver for each family a Boolean box check and its soundness in the
explicit-corner style of your `SurrogateBoxCheck8.lean`:

    theorem boxCheck_sound4 (m : Three.Model) (lo hi : Fin 2 → ℚ) (r : Three.Raw)
        (p0 p1 p2 p3 : Fin 3 → ℚ) (f0 f1 f2 f3 : ℚ) (hcheck : … = true)
        (h0 : (f0:ℝ) ≤ Three.margin m r (fun i => (p0 i:ℝ))) … :
        ∀ p : Fin 3 → ℝ, (lo 0:ℝ) ≤ p 0 → p 0 ≤ hi 0 → (lo 1:ℝ) ≤ p 1 → p 1 ≤ hi 1 →
          ∃ raw, 0 < Three.complexMargin m raw p

  (corner k = 2*v0+v1; choose the exact shape that is convenient and write it in
  your notes) and the analogous `boxCheck_sound8` for `Two` with one row.
  Most of your generic work (`SurrogateBoxTensor`, `SurrogateBoxLine`,
  `SurrogateBoxColumns`) should apply unchanged because it is stated for
  generic `Column`s; fixed rows are the special case `D = 0`.
Test on real boxes of `references/original/source/anc/S-peaks.json` (take the
tightest box of each model by `margin_floor_1e9`, and use the audit-style
allowance; corner floors can be the table floors for the test) and record the
kernel time.

Part 2 — the ninth model (coincident order ≥4, parameters `(a,b,u,t)`, real
exponents `p+dp·u`): its definition is being written by stream `s9` in
`SurrogateS9Model.lean` (notes `notes/push_20261125/s9.md`). When that file is
STABLE, deliver the four-parameter box check with sixteen corners, including
the `u`-derivative bound `(|dp|Λ_a+|dq|Λ_b)²·a_hi^{p_min}·b_hi^{q_min}` with the
logarithm upper bound `Λ` of tex 440 (`log_upper` in the audit) and the
exponent-dependent second-derivative factor `max |p(p-1)|`. This needs
derivative bounds of `x ↦ x^p` for real `p` on `[x_lo,x_hi] ⊂ (0,1]`.
Do Part 1 first and mark its files STABLE before starting Part 2.
