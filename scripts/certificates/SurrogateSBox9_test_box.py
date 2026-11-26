#!/usr/bin/env python3
"""Real boxes of the ninth Table S model (Coincident-4) against
`SurrogateSBox9.boxCheck16`.

Original mathematics and raw rows: Howe, Huffman, Kohlmeyer and Kruer,
Hexagon 2611.00583v1. This script only proposes data; Lean is the acceptance
gate (`decide +kernel`). Standard library only. Run with `python3 -u`.

`allowance9` below is the exact rational arithmetic of the Lean definition
`SurrogateSBox9.allowance9`. The corner floors are the REAL kernel-checked
floors of `data/s9_corners/coincident4.json` (stream `s9`).

Modes
  --scan     no Lean output: every comparison box, allowance against the real
             minimum corner floor; prints the smallest slacks and any failure.
  (default)  emit `Certificates/SurrogateSBox9Test.lean`: the N boxes with the
             smallest slack (default 1) as `boxCheck16 … = true` tests with the
             rows restated, plus the exact allowance value of the first.
  --sound    emit `Certificates/SurrogateSBox9Sound.lean`: the same boxes
             closed end to end with `boxCheck_sound16` and the real corner
             theorems `margin{key}` of `Certificates.SurrogateS9Nat`.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import argparse
import json
import sys

sys.stdout.reconfigure(line_buffering=True, write_through=True)
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/Erdos513/Certificates"
SOURCE = ROOT / "references/original/source/anc/S-peaks.json"
MANIFEST = ROOT / "data/s9_corners/coincident4.json"
C = F(171, 100)
UNIT = 2**30
DEPTH = 12


def log(*args):
    print("[SurrogateSBox9_test_box]", *args, flush=True)


def upper_root(x, scale=2**50):
    x = F(x)
    assert x >= 0
    return F(isqrt(x.numerator*scale*scale//x.denominator)+1, scale)


def mag(z):
    re, im = z
    return F(abs(re), UNIT) if im == 0 else upper_root(F(re*re+im*im, UNIT*UNIT))


def root_down(y):
    return min(F(1), upper_root(y))


@lru_cache(None)
def root_pow(d, y, e):
    if d == 0 or e == 0:
        return F(1)
    r = root_down(y)
    if 1 <= 2*e:
        return r*root_pow(d-1, r, 2*e-1)
    return root_pow(d-1, r, 2*e)


@lru_cache(None)
def log_up(m, x):
    y = 1/F(x)
    for _ in range(m):
        y = upper_root(y)
    return 2**m*(y-1)


def scalar_second(lo, hi):
    return max(abs(lo*(lo-1)), abs(hi*(hi-1)), F(1, 4) if lo <= F(1, 2) <= hi else F(0))


def floor(q):
    return q.numerator//q.denominator


def fract(q):
    return q-floor(q)


def e_lo(c, d, u0, u1):
    return c+d*(u0 if d >= 0 else u1)


def e_hi(c, d, u0, u1):
    return c+d*(u1 if d >= 0 else u0)


def frac(x, u0, u1, d):
    if d == 0:
        return F(1)
    return root_pow(DEPTH, x, fract(F(d)*(u0 if d >= 0 else u1)))


def pow_up(x, u0, u1, c, d):
    n = floor(e_lo(c, d, u0, u1))
    return x**max(n, 0)*frac(x, u0, u1, d)


def pow_m2(x0, x1, u0, u1, c, d):
    if 2 <= e_lo(c, d, u0, u1):
        return pow_up(x1, u0, u1, c-2, d)
    return pow_up(x0, u0, u1, c, d)/x0**2


def d2(lo, hi, e, i):
    p, dp, q, dq = e
    u0, u1 = lo[2], hi[2]
    if i == 0:
        s = scalar_second(e_lo(p, dp, u0, u1), e_hi(p, dp, u0, u1))
        return F(0) if s == 0 else s*pow_m2(lo[0], hi[0], u0, u1, p, dp)*pow_up(hi[1], u0, u1, q, dq)
    if i == 1:
        s = scalar_second(e_lo(q, dq, u0, u1), e_hi(q, dq, u0, u1))
        return F(0) if s == 0 else s*pow_up(hi[0], u0, u1, p, dp)*pow_m2(lo[1], hi[1], u0, u1, q, dq)
    if i == 2:
        if dp == 0 and dq == 0:
            return F(0)
        return (pow_up(hi[0], u0, u1, p, dp)*pow_up(hi[1], u0, u1, q, dq)
                * (abs(dp)*log_up(DEPTH, lo[0])+abs(dq)*log_up(DEPTH, lo[1]))**2)
    return F(0)


def columns():
    """`SurrogateS9Model.columns`: (coordinate, idx, pivot, exps, known, phase)."""
    out = []
    for i in range(2):
        for idx in range(19):
            c, d = 8*(idx-9), (0 if i == 0 else -8)
            if 4*c+d <= 0:
                pivot, exps = 0, ((0, 0, 0, 0), (-c, -d, 0, 0), (-c, -d, 8-c, -d))
            elif 4*c+d <= 32:
                pivot, exps = 1, ((c, d, 0, 0), (0, 0, 0, 0), (0, 0, 8-c, -d))
            else:
                pivot, exps = 2, ((c, d, c-8, d), (0, 0, c-8, d), (0, 0, 0, 0))
            known = (i == 0 and idx in (9, 10)) or (i == 1 and idx in (9, 11))
            out.append((i, idx, pivot, exps, known, i == 1 and idx == 11))
    return out


COLUMNS = columns()


def lean_tensor(weights):
    assert len(weights) == 156
    return [[[(weights[((k*2+i)*13+(idx-3))*2], weights[((k*2+i)*13+(idx-3))*2+1])
              if 3 <= idx <= 15 else (0, 0) for idx in range(19)] for i in range(2)]
            for k in range(3)]


def entry(w, m, b):
    return F(0) if m == 0 else w*w*m*b()/8


def allowance9(tensor, lo, hi):
    """`SurrogateSBox9.allowance9 lo hi row`."""
    num = F(0)
    err = [[F(0)]*len(COLUMNS) for _ in range(3)]
    for ci, (i, idx, pivot, exps, known, phase) in enumerate(COLUMNS):
        z = [tensor[k][i][idx] for k in range(3)]
        for axis in range(4):
            w = hi[axis]-lo[axis]
            if known:
                num += sum(entry(w, F(abs(z[k][0]), UNIT), lambda k=k: d2(lo, hi, exps[k], axis))
                           for k in range(3))
                if phase and axis == 3:
                    for k in range(3):
                        err[k][ci] += entry(w, mag(z[k]), lambda: F(22, 7)**2)
            else:
                err[pivot][ci] += sum(entry(w, mag(z[j]), lambda j=j: d2(lo, hi, exps[j], axis))
                                      for j in range(3) if j != pivot)
    return num+C*sum(upper_root(sum(e*e for e in err[k])) for k in range(3))


def qstr(q):
    q = F(q)
    return f"({q.numerator}:ℚ)" if q.denominator == 1 else f"({q.numerator}/{q.denominator}:ℚ)"


def vec(xs):
    return "![" + ",".join(xs) + "]"


def tensor_expr(tensor):
    return vec([vec([vec([f"⟨{re},{im}⟩" for re, im in comp]) for comp in knot]) for knot in tensor])


def load():
    model = json.loads(SOURCE.read_text())["Coincident-4"]
    manifest = json.loads(MANIFEST.read_text())
    rows = {row["id"]: lean_tensor(list(map(int, row["weights"]))) for row in model["rows"]}
    return model, manifest, rows


def evaluate(manifest, rows):
    out = []
    for n, box in enumerate(manifest["boxes"]):
        vals = [F(x) for x in box["box"]]
        lo, hi = vals[0::2], vals[1::2]
        loss = allowance9(rows[box["row"]], lo, hi)
        floors = [F(manifest["certificates"][key]["floor"]) for key in box["corners"]]
        assert min(floors) == F(box["min_corner_floor"]), box["index"]
        out.append(dict(box=box, lo=lo, hi=hi, loss=loss, floors=floors, slack=min(floors)-loss))
        if (n+1) % 200 == 0:
            log("evaluated", n+1, "boxes")
    out.sort(key=lambda item: item["slack"])
    return out


def corner_points(lo, hi):
    return [[(hi[j] if (v >> (3-j)) & 1 else lo[j]) for j in range(4)] for v in range(16)]


def emit_test(results, manifest, rows, count, module):
    defs, theorems = [], []
    used = sorted({item["box"]["row"] for item in results[:count]})
    for rid in used:
        defs.append(f"def tensor{rid:03d} : Fin 3 → Fin 2 → Fin 19 → IntervalKernel.GI := "
                    f"{tensor_expr(rows[rid])}\n"
                    f"def row{rid:03d} : SurrogateS9Model.Raw := fun k v => tensor{rid:03d} k v.1 v.2")
    for n, item in enumerate(results[:count]):
        box = item["box"]
        points = corner_points(item["lo"], item["hi"])
        for v, key in enumerate(box["corners"]):
            assert [F(x) for x in manifest["certificates"][key]["point"]] == points[v], (box["index"], v)
        lo_s, hi_s = vec([qstr(x) for x in item["lo"]]), vec([qstr(x) for x in item["hi"]])
        pts = "\n    ".join(vec([qstr(x) for x in pt]) for pt in points)
        fls = " ".join(qstr(x) for x in item["floors"])
        theorems.append(
            f"/- table box {box['index']} (row {box['row']}), published margin floor "
            f"{box['source_floor_1e9']}e-9,\nallowance about {float(item['loss']):.6e}, real minimum "
            f"corner floor {float(min(item['floors'])):.6e}, slack about {float(item['slack']):.3e}. -/\n"
            f"theorem box{box['index']:05d} : SurrogateSBox9.boxCheck16 {lo_s} {hi_s} row{box['row']:03d}\n"
            f"    {pts}\n    {fls}=true := by\n  decide +kernel\n")
        if n == 0:
            theorems.append(
                f"theorem allowance{box['index']:05d} : SurrogateSBox9.allowance9 {lo_s} {hi_s} "
                f"row{box['row']:03d}=\n    {qstr(item['loss'])} := by\n  decide +kernel\n")
    text = f'''/- Real boxes of the ninth Table S model (Coincident-4) checked by
`SurrogateSBox9.boxCheck16`: the {count} comparison box(es) with the smallest
slack between the real kernel-checked corner floors
(`data/s9_corners/coincident4.json`) and the interpolation allowance. The rows
are restated here so that the file does not depend on the corner modules; it
tests and times the kernel evaluation of the box check.
Mathematics and raw weights: Howe--Huffman--Kohlmeyer--Kruer, 2611.00583v1.
Generated by scripts/certificates/SurrogateSBox9_test_box.py; every acceptance
is checked by Lean. Prepared with AI assistance. -/
import Erdos513.SurrogateSBox9Allowance

namespace Erdos513.Certificates.{module}
open Certificates
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
set_option profiler true

{chr(10).join(defs)}

{chr(10).join(theorems)}
end Erdos513.Certificates.{module}
'''
    path = OUT/(module+".lean")
    path.write_text(text)
    log("wrote", path, "bytes", len(text))


def emit_sound(results, manifest, count, module):
    imports, theorems = set(), []
    for item in results[:count]:
        box = item["box"]
        imports.add(manifest["row_modules"][str(box["row"])])
        for key in box["corners"]:
            imports.add(manifest["certificates"][key]["module"])
        lo_s, hi_s = vec([qstr(x) for x in item["lo"]]), vec([qstr(x) for x in item["hi"]])
        keys = box["corners"]
        theorems.append(
            f"/- table box {box['index']} (row {box['row']}): slack about {float(item['slack']):.3e}. -/\n"
            f"theorem box{box['index']:05d} : ∀ p : Fin 4 → ℝ,\n"
            f"    (∀ i,(({lo_s} : Fin 4 → ℚ) i:ℝ)≤p i ∧ p i≤(({hi_s} : Fin 4 → ℚ) i:ℝ)) →\n"
            f"    ∃ raw : Fin 3 → SurrogateS9Model.Index → ℂ,0<SurrogateS9Model.complexMargin9 raw p :=\n"
            f"  SurrogateSBox9.boxCheck_sound16 {lo_s} {hi_s} raw{box['row']:03d}\n    "
            + " ".join(f"p{key}" for key in keys) + "\n    "
            + " ".join(qstr(x) for x in item["floors"]) + "\n    (by decide +kernel)\n    "
            + " ".join(f"margin{key}" for key in keys) + "\n")
    text = f'''/- Real boxes of the ninth Table S model (Coincident-4) closed end to end:
the kernel-checked corner margins of stream `s9` and one Boolean give a
strictly positive margin at every real point of the closed box.
Generated by scripts/certificates/SurrogateSBox9_test_box.py; every acceptance
is checked by Lean. Prepared with AI assistance. -/
import Erdos513.SurrogateSBox9Factor
{chr(10).join("import Erdos513.Certificates."+name for name in sorted(imports))}

namespace Erdos513.Certificates.{module}
open Certificates.SurrogateS9Nat Certificates.SurrogateS9Rows
set_option maxHeartbeats 0
set_option maxRecDepth 400000

{chr(10).join(theorems)}
end Erdos513.Certificates.{module}
'''
    path = OUT/(module+".lean")
    path.write_text(text)
    log("wrote", path, "bytes", len(text))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--sound", action="store_true")
    parser.add_argument("--count", type=int, default=1)
    args = parser.parse_args()
    model, manifest, rows = load()
    results = evaluate(manifest, rows)
    bad = [item for item in results if item["slack"] <= 0]
    log("comparison boxes", len(results), "nonpositive slack", len(bad))
    for item in results[:5]:
        log("table box", item["box"]["index"], "row", item["box"]["row"],
            "allowance %.6e" % float(item["loss"]),
            "min real corner floor %.6e" % float(min(item["floors"])),
            "slack %.3e" % float(item["slack"]),
            "published floor %se-9" % item["box"]["source_floor_1e9"])
    if args.scan:
        log("DONE (scan only)")
        return
    if args.sound:
        emit_sound(results, manifest, args.count, "SurrogateSBox9Sound")
    else:
        emit_test(results, manifest, rows, args.count, "SurrogateSBox9Test")
    log("DONE: the Lean build of the emitted module is still required")


if __name__ == "__main__":
    main()
