#!/usr/bin/env python3
"""Emit real Table D boxes as Lean tests of the `SurrogateBox` box checks.

Original mathematics and raw rows: Howe, Huffman, Kohlmeyer and Kruer,
Hexagon 2611.00583v1. This script only proposes data; Lean is the acceptance
gate (`decide +kernel`). Standard library only. Run with `python3 -u`.

The interpolation allowance is recomputed here exactly as in the independent
audit `audit/certificates/verify_d_rows.py` (function `interpolation`).

Modes
  (default)   one box, `SurrogateBox.boxCheck` plus the theorem that the Lean
              allowance equals the audit rational; corner bounds are made up
              (published `vertexFloor`, or allowance + 1e-9 for a fixed row).
  --check8 N  the N comparison boxes with the smallest published margin floor,
              checked by `SurrogateBox.boxCheck8` with the real Lean corner
              floors from `data/d_corners/<tag>.json` (when present).
  --scan      no Lean output: every comparison box of every model, allowance
              against the real corner floors; reports the smallest slack.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import argparse
import json
import sys
import time

sys.stdout.reconfigure(line_buffering=True, write_through=True)
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/Erdos513/Certificates"
C = F(85459, 50000)
UNIT = 2**30
MODES = list(range(-9, 10))
PARAMS = {"Order-2": (2, 1, "order2"), "Orders-3-to-5": (5, 4, "orders3to5"),
          "Order-6-and-higher": (1, 1, "order6up")}
ANCHORS = {(0, 0), (0, 1), (0, 2), (1, 3)}


def log(*args):
    print("[SurrogateBox_test_box]", *args, flush=True)


def exponents(m, h):
    if m <= 0:
        return 0, ((0, 0), (-m, 0), (-m, h-m))
    if m <= h:
        return 1, ((m, 0), (0, 0), (0, h-m))
    return 2, ((m, m-h), (0, m-h), (0, 0))


def columns(h, r):
    out = []
    for comp in range(2):
        for n in MODES:
            m = h*(n-1)+(r-h if comp else 0)
            pivot, powers = exponents(m, h)
            out.append((comp, n, pivot, powers, (comp, n) in ANCHORS))
    return out


def upper_root(x, scale=2**50):
    x = F(x)
    assert x >= 0
    return F(isqrt(x.numerator*scale*scale//x.denominator)+1, scale)


def derivative_factor(p, q, axis, degree, ahi, bhi):
    power = p if axis == 0 else q
    if power < degree:
        return F(0)
    c = power if degree == 1 else power*(power-1)
    return c*ahi**(p-degree if axis == 0 else p)*bhi**(q-degree if axis == 1 else q)


def entry(raw, v, k, comp, idx):
    base = 2*((k*2+comp)*19+idx)
    return raw[v][base], raw[v][base+1]


def interpolation(raws, box, h, r):
    """Verbatim arithmetic of the audit's `interpolation` (without NumPy)."""
    widths = [box[2*j+1]-box[2*j] for j in range(3)]
    ahi, bhi = box[1], box[3]
    total = F(0)
    total_errors = [[F(0)]*38 for _ in range(3)]
    for axis, w in enumerate(widths):
        dn = F(0)
        errors = [[F(0)]*38 for _ in range(3)]
        bit = 1 << (2-axis)
        edges = [(v, v | bit) for v in range(8) if not (v & bit)]
        for ci, (comp, n, pivot, powers, known) in enumerate(columns(h, r)):
            idx = n+9
            for k, (p, q) in enumerate(powers):
                if axis < 2:
                    b1 = derivative_factor(p, q, axis, 1, ahi, bhi)
                    b2 = derivative_factor(p, q, axis, 2, ahi, bhi)
                    if not b1 and not b2:
                        continue
                    if known:
                        vals = [entry(raws, v, k, comp, idx)[0] for v in range(8)]
                        m = F(max(abs(z) for z in vals), UNIT)
                        d = F(max(abs(vals[v]-vals[u]) for u, v in edges), UNIT)
                        dn += w*w*m*b2/8+w*d*b1/4
                    elif k != pivot:
                        vals = [entry(raws, v, k, comp, idx) for v in range(8)]
                        m = upper_root(F(max(x*x+y*y for x, y in vals), UNIT*UNIT))
                        d = upper_root(F(max((vals[v][0]-vals[u][0])**2+(vals[v][1]-vals[u][1])**2
                                             for u, v in edges), UNIT*UNIT))
                        errors[pivot][ci] += w*w*m*b2/8+w*d*b1/4
                elif (comp, n) == (0, 2):
                    vals = [entry(raws, v, k, comp, idx) for v in range(8)]
                    m = upper_root(F(max(x*x+y*y for x, y in vals), UNIT*UNIT))
                    d = upper_root(F(max((vals[v][0]-vals[u][0])**2+(vals[v][1]-vals[u][1])**2
                                         for u, v in edges), UNIT*UNIT))
                    errors[k][ci] += w*w*m*F(22, 7)**2/8+w*d*F(22, 7)/4
        total += dn
        for k in range(3):
            for j in range(38):
                total_errors[k][j] += errors[k][j]
    return total+C*sum(upper_root(sum(e*e for e in row)) for row in total_errors)


def qstr(q):
    q = F(q)
    return f"({q.numerator}:ℚ)" if q.denominator == 1 else f"({q.numerator}/{q.denominator}:ℚ)"


def vec(xs):
    return "![" + ",".join(xs) + "]"


def tensor(flat):
    return vec([vec([vec([f"⟨{flat[2*((k*2+i)*19+n)]},{flat[2*((k*2+i)*19+n)+1]}⟩"
                          for n in range(19)]) for i in range(2)]) for k in range(3)])


def load_models():
    models = {}
    for path in sorted((ROOT/"references/original/source/anc").glob("D-equal-gaps-[0-9][0-9].json")):
        for name, m in json.loads(path.read_text()).items():
            if name in models:
                models[name]["rows"].extend(m["rows"])
                models[name]["boxes"].extend(m.get("boxes", []))
            else:
                models[name] = m
    return models


def load_manifest(tag):
    path = ROOT/f"data/d_corners/{tag}.json"
    if not path.exists():
        return None
    return json.loads(path.read_text())["certificates"]


def box_data(rows, record, index, manifest):
    """Corner rows, corner points and corner floors of one comparison box."""
    box = [F(x) for x in record["box"]]
    lo = [box[0], box[2], box[4]]
    hi = [box[1], box[3], box[5]]
    points = [[hi[j] if (v >> (2-j)) & 1 else lo[j] for j in range(3)] for v in range(8)]
    if "vertex_rows" in record:
        ids = record["vertex_rows"]
        assert len(ids) == 8
        for v, rid in enumerate(ids):
            assert points[v] == [F(x) for x in rows[rid]["point"]], (index, v, rid)
        keys = [f"{rid:05d}" for rid in ids]
    else:
        ids = [record["row"]]*8
        keys = [f"F{index:05d}c{v}" for v in range(8)]
    if manifest is not None and all(key in manifest for key in keys):
        for v, key in enumerate(keys):
            assert [F(x) for x in manifest[key]["point"]] == points[v], (index, v, key)
        floors = [F(manifest[key]["floor"]) for key in keys]
        real = True
    elif "vertex_rows" in record:
        floors = [F(int(rows[rid]["vertexFloor"]), 10**9) for rid in ids]
        real = False
    else:
        floors = None
        real = False
    return box, lo, hi, points, ids, floors, real


def scan(models):
    for name, (h, r, tag) in PARAMS.items():
        model = models[name]
        rows = {row["id"]: row for row in model["rows"]}
        manifest = load_manifest(tag)
        if manifest is None:
            log(name, "no manifest data/d_corners/%s.json; skipped" % tag)
            continue
        worst = None
        bad = []
        missing = 0
        count = 0
        start = time.monotonic()
        for index, record in enumerate(model["boxes"]):
            if "prune" in record:
                continue
            box, lo, hi, points, ids, floors, real = box_data(rows, record, index, manifest)
            if not real:
                missing += 1
                continue
            raws = [list(map(int, rows[rid]["weights"])) for rid in ids]
            loss = interpolation(raws, box, h, r)
            slack = min(floors)-loss
            count += 1
            if worst is None or slack < worst[0]:
                worst = (slack, index)
            if slack <= 0:
                bad.append((index, float(slack)))
            if count % 500 == 0:
                log(name, "scanned", count, "boxes, seconds", round(time.monotonic()-start, 1))
        log(name, "comparison boxes with real floors", count, "without", missing,
            "smallest slack", float(worst[0]), "at table box", worst[1], "failures", bad)


def emit_default(args, models):
    model = models[args.model]
    h, r, tag = PARAMS[args.model]
    rows = {row["id"]: row for row in model["rows"]}
    key = "vertex_rows" if args.kind == "vertex" else "row"
    candidates = [(index, record) for index, record in enumerate(model["boxes"]) if key in record]
    log("model", args.model, "boxes of kind", args.kind, len(candidates))
    index, record = candidates[args.pick]
    box, lo, hi, points, ids, floors, real = box_data(rows, record, index, None)
    raws = [list(map(int, rows[rid]["weights"])) for rid in ids]
    loss = interpolation(raws, box, h, r)
    log("box index", index, "box", record["box"], "rows", ids)
    log("audit allowance", float(loss), "published margin floor 1e9", record.get("margin_floor_1e9"))
    if floors is None:
        floors = [loss+F(1, 10**9)]*8
    assert min(floors) > loss
    log("made-up corner floors minus allowance", float(min(floors)-loss))
    defs = []
    for rid in sorted(set(ids)):
        defs.append(f"def tensor{rid} : Fin 3 → Fin 2 → Fin 19 → IntervalKernel.GI := "
                    f"{tensor(list(map(int, rows[rid]['weights'])))}\n"
                    f"def raw{rid} : Raw := fun k v => tensor{rid} k v.1 v.2")
    value = "" if args.no_value else f'''
/- The Lean allowance is exactly the rational number computed by the audit
formula (`verify_d_rows.py`, `interpolation`) for this box. -/
set_option profiler true in
theorem allowance_value : allowance .{tag} lo hi rows={qstr(loss)} := by
  decide +kernel
'''
    text = f'''/- One real Table D box checked by `SurrogateBox.boxCheck`: model {args.model},
box number {index} of the table, kind `{args.kind}`. The corner lower bounds are
made-up inputs (published vertex floors, or allowance + 1e-9 for a fixed row);
this file only tests and times the kernel evaluation of the box check.
Mathematics and raw weights: Howe--Huffman--Kohlmeyer--Kruer, 2611.00583v1.
Generated by scripts/certificates/SurrogateBox_test_box.py; every acceptance
is checked by Lean. Prepared with AI assistance. -/
import Erdos513.SurrogateBoxAllowance

namespace Erdos513.Certificates.{args.module}
open SurrogateDModels SurrogateBox
set_option maxHeartbeats 0
set_option maxRecDepth 400000

{chr(10).join(defs)}

def rows : Corner → Raw := rowsOf {vec([f"raw{rid}" for rid in ids])}
def lo : Fin 3 → ℚ := {vec([qstr(x) for x in lo])}
def hi : Fin 3 → ℚ := {vec([qstr(x) for x in hi])}
def floors : Fin 8 → ℚ := {vec([qstr(x) for x in floors])}
def Lv : Corner → ℚ := fun v => floors (cornerIndex v)
{value}
set_option profiler true in
theorem box_checked : boxCheck .{tag} lo hi rows Lv=true := by
  decide +kernel

end Erdos513.Certificates.{args.module}
'''
    path = OUT/(args.module+".lean")
    path.write_text(text)
    log("wrote", path, "bytes", len(text))


def emit_check8(args, models):
    model = models[args.model]
    h, r, tag = PARAMS[args.model]
    rows = {row["id"]: row for row in model["rows"]}
    manifest = load_manifest(tag)
    compare = [(index, record) for index, record in enumerate(model["boxes"]) if "prune" not in record]
    compare.sort(key=lambda item: int(item[1]["margin_floor_1e9"]))
    chosen = compare[:args.check8]
    if args.with_fixed:
        fixed = [item for item in compare if "row" in item[1]]
        chosen += fixed[:1]
    used = {}
    theorems = []
    for index, record in chosen:
        box, lo, hi, points, ids, floors, real = box_data(rows, record, index, manifest)
        raws = [list(map(int, rows[rid]["weights"])) for rid in ids]
        loss = interpolation(raws, box, h, r)
        if floors is None:
            floors = [loss+F(1, 10**9)]*8
        slack = min(floors)-loss
        kind = "vertex" if "vertex_rows" in record else "fixed"
        log("table box", index, kind, "published margin floor 1e9", record["margin_floor_1e9"],
            "allowance", float(loss), "real floors" if real else "MADE-UP floors",
            "slack", float(slack))
        assert slack > 0, (index, float(slack))
        for rid in ids:
            used[rid] = rows[rid]
        theorems.append(
            f"/- table box {index} ({kind}), published margin floor {record['margin_floor_1e9']}e-9,\n"
            f"allowance about {float(loss):.6e}, slack about {float(slack):.3e}"
            f"{'' if real else ' (made-up floors)'}. -/\n"
            f"theorem box{index:05d} : boxCheck8 .{tag} {vec([qstr(x) for x in lo])} "
            f"{vec([qstr(x) for x in hi])}\n    "
            + " ".join(f"raw{rid}" for rid in ids) + "\n    "
            + " ".join(vec([qstr(x) for x in p]) for p in points) + "\n    "
            + " ".join(qstr(x) for x in floors) + "=true := by\n  decide +kernel\n")
    defs = []
    for rid in sorted(used):
        defs.append(f"def tensor{rid} : Fin 3 → Fin 2 → Fin 19 → IntervalKernel.GI := "
                    f"{tensor(list(map(int, used[rid]['weights'])))}\n"
                    f"def raw{rid} : Raw := fun k v => tensor{rid} k v.1 v.2")
    text = f'''/- Real Table D boxes of model {args.model} checked by `SurrogateBox.boxCheck8`:
the {args.check8} comparison boxes with the smallest published margin floor
{"and one fixed-row box " if args.with_fixed else ""}with the corner lower bounds of `data/d_corners/{tag}.json` where present.
This file only tests and times the kernel evaluation of the box check; the
rows are restated here so that it does not depend on the corner modules.
Mathematics and raw weights: Howe--Huffman--Kohlmeyer--Kruer, 2611.00583v1.
Generated by scripts/certificates/SurrogateBox_test_box.py; every acceptance
is checked by Lean. Prepared with AI assistance. -/
import Erdos513.SurrogateBoxCheck8

namespace Erdos513.Certificates.{args.module}
open SurrogateDModels SurrogateBox
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
set_option profiler true

{chr(10).join(defs)}

{chr(10).join(theorems)}
end Erdos513.Certificates.{args.module}
'''
    path = OUT/(args.module+".lean")
    path.write_text(text)
    log("wrote", path, "bytes", len(text))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", choices=list(PARAMS), default="Order-6-and-higher")
    parser.add_argument("--kind", choices=["vertex", "fixed"], default="vertex")
    parser.add_argument("--pick", type=int, default=0,
                        help="which box of that kind (in table order) to emit")
    parser.add_argument("--module", default=None)
    parser.add_argument("--no-value", action="store_true",
                        help="omit the exact allowance-value theorem")
    parser.add_argument("--check8", type=int, default=0,
                        help="emit the N tightest comparison boxes as boxCheck8 tests")
    parser.add_argument("--with-fixed", action="store_true",
                        help="with --check8: also the tightest fixed-row box")
    parser.add_argument("--scan", action="store_true",
                        help="scan every comparison box against the real corner floors")
    args = parser.parse_args()
    models = load_models()
    if args.scan:
        scan(models)
    elif args.check8:
        args.module = args.module or "SurrogateBoxTest8"
        emit_check8(args, models)
    else:
        args.module = args.module or "SurrogateBoxTest"
        emit_default(args, models)
    log("DONE" + ("" if args.scan else ": the Lean build of the emitted module is still required"))


if __name__ == "__main__":
    main()
