#!/usr/bin/env python3
"""Emit real Table S boxes as Lean tests of the `SurrogateSBox` box checks.

Original mathematics and raw rows: Howe, Huffman, Kohlmeyer and Kruer,
Hexagon 2611.00583v1. This script only proposes data; Lean is the acceptance
gate (`decide +kernel`). Standard library only. Run with `python3 -u`.

`allowance` below is the exact rational arithmetic of the Lean definition
`SurrogateSBox.allowance` (combined-coordinate form: the coordinate errors of a
coefficient are added before the Euclidean bound). `audit_form` is the
per-coordinate form of the paper's interpolation display evaluated by
`audit/analytic_reduction/check_s_peaks_exact.py: interpolation`, in the same
exact arithmetic; it is printed for comparison only.

Modes
  (default)  the comparison box with the smallest published `margin_floor_1e9`
             of each of the eight integer-exponent models, as
             `Three.boxCheck4` / `Two.boxCheck8` tests plus the theorem that the
             Lean allowance equals the rational computed here. The corner
             lower bounds are MADE UP: floating-point corner margins (a port of
             the diagnostic audit `check_s_peaks.py`) minus 1e-7. They are test
             inputs for the Boolean, not certificates.
  --scan     no Lean output: every comparison box of the eight models,
             allowance against the floating corner margins; prints the
             smallest slack of each model (slow: pure Python quadrature).
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, sqrt, pi
from pathlib import Path
import argparse
import cmath
import json
import sys
import time

sys.stdout.reconfigure(line_buffering=True, write_through=True)
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/Erdos513/Certificates"
SOURCE = ROOT / "references/original/source/anc/S-peaks.json"
C = F(171, 100)
UNIT = 2**30
# name: (h, r, s1, Lean constructor, JSON component carried by each Lean coordinate)
THREE = {"Euclidean": (9, 8, 8, "euclidean", (0, 1, 2)),
         "AP-middle-F": (1, 1, 1, "apMiddleF", (0, 1, 2)),
         "AP-middle-H": (1, 1, 1, "apMiddleH", (1, 0, 2)),
         "All-pairs": (1, 1, 1, "allPairs", (0, 1, 2)),
         "Two-edges-F": (1, 1, 1, "twoEdgesF", (0, 1, 2)),
         "Two-edges-G": (3, 2, 3, "twoEdgesG", (2, 1, 0))}
TWO = {"Coincident-2": (2, 1, 1, "order2"), "Coincident-3": (3, 1, 2, "order3")}


def log(*args):
    print("[SurrogateSBox_test_box]", *args, flush=True)


# ---------------------------------------------------------------- Lean mirror

def exponents(h, j):
    """`ThreeKnotTransport.pivot` and `SurrogateDModels.exponents`."""
    if j <= 0:
        return 0, ((0, 0), (-j, 0), (-j, h-j))
    if j <= h:
        return 1, ((j, 0), (0, 0), (0, h-j))
    return 2, ((j, j-h), (0, j-h), (0, 0))


def lean_columns(name):
    """Columns in Lean indices: (coordinate, idx, pivot, powers, known, phase)."""
    out = []
    if name in THREE:
        h, r, s1, _, cls = THREE[name]
        offset = {0: 0, 1: -r, 2: h+s1}
        for i in range(3):
            for idx in range(19):
                pivot, powers = exponents(h, h*(idx-9)+offset[cls[i]])
                known = (cls[i] == 0 and idx in (9, 10)) or (cls[i] != 0 and idx == 9)
                out.append((i, idx, pivot, powers, known, False))
    else:
        h, r, _, _ = TWO[name]
        for i in range(2):
            for idx in range(19):
                pivot, powers = exponents(h, h*(idx-9)+(0 if i == 0 else -r))
                known = (i == 0 and idx in (9, 10)) or (i == 1 and idx in (9, 11))
                out.append((i, idx, pivot, powers, known, i == 1 and idx == 11))
    return out


def lean_tensor(name, degree, weights):
    """tensor[k][i][idx] = (re, im) in Lean indices (smodels.md conventions)."""
    L = 2*degree+1
    if name in THREE:
        cls = THREE[name][4]
        assert len(weights) == 9*L
        return [[[(weights[(k*3+cls[i])*L+(idx-9+degree)], 0) if abs(idx-9) <= degree else (0, 0)
                  for idx in range(19)] for i in range(3)] for k in range(3)]
    assert len(weights) == 12*L
    return [[[(weights[((k*2+i)*L+(idx-9+degree))*2], weights[((k*2+i)*L+(idx-9+degree))*2+1])
              if abs(idx-9) <= degree else (0, 0)
              for idx in range(19)] for i in range(2)] for k in range(3)]


def upper_root(x, scale=2**50):
    """`SurrogateBox.upperRoot`."""
    x = F(x)
    assert x >= 0
    return F(isqrt(x.numerator*scale*scale//x.denominator)+1, scale)


def mag(z):
    """`SurrogateSBox.magQ`."""
    re, im = z
    return F(abs(re), UNIT) if im == 0 else upper_root(F(re*re+im*im, UNIT*UNIT))


def d2(pq, axis, hi):
    """`SurrogateBox.d2Q` (natural-number subtraction as in Lean)."""
    p, q = pq
    if axis == 0:
        return p*max(p-1, 0)*hi[0]**max(p-2, 0)*hi[1]**q
    if axis == 1:
        return q*max(q-1, 0)*hi[1]**max(q-2, 0)*hi[0]**p
    return F(0)


def allowance(name, tensor, lo, hi, audit_form=False):
    """`SurrogateSBox.allowance (columns m) (171/100) lo hi row` for three-coordinate
    `lo`, `hi` (third coordinate `0,0` for the three-component models)."""
    w2 = [(hi[i]-lo[i])**2/8 for i in range(3)]
    cols = lean_columns(name)
    num = F(0)
    err = [[[F(0)]*len(cols) for _ in range(3)] for _ in range(3)]   # err[axis][k][col]
    for ci, (i, idx, pivot, powers, known, phase) in enumerate(cols):
        z = [tensor[k][i][idx] for k in range(3)]
        for axis in range(3):
            if known:
                num += sum(w2[axis]*F(abs(z[k][0]), UNIT)*d2(powers[k], axis, hi) for k in range(3))
                if phase and axis == 2:
                    for k in range(3):
                        err[axis][k][ci] = w2[axis]*mag(z[k])*F(22, 7)**2
            else:
                err[axis][pivot][ci] = sum(w2[axis]*mag(z[j])*d2(powers[j], axis, hi)
                                           for j in range(3) if j != pivot
                                           and d2(powers[j], axis, hi) != 0)
    if audit_form:
        return num+C*sum(upper_root(sum(e*e for e in err[axis][k]))
                         for axis in range(3) for k in range(3)
                         if any(err[axis][k]))
    return num+C*sum(upper_root(sum(sum(err[axis][k][ci] for axis in range(3))**2
                                    for ci in range(len(cols)))) for k in range(3))


# ------------------------------------------- floating corner margins (diagnostic)

def float_margin(name, degree, grid, weights, pt, roots):
    """Port of `check_s_peaks.py` (`transport_row`, `norms`, `normmean`)."""
    coincident = name in TWO
    h, r, s1 = (TWO[name] if coincident else THREE[name])[:3]
    nc = 2 if coincident else 3
    L = 2*degree+1
    a, b = float(pt[0]), float(pt[1])
    ph = cmath.exp(1j*pi*float(pt[2])) if coincident else 1.0

    def raw(k, c, ni):
        if coincident:
            base = ((k*2+c)*L+ni)*2
            return complex(weights[base], weights[base+1])/UNIT
        return complex(weights[(k*3+c)*L+ni], 0)/UNIT

    coeff = [[[raw(k, c, ni) for ni in range(L)] for c in range(nc)] for k in range(3)]
    N = 0.0
    for c in range(nc):
        for ni in range(L):
            n = ni-degree
            m = h*n if c == 0 else (h*n-r if (coincident or c == 1) else h*n+h+s1)
            pivot, powers = exponents(h, m)
            g = [a**p*b**q for p, q in powers]
            known = (c == 0 and n in (0, 1)) or (c > 0 and (n in (0, 2) if coincident else n == 0))
            if known:
                N += sum(raw(k, c, ni).real*g[k] for k in range(3))
                if coincident and c == 1 and n == 2:
                    for k in range(3):
                        coeff[k][c][ni] *= ph
            else:
                coeff[pivot][c][ni] = -sum(raw(k, c, ni)*g[k] for k in range(3) if k != pivot)
    total = 0.0
    for k in range(3):
        acc = 0.0
        for j in range(grid):
            E = []
            for c in range(nc):
                v = 0j
                row = coeff[k][c]
                for ni in range(L):
                    if row[ni] != 0:
                        v += row[ni]*roots[((ni-degree)*j) % grid]
                E.append(v.real*v.real+v.imag*v.imag)
            S = sum(E)
            value = sqrt(S)
            if S > 0:
                if name.startswith("AP-middle"):
                    mid = 0 if name == "AP-middle-F" else 1
                    y2, z2 = [E[c] for c in range(3) if c != mid]
                    loss = y2*z2/4+E[mid]*(sqrt(y2)-sqrt(z2))**2/16
                elif name == "All-pairs":
                    loss = 21/125*(E[0]*E[1]+E[0]*E[2]+E[1]*E[2])
                elif name == "Two-edges-F":
                    loss = .2*E[0]*(E[1]+E[2])
                elif name == "Two-edges-G":
                    loss = .2*E[2]*(E[0]+E[1])
                elif name == "Coincident-3":
                    loss = .2*E[0]*E[1]
                else:
                    loss = 0.0
                value -= loss/S**1.5
            acc += value
        shift = sum(min(sum(abs(coeff[k][c][ni])**2*(ni-si)**4 for ni in range(L))
                        for si in range(L)) for c in range(nc))
        total += acc/grid+(44/7/grid)**2/12*sqrt(shift)
    return N-float(C)*total


def box_record(name, model, index, record, roots, cache):
    vals = [F(x) for x in record["box"]]
    lo, hi = vals[0::2], vals[1::2]
    lo3 = lo+[F(0)]*(3-len(lo))
    hi3 = hi+[F(0)]*(3-len(hi))
    rid = record["row"]
    weights = cache["weights"][rid]
    tensor = lean_tensor(name, model["degree"], weights)
    points = [list(pt) for pt in product(*zip(lo, hi))]      # last coordinate fastest
    margins = []
    for pt in points:
        key = (rid, tuple(pt))
        if key not in cache["margins"]:
            cache["margins"][key] = float_margin(name, model["degree"], model["grid"], weights,
                                                 pt+[F(0)]*(3-len(pt)), roots)
        margins.append(cache["margins"][key])
    return dict(index=index, lo=lo, hi=hi, lo3=lo3, hi3=hi3, rid=rid, tensor=tensor,
                points=points, margins=margins,
                allowance=allowance(name, tensor, lo3, hi3),
                audit=allowance(name, tensor, lo3, hi3, audit_form=True),
                floor=int(record["margin_floor_1e9"]))


def qstr(q):
    q = F(q)
    return f"({q.numerator}:ℚ)" if q.denominator == 1 else f"({q.numerator}/{q.denominator}:ℚ)"


def vec(xs):
    return "![" + ",".join(xs) + "]"


def tensor_expr(tensor):
    return vec([vec([vec([f"⟨{re},{im}⟩" for re, im in comp]) for comp in knot]) for knot in tensor])


def load():
    data = json.loads(SOURCE.read_text())
    return {name: data[name] for name in list(THREE)+list(TWO)}


def model_cache(model):
    return dict(weights={row["id"]: list(map(int, row["weights"])) for row in model["rows"]},
                margins={})


def scan(models):
    for name, model in models.items():
        roots = [cmath.exp(2j*pi*j/model["grid"]) for j in range(model["grid"])]
        cache = model_cache(model)
        start = time.monotonic()
        results = []
        for index, record in enumerate(model["boxes"]):
            if "prune" in record:
                continue
            rec = box_record(name, model, index, record, roots, cache)
            results.append((min(rec["margins"])-float(rec["allowance"]), rec))
            if len(results) % 100 == 0:
                log(name, "scanned", len(results), "boxes, seconds", round(time.monotonic()-start, 1))
        results.sort(key=lambda item: item[0])
        slack, rec = results[0]
        log(name, "comparison boxes", len(results), "distinct corners", len(cache["margins"]),
            "smallest slack %.3e at table box %d (allowance %.6e, audit form %.6e, "
            "floating min corner margin %.6e), nonpositive slacks %d"
            % (slack, rec["index"], float(rec["allowance"]), float(rec["audit"]),
               min(rec["margins"]), sum(1 for s, _ in results if s <= 0)))


def scan_real(models):
    """Every comparison box against the REAL kernel-checked corner floors of
    `data/s_corners/<tag>.json` (stream `snum`); exact arithmetic only."""
    for name, model in models.items():
        tag = THREE[name][3] if name in THREE else TWO[name][3]
        path = ROOT/f"data/s_corners/{tag}.json"
        if not path.exists():
            log(name, "no manifest", path, "- skipped")
            continue
        manifest = json.loads(path.read_text())
        weights = {row["id"]: list(map(int, row["weights"])) for row in model["rows"]}
        results, missing = [], 0
        for index, record in enumerate(model["boxes"]):
            if "prune" in record:
                continue
            keys = manifest["boxes"].get(str(index))
            if keys is None:
                missing += 1
                continue
            vals = [F(x) for x in record["box"]]
            lo, hi = vals[0::2], vals[1::2]
            points = [list(pt) for pt in product(*zip(lo, hi))]
            for pt, key in zip(points, keys):
                cert = manifest["certificates"][key]
                assert cert["row"] == record["row"], (name, index, key)
                assert [F(x) for x in cert["point"]][:len(pt)] == pt, (name, index, key)
            floors = [F(manifest["certificates"][key]["floor"]) for key in keys]
            loss = allowance(name, lean_tensor(name, model["degree"], weights[record["row"]]),
                             lo+[F(0)]*(3-len(lo)), hi+[F(0)]*(3-len(hi)))
            results.append((min(floors)-loss, index, loss, min(floors)))
        results.sort()
        bad = [item[1] for item in results if item[0] <= 0]
        log(name, "boxes with real floors", len(results), "without", missing,
            "nonpositive slack", bad, "smallest slacks",
            ["box %d: %.3e (allowance %.6e, min floor %.6e)" % (i, float(s), float(a), float(f))
             for s, i, a, f in results[:3]])


def emit(models, module, with_value):
    defs = []
    theorems = []
    for name, model in models.items():
        roots = [cmath.exp(2j*pi*j/model["grid"]) for j in range(model["grid"])]
        cache = model_cache(model)
        compare = [(index, record) for index, record in enumerate(model["boxes"])
                   if "prune" not in record]
        index, record = min(compare, key=lambda item: int(item[1]["margin_floor_1e9"]))
        rec = box_record(name, model, index, record, roots, cache)
        floors = [F(int((m-1e-7)*10**12), 10**12) for m in rec["margins"]]
        slack = min(floors)-rec["allowance"]
        log(name, "table box", index, "row", rec["rid"], "published floor %de-9" % rec["floor"],
            "allowance %.9e" % float(rec["allowance"]), "audit form %.9e" % float(rec["audit"]),
            "floating min corner margin %.9e" % min(rec["margins"]),
            "MADE-UP floors, slack %.3e" % float(slack))
        assert slack > 0, (name, index, float(slack))
        three = name in THREE
        tag = THREE[name][3] if three else TWO[name][3]
        fam = "Three" if three else "Two"
        ncomp = 3 if three else 2
        defs.append(f"def tensor_{tag} : Fin 3 → Fin {ncomp} → Fin 19 → IntervalKernel.GI := "
                    f"{tensor_expr(rec['tensor'])}\n"
                    f"def raw_{tag} : SurrogateSModels.{fam}.Raw := fun k v => tensor_{tag} k v.1 v.2")
        lo_s, hi_s = vec([qstr(x) for x in rec["lo"]]), vec([qstr(x) for x in rec["hi"]])
        pts = " ".join(vec([qstr(x) for x in pt+[F(0)]*(3-len(pt))]) for pt in rec["points"])
        fls = " ".join(qstr(x) for x in floors)
        comment = (f"/- {name}, table box {index} (row {rec['rid']}), published margin floor "
                   f"{rec['floor']}e-9,\nallowance about {float(rec['allowance']):.6e} "
                   f"(audit form {float(rec['audit']):.6e}), made-up corner floors, "
                   f"slack about {float(slack):.3e}. -/\n")
        if three:
            check = f"SurrogateSBox.Three.boxCheck4 .{tag} {lo_s} {hi_s}\n    raw_{tag} {pts}\n    {fls}"
            value = (f"SurrogateSBox.allowance (SurrogateSModels.Three.columns .{tag}) (171/100)\n"
                     f"    (SurrogateSBox.Three.embed {lo_s}) (SurrogateSBox.Three.embed {hi_s}) raw_{tag}")
        else:
            check = f"SurrogateSBox.Two.boxCheck8 .{tag} {lo_s} {hi_s}\n    raw_{tag} {pts}\n    {fls}"
            value = (f"SurrogateSBox.allowance (SurrogateSModels.Two.columns .{tag}) (171/100)\n"
                     f"    {lo_s} {hi_s} raw_{tag}")
        theorems.append(comment+f"theorem box_{tag} : {check}=true := by\n  decide +kernel\n")
        if with_value:
            theorems.append(f"theorem allowance_{tag} : {value}=\n    {qstr(rec['allowance'])} := by\n"
                            f"  decide +kernel\n")
    text = f'''/- Real Table S boxes checked by `SurrogateSBox.Three.boxCheck4` and
`SurrogateSBox.Two.boxCheck8`: for each of the eight integer-exponent models the
comparison box with the smallest published margin floor. The corner lower
bounds are made-up inputs (floating corner margins minus 1e-7); this file only
tests and times the kernel evaluation of the box check and confirms that the
Lean allowance is the rational computed by the generator.
Mathematics and raw weights: Howe--Huffman--Kohlmeyer--Kruer, 2611.00583v1.
Generated by scripts/certificates/SurrogateSBox_test_box.py; every acceptance
is checked by Lean. Prepared with AI assistance. -/
import Erdos513.SurrogateSBoxCheck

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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", default="SurrogateSBoxTest")
    parser.add_argument("--no-value", action="store_true",
                        help="omit the exact allowance-value theorems")
    parser.add_argument("--scan", action="store_true",
                        help="scan every comparison box against floating corner margins")
    parser.add_argument("--scan-real", action="store_true",
                        help="scan every comparison box against the real corner floors "
                             "of data/s_corners/<tag>.json")
    args = parser.parse_args()
    models = load()
    if args.scan_real:
        scan_real(models)
        log("DONE (scan only)")
        return
    if args.scan:
        scan(models)
    else:
        emit(models, args.module, not args.no_value)
    log("DONE" + ("" if args.scan else ": the Lean build of the emitted module is still required"))


if __name__ == "__main__":
    main()
