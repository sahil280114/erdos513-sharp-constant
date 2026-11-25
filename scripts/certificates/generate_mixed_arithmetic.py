#!/usr/bin/env python3
"""Propose exact Section 7 torus witnesses; acceptance is exclusively in Lean.

Original mathematics: Howe, Huffman, Kohlmeyer and Kruer, 2611.00583v1.
Reuses the existing, kernel-verified 256th-root integer table without changing it.
"""
from __future__ import annotations

import json
import logging
import math
import re
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

sys.stdout.reconfigure(line_buffering=True, write_through=True)
sys.stderr.reconfigure(line_buffering=True, write_through=True)
logging.basicConfig(level=logging.DEBUG, format="%(asctime)s %(levelname)s %(message)s")
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/Erdos513/Certificates"
DATA = ROOT / "data/mixed_arithmetic"


def upper_root(n: int) -> int:
    k = math.isqrt(n)
    return k + (k * k < n)


def rational(q: Q) -> str:
    return f"({q.numerator}/{q.denominator}:ℚ)"


def table(items: list[str]) -> str:
    if len(items) == 1:
        return f".leaf ({items[0]})"
    mid = len(items) // 2
    return f".branch {mid} ({table(items[:mid])}) ({table(items[mid:])})"


def main() -> None:
    source = (ROOT / "lean/Erdos513/SurrogateNormsSCornerData.lean").read_text()
    line = next(x for x in source.splitlines() if x.startswith("def rootIntTable"))
    roots = [tuple(map(int, x)) for x in re.findall(r"\.leaf \(\((-?\d+),(-?\d+)\)\)", line)]
    assert len(roots) == 256, len(roots)
    cubes = [v for v in product(range(5), range(-5, 5), range(5))
             if v[0] ** 2 + min(v[1] ** 2, (v[1] + 1) ** 2) + v[2] ** 2 <= 25]
    vertices = sorted({tuple(v[i] + b[i] for i in range(3))
                       for v in cubes for b in product(range(2), repeat=3)})
    assert len(cubes) == 192 and len(vertices) == 333, (len(cubes), len(vertices))
    logging.info("Read all 256 certified roots; found %d cubes and %d vertices", len(cubes), len(vertices))
    basis = []
    for j, k in product(range(128), range(64)):
        r, s = 2 * j, 4 * k
        phase = [roots[i % 256] for i in (-r, 0, r, 2 * r, -s, s, 3 * r - s, -r + s)]
        central = tuple(5 * phase[0][i] + 15 * phase[1][i] + 15 * phase[2][i] + 5 * phase[3][i] for i in range(2))
        xs = tuple(phase[4][i] - phase[5][i] for i in range(2))
        gs = tuple(phase[6][i] - phase[7][i] for i in range(2))
        hs = (-(phase[6][1] + phase[7][1]), phase[6][0] + phase[7][0])
        basis.append((central, xs, gs, hs))
    row_imports = []
    for block in range(16):
        name = f"MixedArithmeticBasis{block:02d}"
        row_imports.append(f"import Erdos513.Certificates.{name}")
        lines = ["/- Shared exact affine samples. Original mathematics: Howe--Huffman--Kohlmeyer--Kruer. -/",
                 "import Erdos513.MixedArithmeticSampleBasis", "",
                 "namespace Erdos513.Certificates.MixedArithmeticData",
                 "open MixedArithmeticSampleBasis", "set_option maxHeartbeats 0",
                 "set_option maxRecDepth 400000", ""]
        for j in range(8 * block, 8 * block + 8):
            entries = []
            for bs in basis[64 * j:64 * (j + 1)]:
                entries.append("⟨" + ",".join(f"⟨{z[0]},{z[1]}⟩" for z in bs) + "⟩")
            lines.extend([f"def row{j:03d} : List Basis := [" + ",\n".join(entries) + "]",
                          f"theorem row{j:03d}_checked : row{j:03d}=row ({j}:ZMod 128) := by decide +kernel", ""])
        lines.append("end Erdos513.Certificates.MixedArithmeticData\n")
        (OUT / f"{name}.lean").write_text("\n".join(lines))
        logging.info("Wrote shared basis block %02d", block)
    lines = row_imports + ["", "namespace Erdos513.Certificates.MixedArithmeticData",
        "open MixedArithmeticSampleBasis Certificates.IntervalKernel.Annotated",
        "set_option maxRecDepth 400000", "set_option maxHeartbeats 0", "",
        "def rowsTable : Table (List Basis) := " + table([f"row{j:03d}" for j in range(128)]),
        "def rows (j : ZMod 128) : List Basis := rowsTable.get [] j.val",
        "theorem rows_checked (j : ZMod 128) : rows j=row j := by", "  fin_cases j"]
    lines += [f"  · exact row{j:03d}_checked" for j in range(128)]
    lines.append("end Erdos513.Certificates.MixedArithmeticData\n")
    (OUT / "MixedArithmeticRows.lean").write_text("\n".join(lines))
    records = []
    minimum = Q(100)
    modules = []
    for idx, v in enumerate(vertices):
        x, a, b = v
        total = 0
        for z, xs, gs, hs in basis:
            re_part = z[0] + x * xs[0] + a * gs[0] + b * hs[0]
            im_part = z[1] + x * xs[1] + a * gs[1] + b * hs[1]
            total += upper_root(re_part * re_part + im_part * im_part)
        coeff_size = 40 + 2 * abs(x) + 2 * abs(a) + 2 * abs(b)
        g = Q(upper_root((a * a + b * b) * 2**60), 5 * 2**30)
        mesh = Q(total, 128 * 64 * 15 * 2**30) + Q(coeff_size, 15 * 2**27)
        err = Q(10, 3) * ((8 + 10 * g) / (3 * 128**2) + 2 * (Q(x, 5) + g) / (3 * 64**2))
        margin = 2 + Q(x * x + a * a + b * b, 75) - Q(12, 7) * (mesh + err)
        assert margin >= Q(13, 1000), (v, margin)
        minimum = min(minimum, margin)
        name = f"MixedArithmeticVertex{idx:03d}"
        modules.append(f"Erdos513.Certificates.{name}")
        text = f'''/- Exact Section 7 vertex witness {idx}: {v}.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Generated by generate_mixed_arithmetic.py; checked by Lean's kernel. -/
import Erdos513.Certificates.MixedArithmeticRows

namespace Erdos513.Certificates.MixedArithmeticData
open MixedArithmeticSamples MixedArithmeticSampleBasis MixedArithmeticMean
set_option maxHeartbeats 0
set_option maxRecDepth 400000

def vertex{idx:03d} : Fin 3 → ℤ := ![{x},{a},{b}]
theorem fast{idx:03d} : fastSum rows vertex{idx:03d}≤{total} := by decide +kernel
theorem mesh{idx:03d} : meshSum vertex{idx:03d}≤{total} := by
  rw [←fastSum_eq rows rows_checked]
  exact fast{idx:03d}
theorem margin{idx:03d} : (13/1000:ℝ)≤margin (parameter vertex{idx:03d}) := by
  have h := vertex_margin vertex{idx:03d} {total} {rational(g)} (13/1000)
    (by decide +kernel) mesh{idx:03d} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
  exact h

end Erdos513.Certificates.MixedArithmeticData
'''
        (OUT / f"{name}.lean").write_text(text)
        records.append({"index": idx, "vertex": v, "sum": total, "gamma": str(g), "margin": str(margin)})
        logging.info("Proposed vertex %03d %s; exact margin=%s", idx, v, margin)
    index_of = {v: n for n, v in enumerate(vertices)}
    indices = []
    for i, j, k in product(range(5), range(10), range(5)):
        lo = (i, j - 5, k)
        for bits in product(range(2), repeat=3):
            v = tuple(lo[a] + bits[a] for a in range(3))
            indices.append(index_of.get(v, 0))
    lines = [f"import {module}" for module in modules]
    lines += ["import Erdos513.MixedArithmeticCubeCover", "import Erdos513.MixedArithmeticSymmetry", "",
        "namespace Erdos513.Certificates.MixedArithmeticData",
        "open MixedArithmeticSamples MixedArithmeticMean MixedArithmeticCubeCover",
        "open Certificates.IntervalKernel.Annotated", "set_option maxRecDepth 400000",
        "set_option maxHeartbeats 0", "",
        "def verticesTable : Table (Fin 3 → ℤ) := " + table([f"vertex{j:03d}" for j in range(333)]),
        "def vertices (i : Fin 333) : Fin 3 → ℤ := verticesTable.get 0 i.val",
        "theorem vertex_margin_checked (i : Fin 333) : (13/1000:ℝ)≤margin (parameter (vertices i)) := by",
        "  fin_cases i"]
    lines += [f"  · exact margin{j:03d}" for j in range(333)]
    lines += ["", "def cornerIndices : Table (Fin 333) := " + table([f"⟨{i},by decide⟩" for i in indices]),
        "def cornerIndex (c : Cube) (b : Fin 3 → Bool) : Fin 333 :=",
        "  cornerIndices.get 0 (8*(50*c.1.val+5*c.2.1.val+c.2.2.val)+",
        "    (if b 0 then 4 else 0)+(if b 1 then 2 else 0)+(if b 2 then 1 else 0))",
        "theorem corners_checked : ∀ c : Cube,eligible c → ∀ b : Fin 3 → Bool,",
        "    vertices (cornerIndex c b)=(fun i => lower c i+if b i then 1 else 0) := by decide +kernel",
        "", "theorem half_ball_margin (p : Fin 3 → ℝ) (hx : 0≤p 0) (hz : 0≤p 2)",
        "    (hb : (p 0)^2+(p 1)^2+(p 2)^2≤1) : (3/1000:ℝ)≤margin p := by",
        "  obtain ⟨c,hc,hp⟩ := covered p hx hz hb",
        "  have h := cube_lower c p hp (13/1000) (fun b => by",
        "    rw [←corners_checked c hc b]", "    exact vertex_margin_checked (cornerIndex c b))",
        "  norm_num at h ⊢", "  exact h", "",
        "theorem ball_margin (p : Fin 3 → ℝ) (hx : 0≤p 0)",
        "    (hb : (p 0)^2+(p 1)^2+(p 2)^2≤1) : (3/1000:ℝ)≤margin p := by",
        "  by_cases hz : 0≤p 2", "  · exact half_ball_margin p hx hz hb",
        "  · have h := half_ball_margin (MixedArithmeticSymmetry.reflect p)",
        "      (by simpa [MixedArithmeticSymmetry.reflect] using hx)",
        "      (by",
        "        have hneg : p 2<0 := not_le.mp hz",
        "        have he : MixedArithmeticSymmetry.reflect p 2= -p 2 := rfl",
        "        rw [he]",
        "        linarith)",
        "      (by simpa [MixedArithmeticSymmetry.reflect] using hb)",
        "    simpa only [MixedArithmeticSymmetry.margin_reflect] using h",
        "", "end Erdos513.Certificates.MixedArithmeticData\n"]
    (OUT / "MixedArithmeticData.lean").write_text("\n".join(lines))
    DATA.mkdir(parents=True, exist_ok=True)
    (DATA / "manifest.json").write_text(json.dumps({"status": "proposed witnesses; Lean build required",
        "cubes": cubes, "vertices": records, "minimum_margin": str(minimum)}, indent=2) + "\n")
    (DATA / "build_modules.json").write_text(json.dumps(modules, indent=2) + "\n")
    logging.info("DONE: %d vertices, minimum exact margin=%s", len(vertices), minimum)


if __name__ == "__main__":
    main()
