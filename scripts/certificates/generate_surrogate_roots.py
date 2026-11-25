#!/usr/bin/env python3
"""Propose the shared 512-point S/D grid; Lean checks every Taylor identity.

The Taylor enclosure kernel is separately attributed to Tejasvi Singh Tomar.
The S/D quadrature is from Howe, Huffman, Kohlmeyer and Kruer, 2611.00583v1.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import logging
import sys

sys.stdout.reconfigure(line_buffering=True, write_through=True)
sys.stderr.reconfigure(line_buffering=True, write_through=True)
logging.basicConfig(level=logging.DEBUG, format="%(asctime)s %(levelname)s %(message)s")
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/Erdos513/Certificates"
N = 512
SCALE = 2**40
PI = Q(314159265358979323846, 100000000000000000000)


def table(items):
    if len(items) == 1:
        return ".leaf (" + items[0] + ")"
    k = len(items) // 2
    return f".branch {k} ({table(items[:k])}) ({table(items[k:])})"


def main():
    roots = []
    for k in range(N):
        x = PI * Q(2*k, N)
        re = sum((-1)**(j//2) * x**j / factorial(j) for j in range(0, 48, 2))
        im = sum((-1)**((j-1)//2) * x**j / factorial(j) for j in range(1, 48, 2))
        roots.append((int(re*SCALE//1), int(im*SCALE//1)))
        assert (2*abs(x.numerator)**48*SCALE)//(x.denominator**48*factorial(48))+2 == 2
        logging.debug("Proposed grid root %03d", k)
    common = """
namespace Erdos513.Certificates.SurrogateRoots512
open SurrogateSamples IntervalKernel IntervalKernel.Annotated
set_option maxRecDepth 400000
set_option maxHeartbeats 0
"""
    data = "/- Shared S/D Taylor grid; all proposed values are checked in Lean. -/\n"
    data += "import Erdos513.SurrogateNormsRationalGrid\nimport Erdos513.Certificates.IntervalAnnotatedDAG\n"
    data += common
    data += "def rootTable : Table GI := " + table([f"⟨{a},{b}⟩" for a,b in roots]) + "\n"
    data += "def roots (j : ZMod 512) : GI := rootTable.get GI.zero j.val\n"
    data += "def points (j : ZMod 512) : QPoint := ((roots j).re/(2:ℚ)^40,(roots j).im/(2:ℚ)^40)\n"
    data += "theorem phase_checked : gridPhaseCheck 48 512=true := by decide +kernel\n"
    data += "end Erdos513.Certificates.SurrogateRoots512\n"
    (OUT / "SurrogateRoots512Data.lean").write_text(data)
    imports = []
    for b in range(32):
        name = f"SurrogateRoots512Block{b:02d}"
        imports.append("import Erdos513.Certificates." + name)
        text = "import Erdos513.Certificates.SurrogateRoots512Data\n" + common
        text += f"theorem checked{b:02d} : ∀ j : Fin 16, gridRoot 40 48 (({16*b}+j.val:ℕ):ZMod 512)=points (({16*b}+j.val:ℕ):ZMod 512) := by decide +kernel\n"
        text += f"theorem error{b:02d} : ∀ j : Fin 16, gridRootError 40 48 (({16*b}+j.val:ℕ):ZMod 512)≤(1/(2:ℚ)^37) := by decide +kernel\n"
        text += "end Erdos513.Certificates.SurrogateRoots512\n"
        (OUT / (name + ".lean")).write_text(text)
        logging.info("Wrote %s", name)
    text = "\n".join(imports) + "\n" + common
    text += """
theorem block_cover (P : ZMod 512 → Prop)
    (h : ∀ b : Fin 32, ∀ t : Fin 16,P ((16*b.val+t.val:ℕ):ZMod 512)) (j : ZMod 512) : P j := by
  have hj := ZMod.val_lt j
  let b : Fin 32 := ⟨j.val/16,by omega⟩
  let t : Fin 16 := ⟨j.val%16,by omega⟩
  have he : ((16*b.val+t.val:ℕ):ZMod 512)=j := by
    have hn : 16*b.val+t.val=j.val := by dsimp [b,t]; omega
    rw [hn]
    exact ZMod.natCast_zmod_val j
  exact he ▸ h b t

theorem roots_checked (j : ZMod 512) : gridRoot 40 48 j=points j := by
  refine block_cover (fun j => gridRoot 40 48 j=points j) ?_ j
  intro b t
  fin_cases b
"""
    text += "".join(f"  · exact checked{b:02d} t\n" for b in range(32))
    text += """
theorem errors_checked (j : ZMod 512) : gridRootError 40 48 j≤(1/(2:ℚ)^37) := by
  refine block_cover (fun j => gridRootError 40 48 j≤(1/(2:ℚ)^37)) ?_ j
  intro b t
  fin_cases b
"""
    text += "".join(f"  · exact error{b:02d} t\n" for b in range(32))
    text += """
theorem root_error (j : ZMod 512) :
    ‖(ZMod.stdAddChar j:ℂ)-(roots j).toC/(2:ℂ)^40‖≤(1/(2:ℝ)^37) := by
  have h := (gridRoot_error 40 48 phase_checked j).trans
    ((Rat.cast_le (K:=ℝ)).mpr (errors_checked j))
  rw [roots_checked] at h
  have he : pointValue (points j)=(roots j).toC/(2:ℂ)^40 := by
    norm_num [points,pointValue,GI.toC,Complex.ext_iff,Complex.div_re,Complex.div_im]
  rw [he] at h
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using h

end Erdos513.Certificates.SurrogateRoots512
"""
    (OUT / "SurrogateRoots512.lean").write_text(text)
    logging.info("DONE: proposed 512 roots and 32 checking blocks")


if __name__ == "__main__":
    main()
