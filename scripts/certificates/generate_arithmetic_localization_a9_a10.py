#!/usr/bin/env python3
"""Emit analytic localization proof text; Lean checks all claims."""
from pathlib import Path
import logging
import os
import sys
sys.stdout.reconfigure(line_buffering=True, write_through=True)
sys.stderr.reconfigure(line_buffering=True, write_through=True)
os.environ['PYTHONUNBUFFERED'] = '1'
logging.basicConfig(level=logging.DEBUG, stream=sys.stdout,
                    format='%(asctime)s %(levelname)s %(message)s')
root = Path(__file__).resolve().parents[2]
settings = [('A9','A8','19/100','43/200','31/50','18/25','79/125','7/10'),
            ('A10','A9','43/200','57/250','79/125','7/10','633/1000','87/125')]
for stage,prev,oldfloor,newfloor,oldlo,oldhi,newlo,newhi in settings:
    p = stage.lower()
    text = f'''/- Actual bilateral localization through Table {stage}.
Original argument: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticLocalization{prev}
import Erdos513.ArithmeticWindowBridge
import Erdos513.Certificates.Arithmetic{stage}

namespace Erdos513.ArithmeticLocalization{stage}
open CurvatureProfiles ArithmeticRows ArithmeticWindow
noncomputable section

private theorem row_le {{w : Curvatures}} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,{oldfloor}≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc ({oldlo}) ({oldhi}) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) (t : ℝ) (hu : w j=(‖w j‖:ℂ)*(chi t)^2)
    (rows : List Row) (hr : Valid Certificates.ArithmeticWindowParameters.{p} rows) :
    rowLower Certificates.ArithmeticWindowParameters.{p} rows ‖w j‖ t≤cap := by
  apply ArithmeticWindowBridge.rowLower_le_cap
    Certificates.ArithmeticWindowParameters.{p}_geometry
    (by simpa [Certificates.ArithmeticWindowParameters.{p}] using hw)
    (by simpa [Certificates.ArithmeticWindowParameters.{p}] using hlo)
    (by simpa [Certificates.ArithmeticWindowParameters.{p}] using hphase) hcap (j+1)
    (by simpa [Certificates.ArithmeticWindowParameters.{p}] using
      (show ‖w j‖∈Set.Icc 0 (31/100) from ⟨norm_nonneg _,hw j⟩))
    (by simpa using hu) rows hr

theorem norm_gt {{w : Curvatures}} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,{oldfloor}≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc ({oldlo}) ({oldhi}) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) : {newfloor}<‖w j‖ := by
  by_contra hn
  obtain ⟨t,ht,hu⟩ := hphase j
  have hrect : Certificates.Arithmetic{stage}Part0Data.root.Contains ‖w j‖ t := by
    simpa [Certificates.Arithmetic{stage}Part0Data.root,
      Certificates.ArithmeticA1Checker.Rectangle.Contains] using
      (show {oldfloor}≤‖w j‖ ∧ ‖w j‖≤{newfloor} ∧ {oldlo}≤t ∧ t≤{oldhi} from
        ⟨hlo j,le_of_not_gt hn,ht.1,ht.2⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.Arithmetic{stage}.exists_rows_lower_gt_0 ‖w j‖ t hrect
  exact (not_lt_of_ge (row_le hw hcap hlo hphase j t hu rows hr)) hgt

'''
    for name,index,bound,comp,left,right,hleft,hright in [
        ('phase_gt',1,newlo,'<',oldlo,newlo,'ht.1','le_of_not_gt hn'),
        ('phase_lt',2,newhi,'>',newhi,oldhi,'le_of_not_gt hn','ht.2')]:
        conclusion=f'{bound}<t' if comp=='<' else f't<{bound}'
        text+=f'''theorem {name} {{w : Curvatures}} (hw : boundedBy w (31/100))
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (hlo : ∀ j,{oldfloor}≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc ({oldlo}) ({oldhi}) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (j : ℤ) {{t : ℝ}} (ht : t∈Set.Icc ({oldlo}) ({oldhi}))
    (hu : w j=(‖w j‖:ℂ)*(chi t)^2) : {conclusion} := by
  by_contra hn
  have hrect : Certificates.Arithmetic{stage}Part{index}Data.root.Contains ‖w j‖ t := by
    simpa [Certificates.Arithmetic{stage}Part{index}Data.root,
      Certificates.ArithmeticA1Checker.Rectangle.Contains] using
      (show {newfloor}≤‖w j‖ ∧ ‖w j‖≤31/100 ∧ {left}≤t ∧ t≤{right} from
        ⟨(norm_gt hw hcap hlo hphase j).le,hw j,{hleft},{hright}⟩)
  obtain ⟨rows,hr,hgt⟩ := Certificates.Arithmetic{stage}.exists_rows_lower_gt_{index} ‖w j‖ t hrect
  exact (not_lt_of_ge (row_le hw hcap hlo hphase j t hu rows hr)) hgt

'''
    text+=f'''/-- The original cap and the choice of a single common conjugation are preserved. -/
theorem exists_model {{w : Curvatures}} {{R C : ℝ}}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ, ‖profile w k θ‖≤C) (hC : C≤cap) :
    ∃ v : Curvatures, (v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      boundedBy v (31/100) ∧ (∀ k θ, ‖profile v k θ‖≤C) ∧
      ∀ j : ℤ,{newfloor}<‖v j‖ ∧ ‖v j‖<31/100 ∧
        ∃ t : ℝ,t∈Set.Ioo ({newlo}) ({newhi}) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ := ArithmeticLocalization{prev}.exists_model hR hR1 hw hcap hC
  have ht : ∀ j,∃ t : ℝ,t∈Set.Icc ({oldlo}) ({oldhi}) ∧ v j=(‖v j‖:ℂ)*(chi t)^2 := by
    intro j
    obtain ⟨t,ht,hu⟩ := (hphase j).2.2
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,hu⟩
  have hlo : ∀ j,{oldfloor}≤‖v j‖ := fun j => (hphase j).1.le
  have hc0 : ∀ k θ, ‖profile v k θ‖≤cap := fun k θ => (hcv k θ).trans hC
  refine ⟨v,hchoice,hv,hcv,fun j => ⟨norm_gt hv hc0 hlo ht j,(hphase j).2.1,?_⟩⟩
  obtain ⟨t,htj,hu⟩ := ht j
  exact ⟨t,⟨phase_gt hv hc0 hlo ht j htj hu,phase_lt hv hc0 hlo ht j htj hu⟩,hu⟩

end
end Erdos513.ArithmeticLocalization{stage}
'''
    target=root/f'lean/Erdos513/ArithmeticLocalization{stage}.lean'
    target.write_text(text)
    logging.info('Wrote %s; requires Lean verification', target)
