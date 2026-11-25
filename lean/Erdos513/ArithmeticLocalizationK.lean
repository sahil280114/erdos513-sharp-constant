/- Full adjacent-pair disk localization of an actual capped bilateral model.
Original argument: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticLocalizationA11
import Erdos513.ArithmeticPairBridge
import Erdos513.Certificates.ArithmeticKData
import Erdos513.PeriodicComparison

namespace Erdos513.ArithmeticLocalizationK
open CurvatureProfiles ArithmeticRows ArithmeticPair CurvatureReflection
noncomputable section

theorem ordered_pair {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (hlo : ∀ j,(floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ w j=(‖w j‖:ℂ)*chi t^2)
    (hcap : ∀ k θ,‖profile w k θ‖≤cap) (k : ℤ) (ho : ‖w (k-1)‖≤‖w k‖) :
    ‖w (k-1)-LocalizationGeometry.center‖≤(1/40:ℝ) ∧
      ‖w k-LocalizationGeometry.center‖≤(1/40:ℝ) := by
  obtain ⟨t,ht,hu⟩ := hphase (k-1)
  obtain ⟨s,hs,hv⟩ := hphase k
  let v : Fin 4 → ℝ := ![‖w (k-1)‖,t,‖w k‖,s]
  have hb : Certificates.ArithmeticKData.root.Contains v := by
    intro i
    fin_cases i
    · simpa [v,Certificates.ArithmeticKData.root,radius,floor] using And.intro (hlo (k-1)) (hw (k-1))
    · simpa [v,Certificates.ArithmeticKData.root] using ht
    · simpa [v,Certificates.ArithmeticKData.root,radius,floor] using And.intro (hlo k) (hw k)
    · simpa [v,Certificates.ArithmeticKData.root] using hs
  rcases Certificates.ArithmeticKData.alternative v hb ho with hd|hex
  · have he : ‖(‖w (k-1)‖:ℂ)*chi t^2-LocalizationGeometry.center‖≤(1/40:ℝ) ∧
        ‖(‖w k‖:ℂ)*chi s^2-LocalizationGeometry.center‖≤(1/40:ℝ) := hd
    simpa only [←hu,←hv] using he
  · obtain ⟨rows,hr,hgt⟩ := hex
    have hx : 0<‖w (k-1)‖ := (by norm_num [floor] : (0:ℝ)<floor).trans_le (hlo (k-1))
    have hy : 0<‖w k‖ := (by norm_num [floor] : (0:ℝ)<floor).trans_le (hlo k)
    exact False.elim ((not_lt_of_ge
      (ArithmeticPairBridge.rowLower_le_cap hw hlo hphase hcap k hx hy hu hv rows hr)) hgt)

theorem pair {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (hlo : ∀ j,(floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ w j=(‖w j‖:ℂ)*chi t^2)
    (hcap : ∀ k θ,‖profile w k θ‖≤cap) (k : ℤ) :
    ‖w (k-1)-LocalizationGeometry.center‖≤(1/40:ℝ) ∧
      ‖w k-LocalizationGeometry.center‖≤(1/40:ℝ) := by
  rcases le_total ‖w (k-1)‖ ‖w k‖ with ho|ho
  · exact ordered_pair hw hlo hphase hcap k ho
  · have hlo' : ∀ j,(floor:ℝ)≤‖reflect w j‖ := fun j => hlo (-j-1)
    have hp' : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧
        reflect w j=(‖reflect w j‖:ℂ)*chi t^2 := fun j => hphase (-j-1)
    have hleft : reflect w (-k-1)=w k := by unfold reflect; congr 1; ring
    have hright : reflect w (-k)=w (k-1) := by unfold reflect; congr 1; ring
    have ho' : ‖reflect w (-k-1)‖≤‖reflect w (-k)‖ := by simpa [hleft,hright] using ho
    have h := ordered_pair (bounded_reflect hw) hlo' hp' (profile_cap_reflect hcap) (-k) ho'
    rw [hleft,hright] at h
    exact h.symm

/-- The complete A/K localization retains the original profile cap. -/
theorem exists_model {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ,‖profile w k θ‖≤C) (hC : C≤cap) :
    ∃ v : Curvatures,(v=w ∨ v=CurvatureConjugate.conjugate w) ∧
      (∀ j,‖v j-LocalizationGeometry.center‖≤(1/40:ℝ)) ∧
      ∀ k θ,‖profile v k θ‖≤C := by
  obtain ⟨v,hchoice,hv,hcv,hphase⟩ := ArithmeticLocalizationA11.exists_model hR hR1 hw hcap hC
  have hv' : boundedBy v (radius:ℝ) := by simpa [radius] using hv
  have hlo : ∀ j,(floor:ℝ)≤‖v j‖ := by intro j; simpa [floor] using (hphase j).1.le
  have ht : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ v j=(‖v j‖:ℂ)*chi t^2 := by
    intro j
    obtain ⟨t,ht,hu⟩ := (hphase j).2.2
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,hu⟩
  exact ⟨v,hchoice,(fun j => (pair hv' hlo ht (fun k θ => (hcv k θ).trans hC) j).2),hcv⟩

/-- The sharp comparison now applies to every bounded actual bilateral model,
without any remaining localization premise. -/
theorem bilateral_cap_ge {q t y C R : ℝ} {w : Curvatures}
    (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k θ,‖profile w k θ‖≤C) (hC : C≤cap) : Theta.activeNorm q t≤C := by
  obtain ⟨v,_,hv,hcv⟩ := exists_model hR hR1 hw hcap hC
  exact PeriodicComparison.localized_bilateral_cap_ge hbox hcritical v hv hcv

end
end Erdos513.ArithmeticLocalizationK
