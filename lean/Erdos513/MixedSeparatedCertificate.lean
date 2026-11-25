/- The complete separated-residue numerical assertion in Section 7.
Original source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
This alternative 64-point Euclidean quadrature proof was prepared with AI assistance.
No numerical assumption remains in separated_integral_comparison. -/
import Erdos513.MixedSeparatedCertificateBlock00
import Erdos513.MixedSeparatedCertificateBlock01
import Erdos513.MixedSeparatedCertificateBlock02
import Erdos513.MixedSeparatedCertificateBlock03
import Erdos513.MixedSeparatedCertificateBlock04
import Erdos513.MixedSeparatedCertificateBlock05
import Erdos513.MixedSeparatedCertificateBlock06
import Erdos513.MixedSeparatedCertificateBlock07
import Erdos513.MixedSeparatedCertificateBlock08
import Erdos513.MixedSeparatedCertificateBlock09
import Erdos513.MixedSeparatedCertificateBlock10
import Erdos513.MixedSeparatedCertificateBlock11
import Erdos513.MixedSeparatedCertificateBlock12
import Erdos513.MixedSeparatedCertificateBlock13
import Erdos513.MixedSeparatedCertificateBlock14
import Erdos513.MixedSeparatedCertificateBlock15

namespace Erdos513.MixedSeparatedCertificate

open MixedSeparatedIntegral MixedTransport MixedTest MixedGapResidues

 theorem all_bins (j : Fin 256) : BinCertificate j.val := by
  let b : Fin 16 := ⟨j.val/16, by have := j.isLt; omega⟩
  let i : Fin 16 := ⟨j.val%16, Nat.mod_lt _ (by norm_num)⟩
  have he : 16*b.val+i.val=j.val := by dsimp [b,i]; omega
  rw [←he]
  clear_value b i
  clear he j
  fin_cases b
  · exact Block00.bins i
  · exact Block01.bins i
  · exact Block02.bins i
  · exact Block03.bins i
  · exact Block04.bins i
  · exact Block05.bins i
  · exact Block06.bins i
  · exact Block07.bins i
  · exact Block08.bins i
  · exact Block09.bins i
  · exact Block10.bins i
  · exact Block11.bins i
  · exact Block12.bins i
  · exact Block13.bins i
  · exact Block14.bins i
  · exact Block15.bins i

theorem separated_integral_comparison : SeparatedIntegralComparison :=
  comparison_of_bins all_bins

theorem separated_knot_margin {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : Knots f) (k : ℕ)
    (hcap : Mt51a.maxModulus f (a.radius (k+1)) ≤
      (85459/50000)*Mt51a.maxTerm f (a.radius (k+1)))
    (hsep : Separated (a.gap k) (a.gap (k+1)) (a.gap (k+2))) :
    (12/7)*Mt51a.l1 (knotTest a k) ≤ knotNumerator a k :=
  MixedSeparatedIntegral.separated_knot_margin separated_integral_comparison hf a k hcap hsep

end Erdos513.MixedSeparatedCertificate
