import Erdos513.Certificates.ArithmeticKCertificate

/- Original K rows and cover: Howe--Huffman--Kohlmeyer--Kruer,
Hexagon 2611.00583v1. AI-assisted witness generation.
All proof fields are checked in the Lean kernel. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticKData
open ArithmeticKCertificate ArithmeticGroupedMoments ArithmeticKCoefficients
open ArithmeticKBounds ArithmeticRows EndpointInterval RationalBoxCover

def leaf0788 : CoverLeaf 80 :=
  .order ⟨![(67/250),(1329/2000),(31/125),(519/800)],![(139/500),(2721/4000),(129/500),(1329/2000)]⟩ (by decide +kernel)

def leaf0789 : CoverLeaf 80 :=
  .disk ⟨![(67/250),(1329/2000),(129/500),(519/800)],![(139/500),(2721/4000),(67/250),(1329/2000)]⟩ (by decide +kernel)

def leaf0790 : CoverLeaf 80 :=
  .order ⟨![(139/500),(1329/2000),(31/125),(519/800)],![(36/125),(2721/4000),(67/250),(1329/2000)]⟩ (by decide +kernel)

def leaf0791 : CoverLeaf 80 :=
  .order ⟨![(67/250),(2721/4000),(31/125),(633/1000)],![(139/500),(87/125),(129/500),(519/800)]⟩ (by decide +kernel)

end Erdos513.Certificates.ArithmeticKData
