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

def leaf0944 : CoverLeaf 80 :=
  .order ⟨![(149/500),(519/800),(36/125),(5127/8000)],![(77/250),(5253/8000),(293/1000),(519/800)]⟩ (by decide +kernel)

def leaf0945 : CoverLeaf 80 :=
  .disk ⟨![(149/500),(519/800),(293/1000),(5127/8000)],![(303/1000),(5253/8000),(149/500),(519/800)]⟩ (by decide +kernel)

def leaf0946 : CoverLeaf 80 :=
  .order ⟨![(303/1000),(519/800),(293/1000),(5127/8000)],![(77/250),(5253/8000),(149/500),(519/800)]⟩ (by decide +kernel)

def leaf0947 : CoverLeaf 80 :=
  .order ⟨![(149/500),(5253/8000),(36/125),(633/1000)],![(77/250),(1329/2000),(293/1000),(5127/8000)]⟩ (by decide +kernel)

end Erdos513.Certificates.ArithmeticKData
