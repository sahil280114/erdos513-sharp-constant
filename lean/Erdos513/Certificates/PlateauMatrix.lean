import Erdos513.Certificates.PlateauMatrixSlab00
import Erdos513.Certificates.PlateauMatrixSlab01
import Erdos513.Certificates.PlateauMatrixSlab02
import Erdos513.Certificates.PlateauMatrixSlab03
import Erdos513.Certificates.PlateauMatrixSlab04
import Erdos513.Certificates.PlateauMatrixSlab05
import Erdos513.Certificates.PlateauMatrixSlab06
import Erdos513.Certificates.PlateauMatrixSlab07
import Erdos513.Certificates.PlateauMatrixSlab08
import Erdos513.Certificates.PlateauMatrixSlab09
import Erdos513.Certificates.PlateauMatrixCover

/- Complete exact exclusion of the two Section6 compression matrices.
All leaves of the complete six-parameter domain are checked by Lean's kernel.
The rational quadratic certificates are an alternative finite verification
of the matrix incompatibility in Howe--Huffman--Kohlmeyer--Kruer.
-/
namespace Erdos513.Certificates.PlateauMatrixCertificate
open PlateauMatrixChecker CompactBoxChecker

def trees : Fin 10 → Tree := ![tree00,tree01,tree02,tree03,tree04,tree05,tree06,tree07,tree08,tree09]

theorem all_slabs_checked (j : Fin 10) : (trees j).check (initial j.val)=true := by
  fin_cases j
  · exact slab00_checked
  · exact slab01_checked
  · exact slab02_checked
  · exact slab03_checked
  · exact slab04_checked
  · exact slab05_checked
  · exact slab06_checked
  · exact slab07_checked
  · exact slab08_checked
  · exact slab09_checked

/-- There is no real point anywhere in the full source parameter domain
whose two genuine multiplication-compression bounds both hold. -/
theorem impossible (p : Parameters) (hd : Domain p) (hf : FeasibleCompression p) : False := by
  obtain ⟨j,hj⟩ := domain_cover p hd
  exact (trees j).check_sound (initial j.val) p hj (all_slabs_checked j) hf

/-- Explicit scalar interface for the analytic plateau reduction. -/
theorem compression_impossible (x β a c e g : ℝ)
    (hx : x ∈ Set.Icc (41/100) (91/100))
    (hβ : β ∈ Set.Icc (41/100) (97/100))
    (horder : x ≤ β) (ha : |a| ≤ 1)
    (hc : c ∈ Set.Icc (-20000/19241+343889/1214100) (-343889/1214100))
    (he : |e| ≤ 1) (hg : |g| ≤ 1)
    (hgs : |x^2*g/β| ≤ 1) (has : |x*a/β| ≤ 1)
    (hcs : |c/x| ≤ 1) (hes : |e/(x*β)| ≤ 1)
    (hr : PlateauGram.CompressionBound (171/100) ⟨g,1,a,1,β,c,e⟩)
    (hs : PlateauGram.CompressionBound (171/100) ⟨x^2*g/β,x,x*a/β,1,1,c/x,e/(x*β)⟩) :
    False := by
  let p : Parameters := ![x,β,a,c,e,g]
  have hd : Domain p := by
    refine ⟨hx.1,hx.2,hβ.1,hβ.2,ha,?_,?_,he,hg⟩
    · have h := hc.1
      norm_num [cLower,p] at h ⊢
      exact h
    · simpa [cUpper,p] using hc.2
  have hcap : (cap:ℝ)=(171/100:ℝ) := by norm_num [cap]
  apply impossible p hd
  refine ⟨horder,hgs,has,hcs,hes,?_,?_⟩
  · simpa [hcap,firstRow,p] using hr
  · simpa [hcap,secondRow,p] using hs

end Erdos513.Certificates.PlateauMatrixCertificate
