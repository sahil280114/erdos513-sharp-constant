/- Untrusted rational witness tree; the theorem below is checked by Lean's kernel. -/
import Erdos513.Certificates.PlateauMatrixCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.PlateauMatrixCertificate

def tree09 : Tree :=
(.node 2
 (.node 4
 (.node 5
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))))
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))
 (.leaf .ordinary)))
 (.leaf .ordinary)))
 (.leaf .ordinary)))))
 (.node 5
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨32,17,-7⟩)))
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨32,22,3⟩)))))
 (.node 4
 (.node 5
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary)))
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.leaf (.first ⟨32,32,10⟩))))

theorem slab09_checked : tree09.check (PlateauMatrixChecker.initial 9)=true := by decide +kernel

end Erdos513.Certificates.PlateauMatrixCertificate
