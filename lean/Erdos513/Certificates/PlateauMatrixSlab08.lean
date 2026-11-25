/- Untrusted rational witness tree; the theorem below is checked by Lean's kernel. -/
import Erdos513.Certificates.PlateauMatrixCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.PlateauMatrixCertificate

def tree08 : Tree :=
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
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary)))))
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))))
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
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary))))))
 (.leaf .ordinary))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary)))
 (.leaf (.first ⟨13,32,10⟩)))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨32,3,-3⟩)))
 (.leaf (.first ⟨11,32,9⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨12,32,10⟩)))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨6,32,12⟩)))
 (.leaf .ordinary))
 (.node 5
 (.leaf (.first ⟨32,10,-2⟩))
 (.leaf .ordinary)))))
 (.leaf .ordinary)))))
 (.node 5
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.leaf (.first ⟨32,16,-5⟩)))
 (.leaf .ordinary)))
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.leaf (.first ⟨32,20,1⟩))
 (.leaf .ordinary))
 (.leaf .ordinary)))))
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
 (.leaf (.first ⟨31,32,10⟩))))

theorem slab08_checked : tree08.check (PlateauMatrixChecker.initial 8)=true := by decide +kernel

end Erdos513.Certificates.PlateauMatrixCertificate
