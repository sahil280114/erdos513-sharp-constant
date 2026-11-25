/- Untrusted rational witness tree; the theorem below is checked by Lean's kernel. -/
import Erdos513.Certificates.PlateauMatrixCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.PlateauMatrixCertificate

def tree07 : Tree :=
(.node 2
 (.node 4
 (.node 5
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))
 (.leaf .ordinary)))))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-21,-6⟩))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,7,-8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨10,32,10⟩))))
 (.leaf (.first ⟨32,11,-4⟩)))
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨15,32,10⟩))))
 (.leaf (.first ⟨17,32,9⟩))))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))))
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨14,32,11⟩)))))
 (.leaf .ordinary))
 (.leaf .ordinary))))
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf (.first ⟨9,32,12⟩))
 (.leaf (.first ⟨19,32,10⟩))))
 (.leaf (.first ⟨20,32,9⟩)))
 (.leaf .ordinary))
 (.leaf .ordinary))))))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary))))
 (.leaf .ordinary)))
 (.leaf .ordinary)))))
 (.leaf .ordinary)))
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
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf .ordinary))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨8,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.first ⟨8,32,10⟩))
 (.node 2
 (.leaf (.first ⟨3,32,9⟩))
 (.leaf (.first ⟨9,32,10⟩))))))
 (.node 5
 (.node 3
 (.leaf (.first ⟨32,0,-6⟩))
 (.leaf (.first ⟨16,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨14,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,10⟩))))
 (.leaf (.first ⟨17,32,9⟩))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨32,3,-3⟩)))
 (.leaf (.first ⟨11,32,9⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨12,32,9⟩)))
 (.leaf .ordinary)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨15,32,11⟩)))
 (.leaf .ordinary))
 (.leaf (.first ⟨16,32,10⟩))))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨15,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,12⟩)))))
 (.leaf .ordinary))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨12,32,12⟩)))
 (.leaf .ordinary))
 (.leaf .ordinary))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.first ⟨10,32,12⟩))
 (.leaf (.first ⟨20,32,10⟩)))
 (.leaf (.first ⟨17,32,11⟩)))
 (.leaf (.first ⟨21,32,10⟩)))
 (.leaf .ordinary))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))))))
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary)))))))
 (.node 5
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨32,7,-10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,20,-2⟩))))
 (.leaf (.first ⟨32,15,-7⟩)))
 (.leaf (.first ⟨32,20,-3⟩)))))
 (.leaf .ordinary)))
 (.node 2
 (.node 4
 (.node 5
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨32,9,-4⟩)))
 (.leaf .ordinary)))
 (.leaf .ordinary))
 (.leaf .ordinary))))
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.node 4
 (.node 5
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,21,1⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,19,3⟩))))
 (.leaf (.first ⟨32,15,-2⟩)))
 (.leaf (.first ⟨32,27,5⟩))))
 (.leaf (.first ⟨32,19,6⟩)))
 (.leaf (.first ⟨32,20,1⟩))))))
 (.node 4
 (.node 5
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary)))))
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.node 5
 (.leaf (.first ⟨32,27,3⟩))
 (.leaf .ordinary))))

theorem slab07_checked : tree07.check (PlateauMatrixChecker.initial 7)=true := by decide +kernel

end Erdos513.Certificates.PlateauMatrixCertificate
