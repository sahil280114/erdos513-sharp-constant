/- Untrusted rational witness tree; the theorem below is checked by Lean's kernel. -/
import Erdos513.Certificates.PlateauMatrixCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.PlateauMatrixCertificate

def tree00 : Tree :=
(.node 2
 (.node 4
 (.node 5
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.leaf (.first ⟨10,32,15⟩))
 (.leaf .ordinary))
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.first ⟨17,32,12⟩))
 (.leaf (.first ⟨13,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf (.second ⟨32,-23,-1⟩)))))))
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,1,-9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨32,7,-6⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨13,32,8⟩))))))
 (.leaf .ordinary)))))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨17,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,11⟩))))))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary)))
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨19,32,11⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨19,32,11⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨17,32,10⟩)))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨18,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-23,-3⟩))
 (.leaf (.first ⟨21,32,10⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.leaf (.second ⟨32,-22,-3⟩)))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨22,32,11⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨22,32,11⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨22,32,11⟩))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-22,-3⟩))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩))))
 (.leaf (.first ⟨19,32,9⟩))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))
 (.leaf (.first ⟨21,32,10⟩)))))))))))
 (.node 4
 (.leaf .ordinary)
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
 (.leaf (.first ⟨21,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨21,32,11⟩))
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf (.first ⟨22,32,11⟩)))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨19,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨19,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨22,32,11⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,11⟩))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,19,6⟩))
 (.leaf (.first ⟨22,32,11⟩)))
 (.node 3
 (.leaf (.second ⟨-32,19,6⟩))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,20,6⟩))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,19,7⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩))))))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,21,6⟩))
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf (.first ⟨22,32,11⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,19,6⟩))
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf (.second ⟨-32,19,6⟩))
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,20,6⟩))
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.first ⟨22,32,11⟩))
 (.leaf (.first ⟨22,32,12⟩))))
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩))))))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,21,5⟩))
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.node 3
 (.leaf (.second ⟨-32,19,6⟩))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,11⟩))
 (.leaf (.first ⟨22,32,12⟩)))
 (.leaf (.first ⟨23,32,11⟩)))))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 4
 (.leaf (.second ⟨-32,21,5⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.leaf (.first ⟨22,32,10⟩))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨14,32,10⟩)))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨32,12,-4⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,8⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩))))))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨16,32,10⟩))
 (.leaf .ordinary))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨20,32,9⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩))))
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
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨9,32,9⟩))
 (.leaf (.first ⟨13,32,9⟩)))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.second ⟨-32,22,3⟩)))
 (.leaf (.first ⟨32,2,-2⟩)))))))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-22,-2⟩))
 (.leaf .ordinary)))
 (.leaf .ordinary))))
 (.leaf .ordinary)))))))
 (.node 1
 (.leaf .ordinary)
 (.leaf .ordinary))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.second ⟨32,-23,-1⟩))
 (.leaf (.second ⟨32,-23,-1⟩))))
 (.node 4
 (.leaf .ordinary)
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
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.first ⟨22,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩)))))))))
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
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.second ⟨-32,21,4⟩)))))
 (.node 2
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.second ⟨-32,21,4⟩))
 (.leaf (.second ⟨-32,22,4⟩)))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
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
 (.leaf (.second ⟨-32,23,3⟩)))))
 (.leaf (.second ⟨32,-22,-2⟩))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.second ⟨-32,22,3⟩)))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨-32,23,3⟩))
 (.leaf (.first ⟨23,32,12⟩)))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨22,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))))))))
 (.node 2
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
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,9⟩)))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,9⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩))))))))
 (.node 4
 (.leaf .ordinary)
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
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))
 (.leaf (.first ⟨22,32,10⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.leaf (.first ⟨22,32,10⟩))))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,23,1⟩))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨-32,23,2⟩))
 (.leaf (.first ⟨23,32,12⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨22,32,12⟩)))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨21,32,11⟩))))
 (.leaf (.first ⟨22,32,12⟩))))))))
 (.node 2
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
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,9⟩)))
 (.leaf (.first ⟨15,32,9⟩))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,10⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,11⟩))))
 (.node 2
 (.leaf (.second ⟨-32,22,2⟩))
 (.leaf (.first ⟨17,32,10⟩)))))))
 (.node 4
 (.leaf .ordinary)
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
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨22,32,11⟩))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨22,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩))))))))))
 (.node 4
 (.leaf .ordinary)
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
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨23,32,12⟩))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨23,32,12⟩))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,19,5⟩))
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf (.second ⟨-32,19,5⟩))
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 4
 (.leaf (.second ⟨32,-20,-5⟩))
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩))))))
 (.node 2
 (.node 4
 (.leaf (.second ⟨32,-21,-5⟩))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-19,-5⟩))
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,13⟩)))))
 (.node 4
 (.leaf (.second ⟨32,-20,-5⟩))
 (.leaf (.first ⟨23,32,13⟩))))
 (.leaf (.first ⟨23,32,12⟩)))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,11⟩))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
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
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,13⟩)))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,13⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,13⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,13⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,12⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,12⟩)))
 (.leaf (.first ⟨23,32,13⟩))))))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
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
 (.leaf (.first ⟨17,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨15,32,9⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩))))))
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
 (.leaf (.first ⟨14,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨11,32,9⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))
 (.leaf (.first ⟨17,32,10⟩)))))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))))
 (.node 4
 (.leaf .ordinary)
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
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf .ordinary)))))))
 (.node 1
 (.node 2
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
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,12⟩)))
 (.leaf (.first ⟨17,32,12⟩)))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨13,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨15,32,10⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,12⟩)))
 (.leaf (.first ⟨17,32,12⟩)))))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,3,3⟩)))))
 (.node 4
 (.leaf .ordinary)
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
 (.leaf (.first ⟨23,32,13⟩)))
 (.leaf (.first ⟨22,32,13⟩))))
 (.leaf (.first ⟨23,32,14⟩)))
 (.leaf (.first ⟨23,32,14⟩))))
 (.leaf .ordinary))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,11⟩)))
 (.leaf .ordinary)))
 (.leaf .ordinary)))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,13⟩)))
 (.leaf .ordinary)))))))))
 (.node 5
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨32,9,-12⟩))
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-11,-8⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨32,18,-3⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-15,-6⟩))
 (.leaf (.first ⟨22,32,9⟩)))))
 (.leaf .ordinary)))
 (.node 2
 (.leaf (.first ⟨32,13,-6⟩))
 (.node 4
 (.node 5
 (.leaf (.first ⟨32,17,-3⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,8⟩))))
 (.leaf (.first ⟨32,18,-3⟩)))))))
 (.leaf .ordinary)))
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨32,14,-5⟩)))
 (.leaf .ordinary))))
 (.leaf .ordinary)))))
 (.leaf (.first ⟨32,10,-12⟩)))
 (.node 4
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,8⟩))))
 (.leaf (.first ⟨32,14,-9⟩)))
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,8⟩))))
 (.leaf (.first ⟨32,15,-8⟩))))
 (.leaf .ordinary))
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨23,32,9⟩))
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩))))
 (.leaf (.first ⟨25,32,8⟩))))
 (.leaf (.first ⟨25,32,7⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.leaf (.first ⟨23,32,9⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-17,-5⟩))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨32,-17,-5⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.leaf (.first ⟨23,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩))))))
 (.node 2
 (.leaf (.first ⟨23,32,9⟩))
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,10⟩))
 (.node 3
 (.leaf (.second ⟨32,-17,-5⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.leaf (.first ⟨24,32,9⟩)))))))
 (.leaf .ordinary))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨23,32,10⟩))
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,10⟩))
 (.node 3
 (.leaf (.second ⟨-32,15,6⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨24,32,10⟩))))
 (.leaf (.first ⟨23,32,9⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,16,5⟩))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,16,6⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf (.second ⟨-32,16,5⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,6,6⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,6,6⟩))
 (.leaf (.first ⟨24,32,10⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,10⟩))
 (.node 3
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.leaf (.first ⟨24,32,9⟩)))
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,10⟩))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,16,5⟩))
 (.leaf (.first ⟨23,32,10⟩)))
 (.leaf (.first ⟨24,32,10⟩))))
 (.leaf (.first ⟨24,32,9⟩)))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,8⟩)))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,8⟩))))
 (.leaf (.first ⟨32,23,-1⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,9⟩))))
 (.node 5
 (.leaf (.first ⟨27,32,6⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,7⟩)))))))))
 (.leaf .ordinary))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.leaf (.first ⟨25,32,8⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.leaf (.first ⟨25,32,8⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,9⟩))))))
 (.node 2
 (.leaf (.first ⟨25,32,7⟩))
 (.leaf (.first ⟨25,32,8⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,15,6⟩))
 (.leaf (.first ⟨22,32,10⟩)))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,14,6⟩))
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨24,32,10⟩))))
 (.leaf (.first ⟨24,32,10⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,15,6⟩))
 (.node 2
 (.leaf (.second ⟨-32,15,6⟩))
 (.node 4
 (.leaf (.second ⟨-32,17,6⟩))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,15,5⟩))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.second ⟨-32,13,6⟩)))
 (.node 4
 (.leaf (.second ⟨-32,17,6⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨32,-6,-6⟩))
 (.leaf (.first ⟨24,32,10⟩))))
 (.leaf (.first ⟨24,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,14,6⟩))
 (.leaf (.second ⟨-32,14,6⟩)))
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,11⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,11⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,14,6⟩))
 (.node 4
 (.leaf (.second ⟨-32,16,6⟩))
 (.leaf (.second ⟨32,-12,-6⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨32,-3,-5⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.leaf (.first ⟨24,32,11⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,10⟩))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 4
 (.leaf (.second ⟨-32,17,6⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.leaf (.first ⟨23,32,10⟩)))
 (.leaf (.first ⟨24,32,10⟩))))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,10⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨24,32,10⟩)))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,10⟩)))
 (.leaf (.first ⟨26,32,9⟩))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,15,6⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf (.first ⟨24,32,10⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,16,6⟩))
 (.leaf (.second ⟨32,-11,-6⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,16,6⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 2
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.leaf (.first ⟨24,32,11⟩))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,11⟩))
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,12⟩))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf (.first ⟨24,32,11⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,10⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,9⟩))))
 (.node 5
 (.leaf (.first ⟨27,32,7⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,8⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩))))
 (.leaf (.first ⟨27,32,8⟩)))))))
 (.leaf .ordinary)))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,19,-4⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨32,19,-2⟩))
 (.leaf (.first ⟨26,32,6⟩)))
 (.leaf (.first ⟨32,20,-2⟩)))))
 (.leaf (.first ⟨32,14,-7⟩)))
 (.leaf (.first ⟨32,20,-3⟩)))))
 (.leaf (.first ⟨32,16,-6⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-16,-4⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-14,-5⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-16,-5⟩))
 (.node 2
 (.leaf (.second ⟨32,-16,-5⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩))))
 (.node 5
 (.leaf (.first ⟨23,32,8⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,9⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-16,-4⟩))
 (.node 2
 (.leaf (.second ⟨32,-17,-4⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,9⟩)))))))))
 (.leaf .ordinary)))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,13,-3⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-18,-4⟩))
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨32,9,-3⟩))))))
 (.node 5
 (.leaf (.first ⟨32,9,-6⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,12,-4⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨20,32,8⟩))
 (.node 4
 (.node 5
 (.leaf (.first ⟨21,32,9⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩))))
 (.leaf (.first ⟨22,32,8⟩))))
 (.leaf (.first ⟨20,32,8⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,8⟩))))
 (.node 5
 (.leaf (.first ⟨19,32,8⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,8⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩))))
 (.node 5
 (.leaf (.first ⟨22,32,8⟩))
 (.leaf (.first ⟨21,32,8⟩)))))
 (.node 2
 (.node 4
 (.leaf (.first ⟨14,32,8⟩))
 (.leaf (.first ⟨32,15,-1⟩)))
 (.leaf (.first ⟨19,32,8⟩))))))
 (.node 5
 (.leaf (.first ⟨32,16,-3⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,20,0⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-15,-3⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-17,-3⟩))
 (.node 2
 (.leaf (.second ⟨32,-17,-3⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,9⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-18,-2⟩))
 (.node 2
 (.leaf (.second ⟨32,-18,-3⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨17,32,9⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩)))
 (.leaf (.second ⟨32,-13,-3⟩))))))))
 (.leaf .ordinary)))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-18,-3⟩))
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.leaf (.first ⟨32,3,-3⟩))
 (.leaf .ordinary))
 (.leaf .ordinary)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-19,-3⟩))
 (.leaf .ordinary))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf .ordinary)))
 (.leaf .ordinary)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨14,32,8⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,8⟩)))
 (.leaf (.first ⟨32,12,-1⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,9⟩))))
 (.leaf (.first ⟨19,32,8⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨14,32,8⟩)))
 (.node 3
 (.leaf (.first ⟨32,2,-3⟩))
 (.leaf (.first ⟨11,32,8⟩))))
 (.leaf (.first ⟨32,11,-1⟩)))
 (.leaf (.first ⟨16,32,8⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨12,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,8,0⟩))))
 (.node 5
 (.leaf (.first ⟨32,10,-1⟩))
 (.leaf (.first ⟨32,7,-1⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨17,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨15,32,9⟩))))
 (.leaf (.first ⟨16,32,8⟩))))
 (.node 2
 (.leaf (.first ⟨32,4,-1⟩))
 (.leaf (.first ⟨32,11,1⟩))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨32,16,-1⟩))
 (.leaf (.first ⟨32,21,1⟩)))
 (.leaf (.first ⟨32,17,-1⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,14,0⟩)))))))))
 (.leaf .ordinary)))
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,16,-2⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,12,-1⟩))))
 (.leaf (.first ⟨32,12,-4⟩))))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨32,13,0⟩)))
 (.leaf .ordinary)))
 (.leaf .ordinary))
 (.node 5
 (.leaf (.first ⟨32,8,-3⟩))
 (.leaf .ordinary))))
 (.leaf .ordinary))))
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary)))))
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-17,-2⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-18,-2⟩))
 (.node 2
 (.leaf (.second ⟨32,-18,-2⟩))
 (.node 4
 (.node 5
 (.leaf (.second ⟨32,-21,-1⟩))
 (.leaf (.first ⟨9,32,9⟩)))
 (.leaf (.first ⟨32,12,1⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-19,-1⟩))
 (.leaf .ordinary))))
 (.leaf .ordinary)))
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨32,8,1⟩)))
 (.leaf .ordinary)))
 (.leaf .ordinary))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,9,0⟩)))
 (.leaf .ordinary))))))
 (.leaf .ordinary))
 (.leaf .ordinary)))
 (.leaf .ordinary)))
 (.leaf .ordinary))
 (.node 4
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-20,-3⟩))
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-18,-4⟩))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨32,-18,-4⟩))
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-19,-4⟩))
 (.node 4
 (.leaf (.second ⟨32,-20,-3⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.leaf (.first ⟨23,32,9⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-17,-5⟩))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨32,-18,-4⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,10,6⟩))
 (.leaf (.first ⟨24,32,9⟩)))
 (.node 3
 (.leaf (.second ⟨-32,10,5⟩))
 (.leaf (.first ⟨24,32,9⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-20,-3⟩))
 (.node 2
 (.leaf (.first ⟨22,32,10⟩))
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-20,-3⟩))
 (.node 2
 (.leaf (.second ⟨32,-20,-3⟩))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.first ⟨23,32,10⟩))
 (.leaf (.first ⟨23,32,9⟩))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-18,-4⟩))
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-19,-3⟩))
 (.node 4
 (.leaf (.second ⟨32,-21,-3⟩))
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 2
 (.leaf (.first ⟨23,32,10⟩))
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-19,-3⟩))
 (.node 4
 (.leaf (.second ⟨32,-21,-3⟩))
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,9⟩)))
 (.node 3
 (.leaf (.second ⟨32,-12,-5⟩))
 (.leaf (.first ⟨24,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-18,-4⟩))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨32,-18,-4⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,10,5⟩))
 (.leaf (.first ⟨24,32,9⟩)))
 (.node 3
 (.leaf (.second ⟨-32,11,5⟩))
 (.leaf (.first ⟨24,32,9⟩)))))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,8⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.leaf (.first ⟨25,32,9⟩))
 (.leaf (.first ⟨25,32,9⟩)))
 (.leaf (.first ⟨27,32,8⟩))))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-17,-5⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf (.second ⟨32,-17,-4⟩))
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,8,6⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,8,5⟩))
 (.leaf (.first ⟨24,32,10⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,16,5⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf (.second ⟨-32,16,5⟩))
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.node 3
 (.leaf (.second ⟨-32,19,4⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,6,5⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,7,5⟩))
 (.leaf (.first ⟨24,32,11⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,9,5⟩))
 (.leaf (.first ⟨24,32,9⟩)))
 (.node 3
 (.leaf (.second ⟨-32,9,5⟩))
 (.leaf (.first ⟨25,32,10⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,16,5⟩))
 (.node 2
 (.leaf (.second ⟨-32,16,5⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,16,5⟩))
 (.leaf (.second ⟨-32,16,5⟩)))
 (.node 2
 (.leaf (.second ⟨-32,16,5⟩))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))))
 (.leaf (.first ⟨24,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,8,5⟩))
 (.leaf (.first ⟨25,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,8,5⟩))
 (.leaf (.first ⟨25,32,10⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-17,-4⟩))
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.leaf (.first ⟨23,32,11⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 3
 (.leaf (.second ⟨32,-17,-4⟩))
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,8,5⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,8,5⟩))
 (.leaf (.first ⟨24,32,10⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,16,4⟩))
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,19,4⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩))))
 (.node 3
 (.leaf (.second ⟨-32,16,4⟩))
 (.leaf (.first ⟨24,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,7,5⟩))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.leaf (.second ⟨-32,7,5⟩))
 (.leaf (.first ⟨24,32,11⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,17,4⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,17,4⟩))
 (.leaf (.first ⟨24,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,9,5⟩))
 (.leaf (.first ⟨25,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,9,5⟩))
 (.leaf (.first ⟨25,32,10⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,17,4⟩))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.second ⟨-32,15,5⟩))))
 (.node 2
 (.leaf (.second ⟨-32,16,5⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,17,4⟩))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,8,5⟩))
 (.leaf (.first ⟨25,32,10⟩)))
 (.leaf (.first ⟨24,32,10⟩))))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,9⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,9⟩)))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,9⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,9⟩))))
 (.leaf (.first ⟨23,32,8⟩)))
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,9⟩))
 (.node 3
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.first ⟨23,32,9⟩))))
 (.leaf (.first ⟨24,32,8⟩))))
 (.leaf (.first ⟨23,32,8⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩))))
 (.leaf (.first ⟨23,32,8⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,17,4⟩))
 (.leaf (.first ⟨23,32,9⟩)))
 (.node 3
 (.leaf (.second ⟨-32,18,4⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.leaf (.first ⟨24,32,9⟩))))
 (.leaf (.first ⟨22,32,8⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,7⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,7⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨23,32,9⟩))
 (.node 3
 (.leaf (.first ⟨22,32,10⟩))
 (.leaf (.first ⟨24,32,10⟩))))
 (.leaf (.first ⟨25,32,9⟩)))
 (.leaf (.first ⟨24,32,9⟩)))
 (.leaf (.first ⟨24,32,9⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.first ⟨22,32,10⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.leaf (.first ⟨23,32,10⟩)))
 (.leaf (.first ⟨25,32,9⟩)))
 (.leaf (.first ⟨24,32,10⟩)))
 (.leaf (.first ⟨24,32,9⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,8⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-20,-2⟩))
 (.leaf (.first ⟨22,32,10⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-21,-2⟩))
 (.leaf (.first ⟨22,32,10⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-20,-3⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-12,-4⟩))
 (.leaf (.first ⟨23,32,9⟩)))
 (.node 3
 (.leaf (.second ⟨32,-12,-4⟩))
 (.leaf (.first ⟨23,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-18,-4⟩))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨32,-18,-3⟩))
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-11,-4⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.leaf (.first ⟨23,32,10⟩)))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.leaf (.second ⟨32,-12,-3⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.leaf (.first ⟨22,32,10⟩)))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩))))
 (.leaf (.first ⟨21,32,9⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.leaf (.first ⟨21,32,10⟩)))
 (.leaf (.first ⟨23,32,10⟩)))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,8⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,8⟩))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-18,-3⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf (.second ⟨32,-18,-3⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,9,4⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨32,-9,-4⟩))
 (.leaf (.first ⟨24,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,17,4⟩))
 (.leaf (.second ⟨-32,17,4⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,17,3⟩))
 (.leaf (.second ⟨-32,17,4⟩)))
 (.leaf (.first ⟨24,32,12⟩))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,7,4⟩))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.leaf (.second ⟨-32,7,4⟩))
 (.leaf (.first ⟨24,32,11⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,17,4⟩))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.leaf (.second ⟨-32,17,4⟩))
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,17,4⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨25,32,10⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-18,-3⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨22,32,11⟩)))
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-9,-4⟩))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,9⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,10⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩))))
 (.leaf (.first ⟨22,32,9⟩)))
 (.leaf (.first ⟨23,32,9⟩)))
 (.leaf (.first ⟨21,32,9⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,7⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,8⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,9⟩)))
 (.leaf (.first ⟨27,32,9⟩))))))))
 (.leaf .ordinary))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,15,5⟩))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.second ⟨-32,14,5⟩)))
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,15,5⟩))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.node 5
 (.leaf (.second ⟨-32,14,5⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))))
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨32,-6,-5⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf (.first ⟨24,32,10⟩)))))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨32,-6,-5⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf (.first ⟨24,32,10⟩)))))
 (.leaf (.first ⟨24,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,14,5⟩))
 (.node 4
 (.leaf (.second ⟨-32,16,5⟩))
 (.leaf (.second ⟨32,-12,-5⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,15,5⟩))
 (.node 4
 (.leaf (.second ⟨-32,16,5⟩))
 (.leaf (.second ⟨32,-12,-5⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.leaf (.first ⟨24,32,12⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨32,-3,-5⟩))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-4,-5⟩))
 (.leaf (.second ⟨32,-3,-4⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.node 5
 (.leaf (.first ⟨23,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,10⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf (.first ⟨24,32,10⟩)))
 (.leaf (.first ⟨24,32,11⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,15,5⟩))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,4⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,16,4⟩))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,18,4⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,17,4⟩))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.leaf (.first ⟨24,32,12⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨32,-5,-5⟩))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,9,5⟩))
 (.leaf (.first ⟨24,32,10⟩)))
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf (.first ⟨24,32,11⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨32,-5,-4⟩))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.second ⟨-32,13,5⟩)))
 (.node 4
 (.leaf (.second ⟨-32,16,5⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨24,32,12⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,4⟩))
 (.leaf (.second ⟨32,-13,-4⟩)))
 (.node 4
 (.leaf (.second ⟨-32,16,4⟩))
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨24,32,12⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-4,-4⟩))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,17,5⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨25,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,10⟩))))
 (.leaf (.first ⟨26,32,10⟩)))
 (.leaf (.first ⟨25,32,10⟩)))
 (.leaf (.first ⟨26,32,10⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,11⟩)))
 (.leaf (.first ⟨25,32,11⟩)))
 (.leaf (.first ⟨26,32,10⟩)))
 (.leaf (.first ⟨26,32,11⟩)))
 (.leaf (.first ⟨26,32,10⟩))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.second ⟨-32,16,6⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨24,32,12⟩))))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,12⟩)))
 (.leaf (.first ⟨24,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨24,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨24,32,12⟩)))
 (.leaf (.first ⟨24,32,12⟩)))
 (.leaf (.first ⟨24,32,12⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,11⟩))))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,10⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,9⟩)))
 (.leaf (.first ⟨27,32,9⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,11⟩))))
 (.leaf (.first ⟨27,32,10⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,16,4⟩))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,18,4⟩))
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨24,32,12⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,16,4⟩))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨24,32,12⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨32,-5,-4⟩))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩)))
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf (.first ⟨24,32,12⟩)))
 (.leaf (.first ⟨24,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,12⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,12⟩)))
 (.leaf (.first ⟨24,32,13⟩)))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,12⟩)))
 (.leaf (.first ⟨26,32,12⟩)))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,11⟩)))
 (.leaf (.first ⟨25,32,11⟩)))
 (.leaf (.first ⟨27,32,10⟩)))
 (.leaf (.first ⟨26,32,12⟩))))))
 (.leaf .ordinary)))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨32,17,-1⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,7⟩))))
 (.leaf (.first ⟨32,20,-1⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.first ⟨32,17,-1⟩))
 (.leaf (.first ⟨25,32,8⟩)))
 (.leaf (.first ⟨23,32,8⟩)))
 (.leaf (.first ⟨28,32,6⟩))))
 (.leaf (.first ⟨32,20,0⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,8⟩)))
 (.leaf (.first ⟨32,10,1⟩)))
 (.leaf (.first ⟨32,17,1⟩)))
 (.leaf (.first ⟨25,32,8⟩)))
 (.leaf (.first ⟨32,18,2⟩)))))
 (.leaf (.first ⟨32,15,-3⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,8⟩)))
 (.node 3
 (.leaf (.first ⟨32,14,0⟩))
 (.leaf (.first ⟨28,32,10⟩))))
 (.leaf (.first ⟨32,26,4⟩)))))
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.first ⟨20,32,10⟩))
 (.leaf (.first ⟨19,32,10⟩))))
 (.leaf (.first ⟨32,10,1⟩)))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,9⟩)))
 (.leaf (.first ⟨32,13,0⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.leaf (.first ⟨21,32,12⟩)))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,10⟩)))
 (.leaf (.first ⟨24,32,10⟩)))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,9⟩)))
 (.leaf (.first ⟨32,7,1⟩)))
 (.leaf (.first ⟨32,14,1⟩)))
 (.leaf (.first ⟨24,32,10⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,13,4⟩))))
 (.leaf .ordinary))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,12⟩)))
 (.leaf .ordinary))
 (.leaf .ordinary)))
 (.leaf (.first ⟨32,19,6⟩))))
 (.leaf (.first ⟨32,18,0⟩))))))
 (.node 4
 (.node 5
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨16,32,11⟩))
 (.node 4
 (.leaf (.first ⟨13,32,12⟩))
 (.leaf (.first ⟨17,32,11⟩))))
 (.leaf .ordinary)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,13,-8⟩))))))
 (.leaf .ordinary))
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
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
 (.leaf (.first ⟨21,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨22,32,11⟩))
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf (.first ⟨22,32,11⟩))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.second ⟨-32,20,7⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩))))
 (.node 5
 (.leaf (.first ⟨22,32,11⟩))
 (.leaf (.first ⟨22,32,12⟩))))
 (.leaf (.first ⟨22,32,12⟩)))
 (.leaf (.first ⟨22,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩))))
 (.leaf (.first ⟨22,32,12⟩)))
 (.leaf (.first ⟨22,32,12⟩)))
 (.leaf (.first ⟨22,32,12⟩))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩))))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨19,32,11⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))))
 (.leaf (.first ⟨18,32,12⟩)))
 (.leaf (.first ⟨19,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,12⟩)))
 (.leaf (.first ⟨21,32,12⟩)))
 (.leaf (.first ⟨21,32,12⟩)))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary)))
 (.leaf .ordinary)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary)))
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,11⟩)))
 (.leaf .ordinary)))
 (.leaf .ordinary))
 (.leaf .ordinary)))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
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
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,13⟩)))
 (.leaf (.first ⟨22,32,13⟩)))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨22,32,13⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,13⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,13⟩)))
 (.leaf (.first ⟨22,32,13⟩)))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨23,32,12⟩))))
 (.leaf (.first ⟨22,32,13⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,13⟩)))
 (.leaf (.first ⟨23,32,14⟩))))
 (.leaf (.first ⟨22,32,14⟩)))
 (.leaf (.first ⟨23,32,14⟩))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,13⟩)))
 (.leaf .ordinary))))
 (.leaf .ordinary))
 (.leaf .ordinary)))
 (.leaf .ordinary)))
 (.node 5
 (.node 2
 (.node 4
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,8⟩))))
 (.leaf (.first ⟨32,15,-6⟩)))
 (.leaf (.first ⟨32,12,-8⟩)))
 (.leaf (.first ⟨32,15,-8⟩)))
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩))))
 (.node 5
 (.leaf (.first ⟨25,32,9⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,10⟩)))))
 (.node 4
 (.node 5
 (.leaf (.first ⟨22,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf (.first ⟨25,32,9⟩))))
 (.leaf (.first ⟨25,32,8⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,11⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,12⟩))))
 (.leaf (.first ⟨25,32,11⟩))))
 (.leaf (.first ⟨25,32,10⟩)))))
 (.leaf .ordinary))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,11⟩))))
 (.leaf .ordinary)))
 (.leaf (.first ⟨30,32,6⟩))))
 (.leaf (.first ⟨32,22,0⟩)))
 (.node 4
 (.node 5
 (.leaf (.first ⟨32,15,-6⟩))
 (.leaf (.first ⟨27,32,11⟩)))
 (.leaf (.first ⟨32,26,6⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,13⟩))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,11⟩)))
 (.leaf (.first ⟨25,32,12⟩))))
 (.leaf (.first ⟨24,32,12⟩)))
 (.leaf (.first ⟨25,32,11⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,13⟩))))
 (.leaf .ordinary))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,13⟩)))
 (.leaf .ordinary))
 (.leaf (.first ⟨29,32,13⟩))))
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.leaf (.first ⟨32,28,11⟩)))
 (.leaf .ordinary)))))

theorem slab00_checked : tree00.check (PlateauMatrixChecker.initial 0)=true := by decide +kernel

end Erdos513.Certificates.PlateauMatrixCertificate
