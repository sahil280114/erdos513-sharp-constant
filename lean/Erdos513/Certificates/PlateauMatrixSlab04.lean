/- Untrusted rational witness tree; the theorem below is checked by Lean's kernel. -/
import Erdos513.Certificates.PlateauMatrixCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.PlateauMatrixCertificate

def tree04 : Tree :=
(.node 2
 (.node 4
 (.node 5
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨12,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,9⟩)))))))))))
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
 (.leaf (.second ⟨-32,23,4⟩))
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
 (.leaf .ordinary)
 (.leaf .ordinary))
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
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,22,6⟩))
 (.leaf (.first ⟨17,32,10⟩)))
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,10⟩))))
 (.leaf (.first ⟨18,32,10⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,23,4⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨-32,23,5⟩))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨19,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))))))))
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,20,8⟩))
 (.leaf (.first ⟨21,32,9⟩)))
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨-32,20,7⟩))
 (.leaf (.second ⟨-32,20,7⟩))))
 (.leaf (.first ⟨21,32,10⟩))))))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,10⟩))))
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf (.first ⟨16,32,11⟩))
 (.leaf (.first ⟨22,32,9⟩)))))
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,10⟩))))
 (.node 5
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩)))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.second ⟨32,-21,-7⟩)))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,11⟩)))
 (.leaf (.first ⟨20,32,11⟩))))))
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,19,9⟩))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨17,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,19,9⟩))
 (.node 5
 (.leaf (.first ⟨18,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩)))))))
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,19,8⟩))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,19,8⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))))))
 (.leaf (.first ⟨22,32,10⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,18,9⟩))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩))))
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,19,9⟩))
 (.leaf (.first ⟨19,32,10⟩)))
 (.leaf (.first ⟨19,32,10⟩))))
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.second ⟨-32,17,9⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.second ⟨-32,19,9⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,11⟩))))
 (.node 5
 (.leaf (.first ⟨20,32,10⟩))
 (.leaf (.first ⟨21,32,10⟩))))
 (.leaf (.first ⟨20,32,11⟩))))
 (.leaf (.first ⟨23,32,10⟩)))))))))))
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.second ⟨-32,20,6⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.second ⟨32,-21,-4⟩))))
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
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨13,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨-32,23,4⟩))
 (.leaf (.first ⟨10,32,10⟩)))))
 (.node 5
 (.leaf (.first ⟨32,12,-4⟩))
 (.node 3
 (.leaf (.second ⟨-32,20,7⟩))
 (.leaf (.first ⟨18,32,8⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,10⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.first ⟨32,9,-6⟩))
 (.leaf (.first ⟨32,12,-5⟩)))
 (.leaf .ordinary))
 (.leaf (.first ⟨21,32,8⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,20,7⟩))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨16,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,9⟩))))))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary)))
 (.leaf (.first ⟨21,32,9⟩))))))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨-32,19,8⟩))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-20,-6⟩))
 (.leaf (.second ⟨32,-19,-7⟩)))
 (.leaf .ordinary))))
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
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,10⟩))))
 (.node 5
 (.leaf (.first ⟨20,32,9⟩))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,20,8⟩))
 (.leaf (.first ⟨18,32,10⟩)))
 (.leaf (.first ⟨18,32,10⟩)))
 (.leaf (.first ⟨17,32,10⟩)))
 (.leaf (.first ⟨22,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,19,9⟩))
 (.leaf (.first ⟨20,32,10⟩)))
 (.node 3
 (.leaf (.second ⟨-32,20,8⟩))
 (.leaf (.first ⟨21,32,11⟩))))
 (.leaf (.first ⟨22,32,9⟩))))
 (.leaf .ordinary))))))))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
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
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨17,32,9⟩))
 (.leaf (.second ⟨-32,24,4⟩)))))))
 (.leaf (.second ⟨32,-24,-2⟩)))))))
 (.leaf .ordinary))))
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
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨12,32,8⟩))))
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
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.first ⟨9,32,8⟩))
 (.leaf (.first ⟨32,6,0⟩)))))
 (.leaf .ordinary)))
 (.leaf .ordinary))))
 (.leaf .ordinary)))))))
 (.leaf .ordinary)))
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
 (.leaf .ordinary)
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
 (.leaf (.first ⟨21,32,10⟩))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,9⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩))))
 (.leaf (.first ⟨21,32,9⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩))))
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
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩))))
 (.leaf (.first ⟨20,32,10⟩))))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨32,-23,-4⟩))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨20,32,11⟩))))))))
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.second ⟨-32,19,7⟩))
 (.leaf (.second ⟨-32,19,6⟩))))))
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,23,5⟩))
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 4
 (.node 5
 (.leaf (.first ⟨21,32,11⟩))
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨22,32,10⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨20,32,10⟩))
 (.node 3
 (.leaf (.second ⟨-32,23,5⟩))
 (.leaf (.first ⟨21,32,10⟩))))
 (.leaf (.first ⟨22,32,9⟩)))
 (.leaf (.first ⟨22,32,10⟩)))))
 (.node 3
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
 (.leaf (.second ⟨-32,20,6⟩))
 (.leaf (.first ⟨19,32,10⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨-32,20,5⟩))
 (.leaf (.first ⟨19,32,10⟩))))))))
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.leaf (.first ⟨22,32,11⟩)))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨-32,23,4⟩))
 (.leaf (.first ⟨21,32,10⟩)))
 (.leaf (.first ⟨20,32,10⟩)))
 (.leaf (.first ⟨22,32,10⟩)))
 (.leaf (.first ⟨22,32,10⟩))))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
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
 (.leaf (.first ⟨20,32,10⟩))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,9⟩)))
 (.leaf (.first ⟨15,32,9⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,10⟩)))
 (.leaf (.first ⟨17,32,10⟩)))
 (.leaf (.first ⟨19,32,10⟩))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨32,-25,0⟩))
 (.leaf (.first ⟨17,32,10⟩)))))))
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
 (.leaf (.first ⟨20,32,12⟩))))))
 (.leaf .ordinary))
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.second ⟨-32,20,5⟩))
 (.leaf (.second ⟨32,-20,-5⟩))))))
 (.leaf (.first ⟨22,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩))))))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,12⟩)))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨21,32,11⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩)))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨21,32,12⟩))))))
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf (.second ⟨-32,19,7⟩)))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,10⟩)))))
 (.node 4
 (.leaf (.second ⟨-32,20,7⟩))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))))))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.second ⟨32,-18,-7⟩))
 (.leaf (.first ⟨21,32,11⟩)))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))))
 (.node 4
 (.node 5
 (.leaf (.second ⟨32,-20,-7⟩))
 (.leaf (.second ⟨32,-20,-6⟩)))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf (.first ⟨21,32,11⟩))))))
 (.leaf (.first ⟨23,32,11⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨21,32,11⟩)))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩))))
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨21,32,11⟩))))
 (.leaf (.first ⟨23,32,11⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨21,32,12⟩)))
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨23,32,12⟩))))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,13⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨20,32,11⟩))))
 (.leaf (.first ⟨20,32,12⟩))))
 (.leaf (.first ⟨23,32,12⟩)))
 (.leaf (.first ⟨22,32,12⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,13⟩)))
 (.leaf (.first ⟨22,32,13⟩)))
 (.leaf (.first ⟨23,32,12⟩)))))))))
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.second ⟨32,-21,-3⟩))
 (.leaf .ordinary))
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
 (.leaf .ordinary)
 (.leaf (.first ⟨8,32,10⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.first ⟨3,32,9⟩))
 (.leaf (.first ⟨9,32,10⟩))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨17,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨15,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨17,32,10⟩)))
 (.leaf (.first ⟨18,32,11⟩)))
 (.leaf (.first ⟨16,32,10⟩))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,11⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,20,6⟩))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨18,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,10⟩))))))
 (.node 2
 (.leaf (.second ⟨-32,20,7⟩))
 (.leaf (.first ⟨13,32,10⟩))))
 (.leaf (.first ⟨21,32,9⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,21,5⟩))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,10⟩)))
 (.leaf (.first ⟨16,32,10⟩)))))
 (.node 2
 (.leaf (.second ⟨-32,20,6⟩))
 (.leaf (.first ⟨13,32,10⟩))))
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
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.leaf (.first ⟨7,32,10⟩)))))
 (.leaf .ordinary))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨14,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨11,32,9⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,11⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨16,32,10⟩))))
 (.leaf (.first ⟨32,9,0⟩)))
 (.leaf (.first ⟨21,32,10⟩)))
 (.leaf (.first ⟨17,32,10⟩)))))
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf (.second ⟨32,-20,-6⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,12⟩))))))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,13⟩))))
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
 (.leaf (.first ⟨20,32,11⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩))))
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,20,7⟩))
 (.leaf (.first ⟨19,32,10⟩)))
 (.leaf (.first ⟨19,32,10⟩)))
 (.leaf (.first ⟨18,32,10⟩)))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.leaf (.second ⟨-32,20,6⟩))
 (.leaf (.first ⟨19,32,10⟩)))
 (.leaf (.first ⟨20,32,11⟩)))
 (.leaf (.first ⟨19,32,10⟩)))
 (.leaf (.first ⟨23,32,10⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf (.second ⟨32,-20,-8⟩))
 (.leaf (.first ⟨21,32,11⟩)))
 (.leaf (.first ⟨21,32,12⟩)))
 (.leaf (.first ⟨23,32,11⟩))))
 (.leaf .ordinary)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,12⟩)))
 (.leaf (.first ⟨19,32,12⟩)))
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
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨13,32,10⟩)))
 (.leaf .ordinary)))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨17,32,11⟩))))))
 (.leaf .ordinary)))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 3
 (.leaf (.first ⟨32,3,-2⟩))
 (.leaf (.first ⟨23,32,14⟩)))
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
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,14⟩)))
 (.leaf .ordinary))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,13⟩)))
 (.leaf .ordinary)))))))))
 (.node 5
 (.node 2
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,17,-5⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.first ⟨32,12,-6⟩))
 (.leaf (.first ⟨32,17,-4⟩))))))
 (.leaf (.first ⟨32,9,-10⟩))))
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
 (.leaf .ordinary))
 (.node 4
 (.node 5
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,6⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.leaf (.first ⟨21,32,8⟩))
 (.node 3
 (.leaf (.second ⟨-32,15,8⟩))
 (.leaf (.first ⟨23,32,8⟩))))
 (.leaf (.first ⟨32,22,-1⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.leaf (.first ⟨32,18,-3⟩)))
 (.leaf (.first ⟨24,32,8⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,13,8⟩))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩))))
 (.leaf (.first ⟨32,18,-2⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,9⟩))))
 (.leaf (.first ⟨23,32,8⟩)))))
 (.leaf (.first ⟨24,32,8⟩))))
 (.leaf (.first ⟨27,32,6⟩)))))))
 (.leaf (.first ⟨32,14,-6⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,7⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.first ⟨22,32,9⟩))
 (.leaf (.first ⟨22,32,9⟩)))
 (.leaf (.first ⟨22,32,8⟩)))
 (.leaf (.first ⟨25,32,8⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨32,-11,-8⟩))
 (.node 4
 (.node 5
 (.leaf (.first ⟨21,32,10⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))
 (.leaf (.first ⟨24,32,9⟩))))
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
 (.leaf (.first ⟨23,32,9⟩))))
 (.leaf (.first ⟨25,32,9⟩))))
 (.leaf (.first ⟨27,32,7⟩)))
 (.leaf (.first ⟨26,32,9⟩))))))
 (.leaf (.first ⟨32,21,-2⟩))))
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
 (.leaf (.first ⟨32,17,-6⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨32,-15,-6⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.node 2
 (.leaf (.first ⟨17,32,8⟩))
 (.leaf (.first ⟨20,32,8⟩)))
 (.node 2
 (.node 4
 (.leaf (.first ⟨14,32,8⟩))
 (.leaf (.first ⟨32,15,-1⟩)))
 (.leaf (.first ⟨19,32,8⟩))))))
 (.node 5
 (.leaf (.first ⟨32,15,-4⟩))
 (.leaf (.first ⟨32,13,-3⟩)))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨32,-18,-3⟩))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-21,-3⟩))
 (.node 2
 (.node 4
 (.leaf (.second ⟨32,-23,-2⟩))
 (.leaf (.first ⟨32,11,-1⟩)))
 (.leaf (.first ⟨16,32,8⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨32,-22,-1⟩))
 (.node 2
 (.leaf (.first ⟨32,4,-1⟩))
 (.leaf (.first ⟨32,11,1⟩))))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,17,-1⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,13,0⟩)))))))))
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
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨32,13,-6⟩)))
 (.leaf .ordinary)))))
 (.leaf .ordinary))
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
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf .ordinary)
 (.leaf (.second ⟨-32,15,7⟩))))
 (.leaf (.first ⟨23,32,8⟩)))
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨-32,17,5⟩))
 (.node 4
 (.leaf (.second ⟨-32,18,5⟩))
 (.leaf (.second ⟨-32,14,6⟩)))))
 (.leaf (.first ⟨22,32,8⟩))))
 (.node 5
 (.leaf (.first ⟨32,22,0⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨27,32,7⟩)))))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,14,7⟩))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨-32,17,6⟩))
 (.leaf (.first ⟨20,32,9⟩)))))
 (.node 5
 (.leaf (.first ⟨32,18,-1⟩))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,8⟩)))))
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
 (.leaf (.first ⟨32,18,-1⟩))
 (.leaf (.first ⟨24,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨24,32,8⟩)))))))
 (.leaf (.first ⟨24,32,9⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,15,6⟩))
 (.leaf (.second ⟨-32,14,6⟩)))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨-32,17,6⟩))
 (.leaf (.first ⟨19,32,9⟩))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf (.second ⟨-32,18,5⟩))
 (.leaf (.first ⟨19,32,9⟩)))))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,8⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))))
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
 (.leaf (.first ⟨24,32,9⟩)))
 (.leaf (.first ⟨23,32,9⟩))))))
 (.leaf (.first ⟨24,32,9⟩))))
 (.node 5
 (.leaf (.first ⟨27,32,7⟩))
 (.leaf (.first ⟨27,32,8⟩)))))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨-32,18,4⟩))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.second ⟨-32,15,5⟩)))))
 (.leaf (.first ⟨21,32,9⟩)))
 (.node 3
 (.node 1
 (.leaf .ordinary)
 (.leaf (.second ⟨-32,18,3⟩)))
 (.leaf (.first ⟨20,32,9⟩))))
 (.node 5
 (.leaf (.first ⟨32,20,1⟩))
 (.leaf (.first ⟨32,18,1⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,16,5⟩))
 (.node 4
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨19,32,10⟩))))
 (.node 5
 (.leaf (.first ⟨32,17,0⟩))
 (.leaf (.first ⟨32,17,1⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,10⟩)))
 (.leaf (.first ⟨20,32,10⟩)))
 (.leaf (.first ⟨22,32,9⟩)))))
 (.leaf (.first ⟨24,32,10⟩)))
 (.node 3
 (.node 1
 (.leaf (.second ⟨-32,16,4⟩))
 (.node 2
 (.leaf (.first ⟨32,15,1⟩))
 (.leaf (.first ⟨21,32,10⟩))))
 (.leaf (.first ⟨24,32,10⟩))))
 (.leaf (.first ⟨27,32,8⟩)))))))
 (.node 5
 (.leaf (.first ⟨32,15,-4⟩))
 (.leaf (.first ⟨32,14,-3⟩))))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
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
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))
 (.leaf (.first ⟨23,32,9⟩)))
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.leaf (.first ⟨22,32,10⟩)))
 (.leaf (.first ⟨24,32,9⟩))))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,9⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))
 (.leaf (.first ⟨24,32,9⟩)))
 (.leaf (.first ⟨23,32,9⟩))))
 (.leaf (.first ⟨25,32,10⟩)))
 (.node 3
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩)))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,10⟩))))
 (.leaf (.first ⟨23,32,10⟩)))
 (.leaf (.first ⟨23,32,10⟩)))
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨23,32,10⟩)))
 (.leaf (.first ⟨22,32,10⟩)))
 (.leaf (.first ⟨24,32,9⟩)))
 (.leaf (.first ⟨24,32,10⟩))))
 (.leaf (.first ⟨25,32,10⟩))))
 (.leaf (.first ⟨27,32,8⟩)))
 (.leaf (.first ⟨26,32,10⟩)))))
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨26,32,11⟩))))
 (.leaf (.first ⟨32,26,4⟩))))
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
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,17,6⟩))
 (.node 4
 (.node 5
 (.leaf (.second ⟨-32,18,6⟩))
 (.leaf (.second ⟨-32,18,6⟩)))
 (.leaf (.first ⟨32,12,-3⟩))))
 (.leaf (.first ⟨32,7,-4⟩)))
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
 (.node 1
 (.node 2
 (.leaf (.second ⟨-32,17,5⟩))
 (.node 4
 (.leaf (.second ⟨-32,18,5⟩))
 (.leaf (.first ⟨32,11,-2⟩))))
 (.leaf .ordinary))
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
 (.leaf (.first ⟨32,19,4⟩))
 (.leaf (.first ⟨32,19,6⟩))))
 (.leaf (.first ⟨32,19,1⟩))))))
 (.node 4
 (.node 5
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.node 2
 (.leaf .ordinary)
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.node 1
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
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨20,32,11⟩))))
 (.leaf (.first ⟨20,32,10⟩)))
 (.leaf .ordinary))))
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨21,32,11⟩)))
 (.node 3
 (.leaf (.second ⟨32,-19,-9⟩))
 (.leaf (.first ⟨21,32,11⟩))))
 (.leaf (.first ⟨22,32,11⟩)))
 (.leaf .ordinary))))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary))))
 (.node 2
 (.node 4
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary))
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary)))
 (.leaf .ordinary)))))
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.leaf .ordinary)
 (.leaf .ordinary))))
 (.node 2
 (.node 4
 (.leaf .ordinary)
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.node 1
 (.leaf .ordinary)
 (.node 2
 (.leaf (.second ⟨32,-18,-7⟩))
 (.leaf .ordinary))))
 (.leaf .ordinary))
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨22,32,12⟩)))
 (.leaf .ordinary)))
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.leaf .ordinary)))
 (.leaf .ordinary)))
 (.node 5
 (.node 2
 (.leaf (.first ⟨32,24,0⟩))
 (.leaf (.first ⟨32,30,7⟩)))
 (.node 2
 (.node 4
 (.node 5
 (.node 1
 (.node 2
 (.node 4
 (.node 5
 (.node 3
 (.leaf .ordinary)
 (.leaf (.first ⟨25,32,11⟩)))
 (.leaf .ordinary))
 (.leaf (.first ⟨31,32,10⟩)))
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.leaf .ordinary))
 (.leaf .ordinary)))))

theorem slab04_checked : tree04.check (PlateauMatrixChecker.initial 4)=true := by decide +kernel

end Erdos513.Certificates.PlateauMatrixCertificate
