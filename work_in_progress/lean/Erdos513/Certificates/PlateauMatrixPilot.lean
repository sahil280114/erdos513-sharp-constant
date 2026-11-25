import Erdos513.Certificates.PlateauMatrixDomain

set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.PlateauMatrixChecker

theorem pilot_slab9 : check 40 (initial 9)=true := by decide +kernel

end Erdos513.Certificates.PlateauMatrixChecker
