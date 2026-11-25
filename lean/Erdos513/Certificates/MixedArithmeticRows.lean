import Erdos513.Certificates.MixedArithmeticBasis00
import Erdos513.Certificates.MixedArithmeticBasis01
import Erdos513.Certificates.MixedArithmeticBasis02
import Erdos513.Certificates.MixedArithmeticBasis03
import Erdos513.Certificates.MixedArithmeticBasis04
import Erdos513.Certificates.MixedArithmeticBasis05
import Erdos513.Certificates.MixedArithmeticBasis06
import Erdos513.Certificates.MixedArithmeticBasis07
import Erdos513.Certificates.MixedArithmeticBasis08
import Erdos513.Certificates.MixedArithmeticBasis09
import Erdos513.Certificates.MixedArithmeticBasis10
import Erdos513.Certificates.MixedArithmeticBasis11
import Erdos513.Certificates.MixedArithmeticBasis12
import Erdos513.Certificates.MixedArithmeticBasis13
import Erdos513.Certificates.MixedArithmeticBasis14
import Erdos513.Certificates.MixedArithmeticBasis15

namespace Erdos513.Certificates.MixedArithmeticData
open MixedArithmeticSampleBasis Certificates.IntervalKernel.Annotated
set_option maxRecDepth 400000
set_option maxHeartbeats 0

def rowsTable : Table (List Basis) := .branch 64 (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (row000)) (.leaf (row001))) (.branch 1 (.leaf (row002)) (.leaf (row003)))) (.branch 2 (.branch 1 (.leaf (row004)) (.leaf (row005))) (.branch 1 (.leaf (row006)) (.leaf (row007))))) (.branch 4 (.branch 2 (.branch 1 (.leaf (row008)) (.leaf (row009))) (.branch 1 (.leaf (row010)) (.leaf (row011)))) (.branch 2 (.branch 1 (.leaf (row012)) (.leaf (row013))) (.branch 1 (.leaf (row014)) (.leaf (row015)))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (row016)) (.leaf (row017))) (.branch 1 (.leaf (row018)) (.leaf (row019)))) (.branch 2 (.branch 1 (.leaf (row020)) (.leaf (row021))) (.branch 1 (.leaf (row022)) (.leaf (row023))))) (.branch 4 (.branch 2 (.branch 1 (.leaf (row024)) (.leaf (row025))) (.branch 1 (.leaf (row026)) (.leaf (row027)))) (.branch 2 (.branch 1 (.leaf (row028)) (.leaf (row029))) (.branch 1 (.leaf (row030)) (.leaf (row031))))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (row032)) (.leaf (row033))) (.branch 1 (.leaf (row034)) (.leaf (row035)))) (.branch 2 (.branch 1 (.leaf (row036)) (.leaf (row037))) (.branch 1 (.leaf (row038)) (.leaf (row039))))) (.branch 4 (.branch 2 (.branch 1 (.leaf (row040)) (.leaf (row041))) (.branch 1 (.leaf (row042)) (.leaf (row043)))) (.branch 2 (.branch 1 (.leaf (row044)) (.leaf (row045))) (.branch 1 (.leaf (row046)) (.leaf (row047)))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (row048)) (.leaf (row049))) (.branch 1 (.leaf (row050)) (.leaf (row051)))) (.branch 2 (.branch 1 (.leaf (row052)) (.leaf (row053))) (.branch 1 (.leaf (row054)) (.leaf (row055))))) (.branch 4 (.branch 2 (.branch 1 (.leaf (row056)) (.leaf (row057))) (.branch 1 (.leaf (row058)) (.leaf (row059)))) (.branch 2 (.branch 1 (.leaf (row060)) (.leaf (row061))) (.branch 1 (.leaf (row062)) (.leaf (row063)))))))) (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (row064)) (.leaf (row065))) (.branch 1 (.leaf (row066)) (.leaf (row067)))) (.branch 2 (.branch 1 (.leaf (row068)) (.leaf (row069))) (.branch 1 (.leaf (row070)) (.leaf (row071))))) (.branch 4 (.branch 2 (.branch 1 (.leaf (row072)) (.leaf (row073))) (.branch 1 (.leaf (row074)) (.leaf (row075)))) (.branch 2 (.branch 1 (.leaf (row076)) (.leaf (row077))) (.branch 1 (.leaf (row078)) (.leaf (row079)))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (row080)) (.leaf (row081))) (.branch 1 (.leaf (row082)) (.leaf (row083)))) (.branch 2 (.branch 1 (.leaf (row084)) (.leaf (row085))) (.branch 1 (.leaf (row086)) (.leaf (row087))))) (.branch 4 (.branch 2 (.branch 1 (.leaf (row088)) (.leaf (row089))) (.branch 1 (.leaf (row090)) (.leaf (row091)))) (.branch 2 (.branch 1 (.leaf (row092)) (.leaf (row093))) (.branch 1 (.leaf (row094)) (.leaf (row095))))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (row096)) (.leaf (row097))) (.branch 1 (.leaf (row098)) (.leaf (row099)))) (.branch 2 (.branch 1 (.leaf (row100)) (.leaf (row101))) (.branch 1 (.leaf (row102)) (.leaf (row103))))) (.branch 4 (.branch 2 (.branch 1 (.leaf (row104)) (.leaf (row105))) (.branch 1 (.leaf (row106)) (.leaf (row107)))) (.branch 2 (.branch 1 (.leaf (row108)) (.leaf (row109))) (.branch 1 (.leaf (row110)) (.leaf (row111)))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (row112)) (.leaf (row113))) (.branch 1 (.leaf (row114)) (.leaf (row115)))) (.branch 2 (.branch 1 (.leaf (row116)) (.leaf (row117))) (.branch 1 (.leaf (row118)) (.leaf (row119))))) (.branch 4 (.branch 2 (.branch 1 (.leaf (row120)) (.leaf (row121))) (.branch 1 (.leaf (row122)) (.leaf (row123)))) (.branch 2 (.branch 1 (.leaf (row124)) (.leaf (row125))) (.branch 1 (.leaf (row126)) (.leaf (row127))))))))
def rows (j : ZMod 128) : List Basis := rowsTable.get [] j.val
theorem rows_checked (j : ZMod 128) : rows j=row j := by
  fin_cases j
  · exact row000_checked
  · exact row001_checked
  · exact row002_checked
  · exact row003_checked
  · exact row004_checked
  · exact row005_checked
  · exact row006_checked
  · exact row007_checked
  · exact row008_checked
  · exact row009_checked
  · exact row010_checked
  · exact row011_checked
  · exact row012_checked
  · exact row013_checked
  · exact row014_checked
  · exact row015_checked
  · exact row016_checked
  · exact row017_checked
  · exact row018_checked
  · exact row019_checked
  · exact row020_checked
  · exact row021_checked
  · exact row022_checked
  · exact row023_checked
  · exact row024_checked
  · exact row025_checked
  · exact row026_checked
  · exact row027_checked
  · exact row028_checked
  · exact row029_checked
  · exact row030_checked
  · exact row031_checked
  · exact row032_checked
  · exact row033_checked
  · exact row034_checked
  · exact row035_checked
  · exact row036_checked
  · exact row037_checked
  · exact row038_checked
  · exact row039_checked
  · exact row040_checked
  · exact row041_checked
  · exact row042_checked
  · exact row043_checked
  · exact row044_checked
  · exact row045_checked
  · exact row046_checked
  · exact row047_checked
  · exact row048_checked
  · exact row049_checked
  · exact row050_checked
  · exact row051_checked
  · exact row052_checked
  · exact row053_checked
  · exact row054_checked
  · exact row055_checked
  · exact row056_checked
  · exact row057_checked
  · exact row058_checked
  · exact row059_checked
  · exact row060_checked
  · exact row061_checked
  · exact row062_checked
  · exact row063_checked
  · exact row064_checked
  · exact row065_checked
  · exact row066_checked
  · exact row067_checked
  · exact row068_checked
  · exact row069_checked
  · exact row070_checked
  · exact row071_checked
  · exact row072_checked
  · exact row073_checked
  · exact row074_checked
  · exact row075_checked
  · exact row076_checked
  · exact row077_checked
  · exact row078_checked
  · exact row079_checked
  · exact row080_checked
  · exact row081_checked
  · exact row082_checked
  · exact row083_checked
  · exact row084_checked
  · exact row085_checked
  · exact row086_checked
  · exact row087_checked
  · exact row088_checked
  · exact row089_checked
  · exact row090_checked
  · exact row091_checked
  · exact row092_checked
  · exact row093_checked
  · exact row094_checked
  · exact row095_checked
  · exact row096_checked
  · exact row097_checked
  · exact row098_checked
  · exact row099_checked
  · exact row100_checked
  · exact row101_checked
  · exact row102_checked
  · exact row103_checked
  · exact row104_checked
  · exact row105_checked
  · exact row106_checked
  · exact row107_checked
  · exact row108_checked
  · exact row109_checked
  · exact row110_checked
  · exact row111_checked
  · exact row112_checked
  · exact row113_checked
  · exact row114_checked
  · exact row115_checked
  · exact row116_checked
  · exact row117_checked
  · exact row118_checked
  · exact row119_checked
  · exact row120_checked
  · exact row121_checked
  · exact row122_checked
  · exact row123_checked
  · exact row124_checked
  · exact row125_checked
  · exact row126_checked
  · exact row127_checked
end Erdos513.Certificates.MixedArithmeticData
