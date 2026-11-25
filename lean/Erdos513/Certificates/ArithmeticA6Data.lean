import Erdos513.Certificates.ArithmeticA6Leaves00

/- Original A6 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA6Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

open IntervalKernel.Annotated

def leafTable : Table (Leaf 80) :=
(.branch 25
 (.branch 12
 (.branch 6
 (.branch 3
 (.branch 1
 (.leaf leaf0000)
 (.branch 1
 (.leaf leaf0001)
 (.leaf leaf0002)))
 (.branch 1
 (.leaf leaf0003)
 (.branch 1
 (.leaf leaf0004)
 (.leaf leaf0005))))
 (.branch 3
 (.branch 1
 (.leaf leaf0006)
 (.branch 1
 (.leaf leaf0007)
 (.leaf leaf0008)))
 (.branch 1
 (.leaf leaf0009)
 (.branch 1
 (.leaf leaf0010)
 (.leaf leaf0011)))))
 (.branch 6
 (.branch 3
 (.branch 1
 (.leaf leaf0012)
 (.branch 1
 (.leaf leaf0013)
 (.leaf leaf0014)))
 (.branch 1
 (.leaf leaf0015)
 (.branch 1
 (.leaf leaf0016)
 (.leaf leaf0017))))
 (.branch 3
 (.branch 1
 (.leaf leaf0018)
 (.branch 1
 (.leaf leaf0019)
 (.leaf leaf0020)))
 (.branch 2
 (.branch 1
 (.leaf leaf0021)
 (.leaf leaf0022))
 (.branch 1
 (.leaf leaf0023)
 (.leaf leaf0024))))))
 (.branch 12
 (.branch 6
 (.branch 3
 (.branch 1
 (.leaf leaf0025)
 (.branch 1
 (.leaf leaf0026)
 (.leaf leaf0027)))
 (.branch 1
 (.leaf leaf0028)
 (.branch 1
 (.leaf leaf0029)
 (.leaf leaf0030))))
 (.branch 3
 (.branch 1
 (.leaf leaf0031)
 (.branch 1
 (.leaf leaf0032)
 (.leaf leaf0033)))
 (.branch 1
 (.leaf leaf0034)
 (.branch 1
 (.leaf leaf0035)
 (.leaf leaf0036)))))
 (.branch 6
 (.branch 3
 (.branch 1
 (.leaf leaf0037)
 (.branch 1
 (.leaf leaf0038)
 (.leaf leaf0039)))
 (.branch 1
 (.leaf leaf0040)
 (.branch 1
 (.leaf leaf0041)
 (.leaf leaf0042))))
 (.branch 3
 (.branch 1
 (.leaf leaf0043)
 (.branch 1
 (.leaf leaf0044)
 (.leaf leaf0045)))
 (.branch 2
 (.branch 1
 (.leaf leaf0046)
 (.leaf leaf0047))
 (.branch 1
 (.leaf leaf0048)
 (.leaf leaf0049)))))))

def leaves (i : Fin 50) : Leaf 80 := leafTable.get leaf0000 i.val

def rectangles (i : Fin 50) : ArithmeticA1Checker.Rectangle := (leaves i).rectangle

def root0 : ArithmeticA1Checker.Rectangle := ⟨(3/20),(17/100),(3/5),(19/25)⟩

def cover0 : ArithmeticRectangleCover.Tree 50 :=
(.radial (31/200)
 (.phase (31/50)
 (.leaf 49)
 (.phase (16/25)
 (.leaf 48)
 (.phase (33/50)
 (.leaf 45)
 (.phase (17/25)
 (.leaf 44)
 (.phase (7/10)
 (.leaf 19)
 (.phase (18/25)
 (.leaf 18)
 (.phase (37/50)
 (.leaf 14)
 (.leaf 15))))))))
 (.radial (4/25)
 (.phase (31/50)
 (.leaf 47)
 (.phase (16/25)
 (.leaf 46)
 (.phase (33/50)
 (.leaf 43)
 (.phase (17/25)
 (.leaf 42)
 (.phase (7/10)
 (.leaf 17)
 (.phase (18/25)
 (.leaf 16)
 (.phase (37/50)
 (.leaf 13)
 (.leaf 12))))))))
 (.radial (33/200)
 (.phase (31/50)
 (.leaf 41)
 (.phase (16/25)
 (.leaf 40)
 (.phase (13/20)
 (.leaf 30)
 (.phase (33/50)
 (.leaf 31)
 (.phase (67/100)
 (.leaf 28)
 (.phase (17/25)
 (.leaf 29)
 (.phase (7/10)
 (.leaf 11)
 (.phase (18/25)
 (.leaf 10)
 (.phase (37/50)
 (.leaf 3)
 (.leaf 2))))))))))
 (.phase (61/100)
 (.radial (67/400)
 (.leaf 38)
 (.leaf 36))
 (.phase (31/50)
 (.radial (67/400)
 (.leaf 39)
 (.leaf 37))
 (.phase (63/100)
 (.radial (67/400)
 (.leaf 34)
 (.leaf 33))
 (.phase (16/25)
 (.radial (67/400)
 (.leaf 35)
 (.leaf 32))
 (.phase (13/20)
 (.radial (67/400)
 (.leaf 27)
 (.leaf 25))
 (.phase (33/50)
 (.radial (67/400)
 (.leaf 26)
 (.leaf 24))
 (.phase (67/100)
 (.radial (67/400)
 (.leaf 23)
 (.leaf 21))
 (.phase (17/25)
 (.radial (67/400)
 (.leaf 22)
 (.leaf 20))
 (.phase (69/100)
 (.radial (67/400)
 (.leaf 9)
 (.leaf 7))
 (.phase (7/10)
 (.radial (67/400)
 (.leaf 8)
 (.leaf 6))
 (.phase (71/100)
 (.leaf 4)
 (.phase (18/25)
 (.leaf 5)
 (.phase (37/50)
 (.leaf 1)
 (.leaf 0)))))))))))))))))

theorem cover0_checked : cover0.check rectangles root0=true := by decide +kernel

end Erdos513.Certificates.ArithmeticA6Data
