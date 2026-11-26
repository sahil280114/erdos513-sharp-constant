/- The Section 10 exclusion: two equal gaps are not followed by a smaller one.
Assembled from the three kernel-checked Table D covers.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Theorem `thm:drop`.
Prepared with AI assistance. -/
import Erdos513.Certificates.SurrogateDCover_order2
import Erdos513.Certificates.SurrogateDCover_orders3to5
import Erdos513.Certificates.SurrogateDCover_order6up

namespace Erdos513

theorem dropExclusion : DropExclusion :=
  DropCover.dropExclusion_of_covers Certificates.SurrogateDCover.order2.cover
    Certificates.SurrogateDCover.orders3to5.cover Certificates.SurrogateDCover.order6up.cover

end Erdos513
