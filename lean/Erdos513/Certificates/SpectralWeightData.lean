import Erdos513.Certificates.SpectralData

/-! Generated from the exact spectral graph and proposed interval witnesses.
Generator: scripts/certificates/generate_spectral_weight.py.  The generator is not
trusted; all finite acceptance claims below are checked by the Lean kernel.
The graph's connection with the manuscript's spectral formulas and analytic
tail quantities is a separate formalization obligation. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.SpectralWeight
open Erdos513.Certificates.IntervalKernel


def extensionTable : Annotated.Table (Option Instr) :=
  (.branch 8
    (.branch 4
      (.branch 2
        (.branch 1
          (.leaf ((some (.neg 1892))))
          (.leaf ((some (.mul 2050 2016)))))
        (.branch 1
          (.leaf ((some (.mul 1225 2012))))
          (.leaf ((some (.neg 2052))))))
      (.branch 2
        (.branch 1
          (.leaf ((some (.add 2051 2053))))
          (.leaf ((some (.mul 1225 2033)))))
        (.branch 1
          (.leaf ((some (.mul 2050 2037))))
          (.leaf ((some (.neg 2056)))))))
    (.branch 4
      (.branch 2
        (.branch 1
          (.leaf ((some (.add 2055 2057))))
          (.leaf ((some (.pow 1541 2)))))
        (.branch 1
          (.leaf ((some (.pow 1543 2))))
          (.leaf ((some (.add 2059 2060))))))
      (.branch 2
        (.branch 1
          (.leaf ((some (.integer 36))))
          (.leaf ((some (.mul 2062 1208)))))
        (.branch 1
          (.leaf ((some (.neg 2061))))
          (.leaf ((some (.add 2063 2064))))))))

def graph : Annotated.Graph :=
  ⟨2066, fun i => if i < 2050 then Spectral.graph.node i
    else extensionTable.get none (i-2050)⟩

theorem graph_size : graph.size = 2066 := by decide

def outputs : List ℕ := [1225, 2050, 2054, 2058, 2065]

def qBox : RE := ⟨323106251666068865, 172938225691028⟩
def tBox : RE := ⟨501071215117181764, 126821365506754⟩
def noiseBox : RE := ⟨0, 1152922⟩

def makeInputs (x y : RE) (i : ℕ) : RE :=
  if i = 0 then qBox else if i = 1 then tBox else
  if i = 2 then x else if i = 3 then y else
  if i < 32 then noiseBox else RE.ofInt 60 0

def xBoxes : Array RE := #[
  ⟨1152921504606846976, 0⟩,
  ⟨1152921504606846976, 0⟩,
  ⟨1152921504606846976, 0⟩,
  ⟨1152921504606846976, 0⟩,
  ⟨1152921504606846976, 0⟩
]

def yBoxes : Array RE := #[
  ⟨731240464296892694, 1441151880758560⟩,
  ⟨734122768058409812, 1441151880758559⟩,
  ⟨737005071819926929, 1441151880758560⟩,
  ⟨739166799641064767, 720575940379280⟩,
  ⟨740607951521823326, 720575940379280⟩
]

def xRanges : Array (ℚ × ℚ) := #[
  (1, 1),
  (1, 1),
  (1, 1),
  (1, 1),
  (1, 1)
]

def yRanges : Array (ℚ × ℚ) := #[
  ((633 / 1000), (1271 / 2000)),
  ((1271 / 2000), (319 / 500)),
  ((319 / 500), (1281 / 2000)),
  ((1281 / 2000), (2567 / 4000)),
  ((2567 / 4000), (643 / 1000))
]

def allWitnesses : Array (Array RE) := #[
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨918184097920636024, 904794037761022⟩, ⟨697254415421050629, 1191484025043999⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨919991908050273556, 903016091876512⟩, ⟨694867354294519358, 1195577101487275⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨921796172728273743, 901248586123677⟩, ⟨692472064540483623, 1199712652548463⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨923147386027475665, 449964713078247⟩, ⟨690670931254916695, 601420633018469⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩],
  #[⟨969749543262931155, 78000390521198⟩, ⟨1152921504606846976, 0⟩, ⟨0, 0⟩, ⟨576460752303423488, 0⟩, ⟨46116860184273879, 1⟩, ⟨288230376151711744, 0⟩, ⟨288230376151711, 1⟩, ⟨924046877446201991, 449526705648081⟩, ⟨689467039836955389, 602470784942840⟩, ⟨23058430092136939, 1⟩, ⟨576460752303423, 1⟩, ⟨384307168202282325, 1⟩, ⟨115292150460684697, 1⟩]
]

def inputs (k : Fin 5) : ℕ → RE :=
  makeInputs (intervalRead 60 xBoxes k.val) (intervalRead 60 yBoxes k.val)

def witnesses (k : Fin 5) : ℕ → RE :=
  intervalRead 60 ((allWitnesses[k.val]?).getD #[])

end Erdos513.Certificates.SpectralWeight
